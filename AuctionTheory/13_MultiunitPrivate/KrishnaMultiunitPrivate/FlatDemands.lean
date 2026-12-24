/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DemandReduction
import KrishnaMultiunitPrivate.DiscriminatoryConditions
import KrishnaMultiunitPrivate.SecondUnitAggression

/-!
# Flat demands in the discriminatory auction: Proposition 13.6

Krishna, *Auction Theory*, §13.5.1 (pp. 197-199): two bidders, two units, any symmetric equilibrium
in which the bids have no mass points.

* `symmetric_noAtoms`: the bids do not exceed the values, and low bids have positive probability.
* `claim_13_sloping`: if the value of the second unit is small, then `b_1 > b_2`.
* `SeparableBids`: whenever `b_1 > b_2` both bids are best bids if the constraint `b_1 ≥ b_2` is
  neglected. The book takes this for granted when it uses the first-order conditions (13.8), (13.9).
  `separableBids_of_logConcave`: it follows if the distributions of the bids are log-concave.
* `proposition_13_6`: flat demands if the values are close to each other, downward sloping demands
  if they are far apart, both with positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Filter Topology Krishna.Foundations

/-- The value of a random variable without mass points is almost surely in the region where its
distribution function is positive. -/
theorem cdf_zero_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h : ∀ z, P {w | Y w = z} = 0) :
    P {w | P.real {u | Y u ≤ Y w} = 0} = 0 := by
  set D : Set ℝ := {z | P.real {u | Y u ≤ z} = 0} with hD
  have hcl : IsClosed D := isClosed_eq (continuous_cdf hY h) continuous_const
  rcases D.eq_empty_or_nonempty with he | hne
  · have : {w | P.real {u | Y u ≤ Y w} = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => by
        have : Y w ∈ D := hw
        rw [he] at this
        exact this
    rw [this, measure_empty]
  · have hbdd : BddAbove D := by
      by_contra hb
      rw [not_bddAbove_iff] at hb
      have h1 : P (⋃ n : ℕ, {u | Y u ≤ n}) = 0 := measure_iUnion_null fun n => by
        obtain ⟨z, hz, hnz⟩ := hb n
        exact measure_mono_null (fun u (hu : Y u ≤ n) => hu.trans hnz.le)
          ((measureReal_eq_zero_iff).1 hz)
      have h2 : (⋃ n : ℕ, {u | Y u ≤ n}) = Set.univ :=
        Set.iUnion_eq_univ_iff.2 fun u => exists_nat_ge (Y u)
      rw [h2, measure_univ] at h1
      exact one_ne_zero h1
    have hm := hcl.csSup_mem hne hbdd
    exact measure_mono_null (fun w (hw : Y w ∈ D) => le_csSup hbdd hw)
      ((measureReal_eq_zero_iff).1 hm)

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
  {β : valueSet ω 2 → BidVec 2}

/-- In a symmetric equilibrium without mass points the bids do not exceed the values, and the
distribution functions of the bids are positive on `(0, ∞)`. -/
theorem symmetric_noAtoms (hω : 0 < ω) (hμ : IsValueLaw ω 2 (μ.map (↑))) (hβ : Measurable β)
    (heq : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => valueBid).IsBNE fun _ => β) (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0) :
    (∀ k, IsBidCDF (bidCDF μ β k)) ∧ ∀ t k, (β t).1 k ≤ t.1 k := by
  have hbl := symmetric_bid_le (μ := μ) measurable_valueBid hβ heq
  have hlt : ∀ k z, μ.real {t | (β t).1 k < z} = 0 → bidCDF μ β k z = 0 := fun k z h => by
    rw [measureReal_eq_zero_iff] at h
    refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun t (ht : (β t).1 k ≤ z) => ?_)
      (measure_union_null h (hatom k z)))
    exact ht.lt_or_eq
  have hpos0 : ∀ z > 0, 0 < bidCDF μ β 0 z := fun z hz => by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
    have h1 : ∀ᵐ t ∂μ, z < (β t).1 0 := by
      have := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0.symm)
      exact this.mono fun t ht => not_le.1 ht
    have h2 : ∀ᵐ t ∂μ, ¬ bidCDF μ β 1 ((β t).1 1) = 0 :=
      measure_eq_zero_iff_ae_notMem.1 (cdf_zero_null (measurable_bid_unit hβ 1) (hatom 1))
    have h3 : 0 < μ {t | t.1 ∈ {v : Fin 2 → ℝ | v 0 < z}} :=
      pos_of_isOpen hμ (isOpen_lt (continuous_apply 0) continuous_const)
        ⟨fun _ => 0, hz, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hω.le⟩⟩
    refine h3.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h1, h2] with t ht1 ht2 (ht3 : t.1 0 < z)
    have h4 := hlt 1 _ ((hbl t).1 (ht3.trans ht1))
    exact ht2 (le_antisymm ((bidCDF_mono 1 ((β t).2.1 (Fin.zero_le 1))).trans h4.le)
      (bidCDF_mem 1 _).1)
  have hpos : ∀ k, ∀ z > 0, 0 < bidCDF μ β k z := fun k z hz =>
    (hpos0 z hz).trans_le (measureReal_mono fun t (ht : (β t).1 0 ≤ z) =>
      ((β t).2.1 (Fin.zero_le k)).trans ht)
  refine ⟨fun k => isBidCDF_of_noAtoms (measurable_bid_unit hβ k) (fun t => (β t).2.2 k)
    (hatom k) (hpos k), fun t => Fin.forall_fin_two.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩⟩
  · exact (hpos 1 _ ((t.2.2 0).1.trans_lt h)).ne' (hlt 1 _ ((hbl t).1 h))
  · exact (hpos 0 _ ((t.2.2 1).1.trans_lt h)).ne' (hlt 0 _ ((hbl t).2 h))

/-- The optimality of the bids, as in (13.7): `H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)` is
maximal subject to `b_1 ≥ b_2`. -/
def OptimalBids (μ : Measure (valueSet ω 2)) (β : valueSet ω 2 → BidVec 2) : Prop :=
  ∀ t : valueSet ω 2, ∀ b₁ b₂ : ℝ, b₂ ≤ b₁ → 0 ≤ b₂ →
    bidCDF μ β 1 b₁ * (t.1 0 - b₁) + bidCDF μ β 0 b₂ * (t.1 1 - b₂) ≤
      bidCDF μ β 1 ((β t).1 0) * (t.1 0 - (β t).1 0) +
        bidCDF μ β 0 ((β t).1 1) * (t.1 1 - (β t).1 1)

/-- Whenever `b_1 > b_2`, the two bids are best bids if the constraint `b_1 ≥ b_2` is neglected.
This is how the first-order conditions (13.8) and (13.9) are used on pp. 197-199. -/
def SeparableBids (μ : Measure (valueSet ω 2)) (β : valueSet ω 2 → BidVec 2) : Prop :=
  ∀ t : valueSet ω 2, (β t).1 1 < (β t).1 0 →
    IsBestBid (bidCDF μ β 1) (t.1 0) ((β t).1 0) ∧ IsBestBid (bidCDF μ β 0) (t.1 1) ((β t).1 1)

omit [IsProbabilityMeasure μ] in
theorem le_first (t : valueSet ω 2) : t.1 1 ≤ t.1 0 ∧ (β t).1 1 ≤ (β t).1 0 :=
  ⟨t.2.1 (Fin.zero_le 1), (β t).2.1 (Fin.zero_le 1)⟩

/-! ### Downward sloping demands -/

omit [IsProbabilityMeasure μ] in
/-- **p. 199** (Krishna): "it cannot be optimal for bidders to always submit flat demands". If the
value of the first unit is at least `x > 0` and that of the second unit is close to zero, then
`b_1 > b_2`. This does not need any condition on the distribution of the values. -/
theorem claim_13_sloping (hH : ∀ k, IsBidCDF (bidCDF μ β k)) (hle : ∀ t k, (β t).1 k ≤ t.1 k)
    (hopt : OptimalBids μ β) {x : ℝ} (hx : 0 < x) :
    ∃ δ > 0, ∀ t : valueSet ω 2, x ≤ t.1 0 → t.1 1 < δ → (β t).1 1 < (β t).1 0 := by
  have hc : 0 < bidCDF μ β 1 (x / 2) * (x / 2) :=
    mul_pos ((hH 1).pos _ (by linarith)) (by linarith)
  have h1 : Tendsto (fun d => bidCDF μ β 1 d * ω + d) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun d => bidCDF μ β 1 d * ω + d :=
      ((hH 1).cont.mul continuous_const).add continuous_id
    have h3 := h2.tendsto 0
    rw [(hH 1).zero, zero_mul, zero_add] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ1, hδ2⟩ := ((h1.eventually_lt_const hc).and
    ((Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x / 2)))).exists
  refine ⟨δ, hδ2.1, fun t ht0 ht1 => lt_of_le_of_ne (le_first t).2 fun hflat => ?_⟩
  have h4 := hopt t (x / 2) 0 (by linarith) le_rfl
  rw [(hH 0).zero, zero_mul, add_zero, ← hflat] at h4
  set b := (β t).1 1 with hb
  have hb0 : 0 ≤ b := (β t).2.2 1
  have hbδ : b < δ := (hle t 1).trans_lt ht1
  have h5 : bidCDF μ β 1 b * (t.1 0 - b) ≤ bidCDF μ β 1 δ * ω :=
    mul_le_mul ((hH 1).mono hbδ.le) (by linarith [(t.2.2 0).2]) (sub_nonneg.2
      ((le_of_eq hflat).trans (hle t 0))) ((hH 1).nonneg _ hδ2.1.le)
  have h6 : bidCDF μ β 0 b * (t.1 1 - b) ≤ 1 * (t.1 1 - b) :=
    mul_le_mul_of_nonneg_right ((hH 0).le_one _) (sub_nonneg.2 (hle t 1))
  have h7 : bidCDF μ β 1 (x / 2) * (x / 2) ≤ bidCDF μ β 1 (x / 2) * (t.1 0 - x / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) ((hH 1).nonneg _ (by linarith))
  linarith

/-! ### Neglecting the constraint -/

omit [IsProbabilityMeasure μ] in
/-- For a log-concave distribution function the payoff `G(b) (x - b)` is quasi-concave: if `b` is
better than `a`, so is every bid between them. -/
theorem logConcave_between {G : ℝ → ℝ} (hG : IsBidCDF G)
    (hlog : ConcaveOn ℝ (Set.Ioi 0) fun z => Real.log (G z)) {x a b c : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hb : 0 ≤ b) (hab : G a * (x - a) < G b * (x - b))
    (hc : (a < c ∧ c < b) ∨ (b < c ∧ c < a)) : G a * (x - a) < G c * (x - c) := by
  have hva : 0 ≤ G a * (x - a) := mul_nonneg (hG.nonneg _ ha) (sub_nonneg.2 hax)
  have hvb := hva.trans_lt hab
  have hbx : b < x := by
    by_contra h
    exact absurd hvb (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ hb) (by linarith)))
  have hb0 : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · rw [← h, hG.zero, zero_mul] at hvb; exact absurd hvb (lt_irrefl _)
    · exact h
  have hc0 : 0 < c := by rcases hc with h | h <;> linarith [h.1, h.2]
  have hcx : c < x := by rcases hc with h | h <;> linarith [h.1, h.2]
  have hgc := hG.pos c hc0
  rcases hva.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_pos hgc (sub_pos.2 hcx)
  have ha0 : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, hG.zero, zero_mul] at h0; exact absurd h0 (lt_irrefl _)
    · exact h
  have hga := hG.pos a ha0
  have hax' : 0 < x - a := (pos_iff_pos_of_mul_pos h0).1 hga
  have hgb := hG.pos b hb0
  have hbx' : 0 < x - b := sub_pos.2 hbx
  obtain ⟨s, r, hs, hr, hsr, hcab⟩ : ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s + r = 1 ∧ s * a + r * b = c := by
    have hne : b - a ≠ 0 := by rcases hc with h | h <;> intro h' <;> linarith [h.1, h.2]
    refine ⟨(b - c) / (b - a), (c - a) / (b - a), ?_, ?_, ?_, ?_⟩
    · rcases hc with h | h
      · exact div_pos (by linarith [h.2]) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1, h.2])
    · rcases hc with h | h
      · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1, h.2])
    · field_simp; ring
    · field_simp; ring
  have h1 := hlog.2 (Set.mem_Ioi.2 ha0) (Set.mem_Ioi.2 hb0) hs.le hr.le hsr
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hax') (Set.mem_Ioi.2 hbx')
    hs.le hr.le hsr
  simp only [smul_eq_mul] at h1 h2
  rw [hcab] at h1
  rw [show s * (x - a) + r * (x - b) = x - c by
    rw [← hcab]; linear_combination x * hsr] at h2
  have h3 := Real.log_lt_log h0 hab
  rw [Real.log_mul hga.ne' hax'.ne', Real.log_mul hgb.ne' hbx'.ne'] at h3
  refine (Real.log_lt_log_iff h0 (mul_pos hgc (sub_pos.2 hcx))).1 ?_
  rw [Real.log_mul hga.ne' hax'.ne', Real.log_mul hgc.ne' (sub_pos.2 hcx).ne']
  have h4 := mul_lt_mul_of_pos_left h3 hr
  have h5 : Real.log (G a) + Real.log (x - a) =
      s * (Real.log (G a) + Real.log (x - a)) + r * (Real.log (G a) + Real.log (x - a)) := by
    rw [← add_mul, hsr, one_mul]
  linarith

omit [IsProbabilityMeasure μ] in
/-- If the distribution functions of the bids are log-concave (decreasing reverse hazard rates),
then the constraint `b_1 ≥ b_2` can be neglected whenever `b_1 > b_2`. -/
theorem separableBids_of_logConcave (hH : ∀ k, IsBidCDF (bidCDF μ β k))
    (hle : ∀ t k, (β t).1 k ≤ t.1 k) (hopt : OptimalBids μ β)
    (hlog : ∀ k, ConcaveOn ℝ (Set.Ioi 0) fun z => Real.log (bidCDF μ β k z)) :
    SeparableBids μ β := by
  intro t ht
  have h1 := (β t).2.2 1
  have h0 := (β t).2.2 0
  constructor
  · refine ⟨h0, fun b hb => not_lt.1 fun hlt => ?_⟩
    rcases le_or_gt ((β t).1 1) b with h | h
    · linarith [hopt t b _ h h1]
    · obtain ⟨c, hc1, hc2⟩ := exists_between ht
      have h2 := logConcave_between (hH 1) (hlog 1) h0 (hle t 0) hb hlt
        (Or.inr ⟨h.trans hc1, hc2⟩)
      linarith [hopt t c _ hc1.le h1]
  · refine ⟨h1, fun b hb => not_lt.1 fun hlt => ?_⟩
    rcases le_or_gt b ((β t).1 0) with h | h
    · linarith [hopt t _ b h hb]
    · obtain ⟨c, hc1, hc2⟩ := exists_between ht
      have h2 := logConcave_between (hH 0) (hlog 0) h1 (hle t 1) hb hlt
        (Or.inl ⟨hc1, hc2.trans h⟩)
      linarith [hopt t _ c hc2.le (h1.trans hc1.le)]

/-! ### Flat demands -/

omit [IsProbabilityMeasure μ] in
/-- If `p` is a best bid for a first unit and `l ≤ p` one for a second unit of value `x`, then types
with lower values do not bid more than `p`. -/
theorem bid_le_of_common (hH : ∀ k, IsBidCDF (bidCDF μ β k)) (hopt : OptimalBids μ β)
    {x y p l : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : IsBestBid (bidCDF μ β 1) y p)
    (hl : IsBestBid (bidCDF μ β 0) x l) (hlp : l ≤ p) {t : valueSet ω 2} (h0 : t.1 0 < y)
    (h1 : t.1 1 < x) : (β t).1 0 ≤ p := by
  refine not_lt.1 fun hlt => ?_
  have e1 := hp.lt_of_lt (hH 1) hy h0 hlt
  rcases le_or_gt ((β t).1 1) p with h | h
  · linarith [hopt t p _ h ((β t).2.2 1)]
  · have e2 := hl.lt_of_lt (hH 0) hx h1 (hlp.trans_lt h)
    linarith [hopt t p l hlp hl.1]

omit [IsProbabilityMeasure μ] in
/-- For a bounded density, the probability that both values are in `[x, y]` is of a smaller order
than `y - x`. -/
theorem box_small {C : ENNReal} (hC : C ≠ ⊤) (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ)))
    (x : ℝ) : Tendsto (fun y => μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} / (y - x))
      (𝓝[>] x) (𝓝 0) := by
  have h1 : ∀ y, x < y → μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} / (y - x) ≤
      C.toReal * (y - x) := fun y hy => by
    have hyx : 0 < y - x := sub_pos.2 hy
    rw [div_le_iff₀ hyx]
    have h2 : μ {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} ≤
        μ.map (↑) (Set.Icc (fun _ : Fin 2 => x) fun _ => y) := by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
      refine measure_mono fun t ht => ?_
      have h3 := (le_first (β := fun _ => valueBid t) t).1
      exact ⟨Fin.forall_fin_two.2 ⟨ht.1.trans h3, ht.1⟩,
        Fin.forall_fin_two.2 ⟨ht.2, h3.trans ht.2⟩⟩
    have h4 := h2.trans (hbd _)
    rw [Measure.smul_apply, Real.volume_Icc_pi, Fin.prod_univ_two, smul_eq_mul] at h4
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hyx.le] at h5
    exact h5.trans_eq (by ring)
  have h6 : Tendsto (fun y => C.toReal * (y - x)) (𝓝[>] x) (𝓝 0) := by
    have h7 : Continuous fun y => C.toReal * (y - x) := by fun_prop
    have h8 := h7.tendsto x
    simp only [sub_self, mul_zero] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_nonneg measureReal_nonneg (sub_nonneg.2 (le_of_lt hy))
  · filter_upwards [self_mem_nhdsWithin] with y hy using h1 y hy

/-- In the equilibrium with the constraint `b_1 ≥ b_2`, too, the best bids for a second unit are
higher than those for a first unit of the same value. -/
theorem equilibrium_aggression (hμ : IsValueLaw ω 2 (μ.map (↑)))
    (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0) (hH : ∀ k, IsBidCDF (bidCDF μ β k))
    (hopt : OptimalBids μ β) (hsep : SeparableBids μ β) {C : ENNReal} (hC : C ≠ ⊤)
    (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ))) {f₁ f₂ : ℝ → ℝ}
    (hR : ReverseHazardDominates ω (fun x => μ.real {t | t.1 0 ≤ x})
      (fun x => μ.real {t | t.1 1 ≤ x}) f₁ f₂) {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) :
    topBid (bidCDF μ β 1) x < lowBid (bidCDF μ β 0) x := by
  have hω : 0 < ω := hx.1.trans hx.2
  have hX : ∀ k : Fin 2, ∀ z, ∀ᵐ t ∂μ, t.1 k ≠ z := fun k z =>
    (ae_of_ae_map measurable_subtype_coe.aemeasurable
      (hμ.ae_notMem (Set.countable_singleton z))).mono fun t h => h k
  have hB : ∀ k z, ∀ᵐ t ∂μ, (β t).1 k ≠ z := fun k z =>
    measure_eq_zero_iff_ae_notMem.1 (hatom k z)
  have hfirst : ∀ x ∈ Set.Ioo 0 ω, ∀ t : valueSet ω 2, x < t.1 0 →
      topBid (bidCDF μ β 1) x ≤ (β t).1 0 := fun x hx t ht => by
    refine not_lt.1 fun hlt => ?_
    have e1 := (topBid_spec (hH 1) hx.1).1.lt_of_gt (hH 1) hx.1 ht ((β t).2.2 0) hlt
    linarith [hopt t _ _ ((le_first t).2.trans hlt.le) ((β t).2.2 1)]
  refine aggression_of_bids (P := μ) (X₁ := fun t => t.1 0) (X₂ := fun t => t.1 1)
    (b₁ := fun t => (β t).1 0) (b₂ := fun t => (β t).1 1)
    (q := fun x y => μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y}) (hH 0) (hH 1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hX 0) (hX 1) (hB 0) (hB 1) hR
    (fun x hx => ae_of_all _ (hfirst x hx)) (fun x hx => ae_of_all _ fun t ht => ?_)
    (fun x hx hz => ae_of_all _ fun t ht => ?_) (fun x hx hz => ae_of_all _ fun t ht => ?_)
    (fun hz => ?_) (fun x hx y hy hz hz' => ?_) (fun x _ => box_small hC hbd x) hx
  · refine not_lt.1 fun hlt => ?_
    have hl := (lowBid_spec (hH 0) hx.1).1
    have e1 := hl.lt_of_lt (hH 0) hx.1 ht hlt
    linarith [hopt t _ _ (hlt.le.trans (le_first t).2) hl.1]
  · exact bid_le_of_common hH hopt hx.1 hx.1 (topBid_spec (hH 1) hx.1).1
      (lowBid_spec (hH 0) hx.1).1 hz ht ((le_first (β := β) t).1.trans_lt ht)
  · rcases (le_first (β := β) t).2.lt_or_eq with h | h
    · exact hz.trans ((topBid_spec (hH 0) hx.1).1.mono (hH 0) (hsep t h).2 hx.1 ht)
    · rw [h]
      exact hfirst x hx t (ht.trans_le (le_first (β := β) t).1)
  · filter_upwards [hX 0 ω] with t ht
    have h0 : t.1 0 < ω := lt_of_le_of_ne (t.2.2 0).2 ht
    exact bid_le_of_common hH hopt hω hω (lowBid_spec (hH 1) hω).1 (lowBid_spec (hH 0) hω).1 hz h0
      ((le_first (β := β) t).1.trans_lt h0)
  · have hy0 : 0 < y := hx.1.trans hy.1
    rw [sub_le_iff_le_add]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (measureReal_union_le {t | (β t).1 0 ≤ topBid (bidCDF μ β 1) y}
        {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y})
    filter_upwards [hX 0 y] with t ht (ht0 : t.1 0 ≤ y)
    rcases le_or_gt x (t.1 1) with h | h
    · exact Or.inr ⟨h, ht0⟩
    · exact Or.inl (bid_le_of_common hH hopt hx.1 hy0 (topBid_spec (hH 1) hy0).1
        (lowBid_spec (hH 0) hx.1).1 (hz.trans ((topBid_spec (hH 1) hx.1).1.mono (hH 1)
          (topBid_spec (hH 1) hy0).1 hx.1 hy.1)) (lt_of_le_of_ne ht0 ht) h)

/-- **Proposition 13.6** (Krishna, p. 199): suppose that `F_1` dominates `F_2` in terms of the
reverse hazard rate. In every symmetric equilibrium of the discriminatory auction with two bidders
and two units
* `b_1 = b_2` for all types near a point `(x, x)` with `0 < x < ω`;
* `b_1 > b_2` if the value of the first unit is at least `x > 0` and that of the second unit is
  small;
* if `b_1 > b_2` for some type, then also for all types with a higher first and a lower second
  value, so that the two regions are separated by a curve as in Figure 13.5;
* flat demands and downward sloping demands both have positive probability.

Assumptions that the book does not mention: the bids have no mass points (the book assumes
densities), the density of the values is bounded, and the bids are separable if `b_1 > b_2` in the
sense of `SeparableBids`. -/
theorem proposition_13_6 (hω : 0 < ω) (hμ : IsValueLaw ω 2 (μ.map (↑))) (hβ : Measurable β)
    (heq : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => valueBid).IsBNE fun _ => β) (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0)
    (hsep : SeparableBids μ β) {C : ENNReal} (hC : C ≠ ⊤)
    (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ))) {f₁ f₂ : ℝ → ℝ}
    (hR : ReverseHazardDominates ω (fun x => μ.real {t | t.1 0 ≤ x})
      (fun x => μ.real {t | t.1 1 ≤ x}) f₁ f₂) :
    (∀ x ∈ Set.Ioo 0 ω, ∃ δ > 0, ∀ t : valueSet ω 2, |t.1 0 - x| < δ → |t.1 1 - x| < δ →
      (β t).1 0 = (β t).1 1) ∧
    (∀ x > 0, ∃ δ > 0, ∀ t : valueSet ω 2, x ≤ t.1 0 → t.1 1 < δ → (β t).1 1 < (β t).1 0) ∧
    (∀ t t' : valueSet ω 2, (β t).1 1 < (β t).1 0 → t.1 0 < t'.1 0 → t'.1 1 < t.1 1 →
      (β t').1 1 < (β t').1 0) ∧
    0 < μ {t | (β t).1 0 = (β t).1 1} ∧ 0 < μ {t | (β t).1 1 < (β t).1 0} := by
  obtain ⟨hH, hle⟩ := symmetric_noAtoms hω hμ hβ heq hatom
  have hopt : OptimalBids μ β := fun t _ _ h12 h2 =>
    symmetric_optimal measurable_valueBid hβ heq (hle t) h12 h2
  have h1 : ∀ x ∈ Set.Ioo 0 ω, ∃ δ > 0, ∀ t : valueSet ω 2, |t.1 0 - x| < δ → |t.1 1 - x| < δ →
      (β t).1 0 = (β t).1 1 := fun x hx => by
    have h2 := equilibrium_aggression hμ hatom hH hopt hsep hC hbd hR hx
    obtain ⟨c, hc1, hc2⟩ := exists_between h2
    have e1 := (tendsto_right (hH 1) hx.1 fun y hy =>
      (topBid_spec (hH 1) (hx.1.trans hy)).1).eventually_lt_const hc1
    have e2 := (tendsto_left (hH 0) hx.1 fun y hy _ =>
      (lowBid_spec (hH 0) hy).1).eventually_const_lt hc2
    obtain ⟨y, hy1, hy2⟩ := (e1.and self_mem_nhdsWithin).exists
    obtain ⟨z, hz1, hz2⟩ := (e2.and (Ioo_mem_nhdsLT hx.1)).exists
    have hy2' : x < y := hy2
    refine ⟨min (y - x) (x - z), lt_min (sub_pos.2 hy2) (sub_pos.2 hz2.2), fun t h0 h3 => ?_⟩
    have h4 : t.1 0 < y := by linarith [(abs_lt.1 h0).2, min_le_left (y - x) (x - z)]
    have h5 : z < t.1 1 := by linarith [(abs_lt.1 h3).1, min_le_right (y - x) (x - z)]
    refine le_antisymm (not_lt.1 fun hlt => ?_) (le_first t).2
    obtain ⟨s0, s1⟩ := hsep t hlt
    have h6 := s0.mono (hH 1) (topBid_spec (hH 1) (hx.1.trans hy2')).1
      ((hz2.1.trans h5).trans_le (le_first (β := β) t).1) h4
    have h7 := (lowBid_spec (hH 0) hz2.1).1.mono (hH 0) s1 hz2.1 h5
    linarith
  have h2 := fun x (hx : x > 0) => claim_13_sloping hH hle hopt hx
  refine ⟨h1, h2, fun t t' ht h0 h3 => ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (le_first t').2 fun hflat => ?_
    obtain ⟨s0, s1⟩ := hsep t ht
    have p0 : 0 < t.1 0 := lt_of_le_of_ne (t.2.2 0).1 fun h => by
      have := hle t 0
      have := (β t).2.2 1
      linarith
    have p1 : 0 < t.1 1 := (t'.2.2 1).1.trans_lt h3
    rcases lt_or_ge ((β t').1 0) ((β t).1 0) with h | h
    · have e1 := s0.lt_of_gt (hH 1) p0 h0 ((β t').2.2 0) h
      linarith [hopt t' _ _ ((le_first t').2.trans h.le) ((β t').2.2 1)]
    · have e1 := s1.lt_of_lt (hH 0) p1 h3 (ht.trans_le (h.trans_eq hflat.symm))
      linarith [hopt t' _ _ (ht.le.trans h) s1.1]
  · obtain ⟨δ, hδ, h4⟩ := h1 (ω / 2) ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le (pos_of_isOpen hμ (U := {v | |v 0 - ω / 2| < δ} ∩ {v | |v 1 - ω / 2| < δ})
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
      ⟨fun _ => ω / 2, ⟨by simpa using hδ, by simpa using hδ⟩, fun _ _ _ => le_rfl,
        fun _ => ⟨by linarith, by linarith⟩⟩) (measure_mono fun t ht => h4 t ht.1 ht.2)
  · obtain ⟨δ, hδ, h4⟩ := h2 (ω / 2) (by linarith)
    refine lt_of_lt_of_le (pos_of_isOpen hμ (U := {v | ω / 2 < v 0} ∩ {v | v 1 < δ})
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
      ⟨![ω, 0], ⟨by simpa using by linarith, by simpa using hδ⟩, ?_, ?_⟩)
      (measure_mono fun t ht => h4 t (le_of_lt ht.1) ht.2)
    · refine Fin.antitone_iff_succ_le.2 fun i => ?_
      fin_cases i
      simpa using hω.le
    · exact Fin.forall_fin_two.2 ⟨⟨hω.le, le_rfl⟩, ⟨le_rfl, hω.le⟩⟩

end Krishna.MultiunitPrivate
