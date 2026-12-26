/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.PositiveRevenue
import KrishnaMultiunitRevenue.StrongBidderExample

/-!
# An example in which the discriminatory auction has the lowest revenue

Krishna, *Auction Theory*, p. 206: "no general ranking of the revenues can be obtained - depending
on the distribution of values one or the other auction may be superior". This is the second example
for this claim. There are two units and two bidders with flat demands: a bidder with the value `v`
has the marginal values `(v, v)`. With `S` and `U` independent and uniform on `[0, 1]`, the values
are `v_0 = 1 + 2 S²` and `v_1 = 3 max {2 U - 1, 0}`, so that `v_1 = 0` with probability `1/2`.

* `flat_uniform_equilibrium`: with flat demands truthful bidding is an equilibrium of the
  uniform-price auction, for all distributions.
* `flat_discriminatory_equilibrium`: in the discriminatory auction it is an equilibrium to bid `S²`
  and `max {2 U - 1, 0}` for both units, for all types with `S > 0`. For `S = 0` the bid `0` is tied
  with the bid of the types `U ≤ 1/2`.
* `flat_example_revenue`: the expected revenues are `103/90` in the Vickrey and in the uniform-price
  auction, and only `14/15` in the discriminatory auction.
* `claim_14_no_ranking`: all three examples together.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Flat demands in general -/

theorem flat_uniform_payoff (z : Fin 2 → {z : ℝ // 0 ≤ z}) (i : Fin 2) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (flatBid (z j)).1) i (totalValue (flatBid (z i)).1) =
      2 * max ((z i).1 - (z (i + 1)).1) 0 := by
  have hb : ∀ j, Antitone (flatBid (z j)).1 := fun j => (flatBid (z j)).2.1
  have hle := le_max_left ((z i).1 - (z (i + 1)).1) 0
  have h0 := le_max_right ((z i).1 - (z (i + 1)).1) 0
  refine le_antisymm (uniform_deviation_le (fun j => flatBid (z j)) i _ (by linarith) ?_ ?_) ?_
  · change (z i).1 - (z (i + 1)).1 ≤ _
    linarith
  · change (z i).1 + (z i).1 - 2 * (z (i + 1)).1 ≤ _
    linarith
  · rcases le_or_gt (z i).1 (z (i + 1)).1 with h | h
    · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
      exact uniformPrice_payoff_nonneg hb fun _ => le_rfl
    · obtain ⟨h1, h2⟩ := sweep_units (fun j => flatBid (z j)) i h
      have h3 : ∀ S, IsWinning (fun j => (flatBid (z j)).1) S → units S i = 2 := fun S hS =>
        (h1 S hS).1
      rw [MultiunitFormat.payoff_eq_of_units _ h3, (totalValue_two _).2.2,
        max_eq_left (sub_pos.2 h).le]
      change _ ≤ (z i).1 + (z i).1 - ((2 : ℕ) : ℝ) * clearingPrice _
      rw [h2, Nat.cast_ofNat]
      change _ ≤ (z i).1 + (z i).1 - 2 * (z (i + 1)).1
      linarith

/-- With flat demands truthful bidding is an ex post equilibrium of the uniform-price auction for
two units and two bidders. -/
theorem flat_uniform_equilibrium {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) {v : ∀ i, X i → {z : ℝ // 0 ≤ z}} (hv : ∀ i, Measurable (v i)) :
    ((ofFormat (uniformPrice (Fin 2) 2)).game S fun i t => flatBid (v i t)).IsExPost
      fun i t => flatBid (v i t) := by
  rw [ofFormat_game]
  have hbid : Measurable fun (x : ∀ i, X i) j => (flatBid (v j (x j))).1 :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp
      (measurable_flatBid.comp ((hv j).comp (measurable_pi_apply j)))
  have hp := fun (x : ∀ i, X i) (i : Fin 2) => flat_uniform_payoff (fun j => v j (x j)) i
  refine noRegret_isExPost (C := fun i t => 2 * (v i t).1) (fun i x a => ?_) (fun i => ?_)
    (fun i x => ?_) fun i x => ?_
  · refine le_of_le_of_eq ?_ (hp x i).symm
    have hle := le_max_left ((v i (x i)).1 - (v (i + 1) (x (i + 1))).1) 0
    have h0 := le_max_right ((v i (x i)).1 - (v (i + 1) (x (i + 1))).1) 0
    refine uniform_deviation_le (Function.update (playAt (fun i t => flatBid (v i t)) x) i a) i _
      (by linarith) ?_ ?_
    · rw [Function.update_of_ne (rival_ne i).1]
      change (v i (x i)).1 - (v (i + 1) (x (i + 1))).1 ≤ _
      linarith
    · rw [Function.update_of_ne (rival_ne i).1]
      change (v i (x i)).1 + (v i (x i)).1 - 2 * (v (i + 1) (x (i + 1))).1 ≤ _
      linarith
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · exact (mul_nonneg two_pos.le (le_max_right _ _)).trans_eq (hp x i).symm
  · refine (hp x i).trans_le (mul_le_mul_of_nonneg_left (max_le ?_ (v i (x i)).2) two_pos.le)
    have := (v (i + 1) (x (i + 1))).2
    linarith

/-- A criterion for the discriminatory auction with flat demands: if `W` is the largest value of
`P(c ≤ a) max {v - a, 0}`, where `c` is the bid of the rival, and it is attained by a bid `s` that
is almost surely not tied, the bids `(s, s)` are optimal among all pairs of bids. -/
theorem flat_discriminatory_optimal {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {v σ : Fin 2 → ℝ → {z : ℝ // 0 ≤ z}} (hv : ∀ i, Measurable (v i)) (hσ : ∀ i, Measurable (σ i))
    (i : Fin 2) (t : ℝ) {W : ℝ}
    (h1 : ∀ a, 0 ≤ a → (μ (i + 1)).real {u | (σ (i + 1) u).1 ≤ a} * max ((v i t).1 - a) 0 ≤ W)
    (h2 : W ≤ (μ (i + 1)).real {u | (σ (i + 1) u).1 < (σ i t).1} * ((v i t).1 - (σ i t).1))
    (h3 : ∀ᵐ u ∂(μ (i + 1)), (σ (i + 1) u).1 ≠ (σ i t).1) (a : BidVec 2) :
    ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep μ)
        fun i t => flatBid (v i t)).interim (fun i t => flatBid (σ i t)) i t a ≤
      ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep μ)
        fun i t => flatBid (v i t)).interim (fun i t => flatBid (σ i t)) i t (flatBid (σ i t)) := by
  have hV : ∀ i, Measurable fun t => flatBid (v i t) := fun i => measurable_flatBid.comp (hv i)
  have hB : ∀ i, Measurable fun t => flatBid (σ i t) := fun i => measurable_flatBid.comp (hσ i)
  have hr : ∀ l x, rivalBid (fun i t => flatBid (σ i t)) i l x = (σ (i + 1) (x (i + 1))).1 :=
    fun l x => competing_two (fun j => flatBid (σ j (x j))) i l
  have hm : Measurable fun u => (σ (i + 1) u).1 := measurable_subtype_coe.comp (hσ (i + 1))
  have hmp := measurePreserving_eval μ (i + 1)
  have e1 : ∀ a, (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 ≤ a} =
      (μ (i + 1)).real {u | (σ (i + 1) u).1 ≤ a} := fun a => by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal
      (hmp.measure_preimage (measurableSet_le hm measurable_const).nullMeasurableSet)
  have e2 : ∀ a, (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < a} =
      (μ (i + 1)).real {u | (σ (i + 1) u).1 < a} := fun a => by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal
      (hmp.measure_preimage (measurableSet_lt hm measurable_const).nullMeasurableSet)
  have hown := claim_13_discriminatory_units μ hV hB i t (flatBid (σ i t)) (by
    have h4 : ∀ᵐ x ∂(Measure.pi μ), (σ (i + 1) (x (i + 1))).1 ≠ (σ i t).1 :=
      hmp.quasiMeasurePreserving.ae (p := fun u => (σ (i + 1) u).1 ≠ (σ i t).1) h3
    filter_upwards [h4] with x hx l
    rw [hr]
    exact hx)
  refine (discriminatory_interim_le μ hV hB i t a).trans ?_
  rw [hown, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hr]
  rw [e1, e1]
  change _ ≤ (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < (σ i t).1} *
      ((v i t).1 - (σ i t).1) +
    (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < (σ i t).1} * ((v i t).1 - (σ i t).1)
  rw [e2]
  exact add_le_add ((h1 _ (a.2.2 0)).trans h2) ((h1 _ (a.2.2 1)).trans h2)

/-! ### The example -/

/-- The values: `v_0 = 1 + 2 s²` and `v_1 = 3 max {2 u - 1, 0}`. -/
noncomputable def flatValue (i : Fin 2) (u : ℝ) : {z : ℝ // 0 ≤ z} :=
  if i = 0 then ⟨1 + 2 * unitClamp u ^ 2, by positivity⟩
  else ⟨3 * max (2 * unitClamp u - 1) 0, by positivity⟩

/-- The bids in the discriminatory auction: `s²` and `max {2 u - 1, 0}`. -/
noncomputable def flatStrategy (i : Fin 2) (u : ℝ) : {z : ℝ // 0 ≤ z} :=
  if i = 0 then ⟨unitClamp u ^ 2, by positivity⟩
  else ⟨max (2 * unitClamp u - 1) 0, le_max_right _ _⟩

theorem measurable_flatValue (i : Fin 2) : Measurable (flatValue i) := by
  have := measurable_unitClamp
  unfold flatValue
  split_ifs
  · exact Measurable.subtype_mk (((this.pow_const 2).const_mul 2).const_add 1)
  · exact Measurable.subtype_mk
      ((((this.const_mul 2).sub_const 1).max measurable_const).const_mul 3)

theorem measurable_flatStrategy (i : Fin 2) : Measurable (flatStrategy i) := by
  have := measurable_unitClamp
  unfold flatStrategy
  split_ifs
  · exact Measurable.subtype_mk (this.pow_const 2)
  · exact Measurable.subtype_mk (((this.const_mul 2).sub_const 1).max measurable_const)

/-- The bids `s²` and `max {2 u - 1, 0}` are an equilibrium of the discriminatory auction in the
example, against all pairs of bids and for all types with `s > 0`. -/
theorem flat_discriminatory_equilibrium :
    haveI := unitLaw_prob
    ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
      fun i t => flatBid (flatValue i t)).IsBNEOn (fun i => {s | i = 0 → 0 < s})
        fun i t => flatBid (flatStrategy i t) := by
  have := unitLaw_prob
  rw [ofFormat_game]
  refine Fin.forall_fin_two.2 ⟨fun t ht a => ?_, fun t _ a => ?_⟩
  · -- bidder 0
    set q := unitClamp t ^ 2 with hq
    have ht0 : 0 < unitClamp t := lt_max_of_lt_right (lt_min (ht rfl) one_pos)
    have hq0 : 0 < q := pow_pos ht0 2
    have hq1 : q ≤ 1 := pow_le_one₀ ht0.le (unitClamp_mem t).2
    refine flat_discriminatory_optimal measurable_flatValue measurable_flatStrategy 0 t
      (W := (1 + q) ^ 2 / 2) (fun b hb => ?_) ?_ ?_ a
    · change unitLaw.real {u | max (2 * unitClamp u - 1) 0 ≤ b} * max (1 + 2 * q - b) 0 ≤ _
      rcases lt_or_ge b 1 with h | h
      · have h1 : unitLaw.real {u | max (2 * unitClamp u - 1) 0 ≤ b} ≤ (1 + b) / 2 := by
          refine (measureReal_mono fun u hu => ?_).trans_eq
            (unitLaw_Iic (a := (1 + b) / 2) ⟨by linarith, by linarith⟩)
          have h2 : 2 * unitClamp u - 1 ≤ b := (le_max_left _ _).trans hu
          exact le_of_unitClamp_le (by linarith) (by linarith)
        rcases le_total 0 (1 + 2 * q - b) with h2 | h2
        · rw [max_eq_left h2]
          nlinarith [mul_le_mul_of_nonneg_right h1 h2, sq_nonneg (b - q)]
        · rw [max_eq_right h2, mul_zero]
          positivity
      · have h1 : max (1 + 2 * q - b) 0 ≤ 2 * q := max_le (by linarith) (by linarith)
        have h2 := mul_le_of_le_one_left (le_max_right (1 + 2 * q - b) 0)
          (measureReal_le_one (μ := unitLaw) (s := {u | max (2 * unitClamp u - 1) 0 ≤ b}))
        nlinarith [sq_nonneg (1 - q)]
    · change _ ≤ unitLaw.real {u | max (2 * unitClamp u - 1) 0 < q} * (1 + 2 * q - q)
      have h1 : (1 + q) / 2 ≤ unitLaw.real {u | max (2 * unitClamp u - 1) 0 < q} := by
        rw [← unitLaw_Iic (a := (1 + q) / 2) ⟨by linarith, by linarith⟩]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [unitLaw_ae ((1 + q) / 2)] with u hu (hle : u ≤ (1 + q) / 2)
        rw [unitClamp_of_mem hu.1.1.le hu.1.2.le]
        have := lt_of_le_of_ne hle hu.2
        exact max_lt (by linarith) hq0
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 2 * q - q)]
    · filter_upwards [unitLaw_ae ((1 + q) / 2)] with u hu
      change max (2 * unitClamp u - 1) 0 ≠ q
      rw [unitClamp_of_mem hu.1.1.le hu.1.2.le]
      intro h
      rcases max_choice (2 * u - 1) 0 with h1 | h1
      · exact hu.2 (by linarith)
      · linarith
  · -- bidder 1
    set m := max (2 * unitClamp t - 1) 0 with hm
    have hm0 : 0 ≤ m := le_max_right _ _
    have hm1 : m ≤ 1 := max_le (by linarith [(unitClamp_mem t).2]) zero_le_one
    set r := Real.sqrt m with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg m
    have hrm : r ^ 2 = m := Real.sq_sqrt hm0
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hm1
    refine flat_discriminatory_optimal measurable_flatValue measurable_flatStrategy 1 t
      (W := r * (2 * m)) (fun b hb => ?_) ?_ ?_ a
    · change unitLaw.real {u | unitClamp u ^ 2 ≤ b} * max (3 * m - b) 0 ≤ _
      have hW : 0 ≤ r * (2 * m) := by positivity
      rcases lt_or_ge b 1 with h | h
      · set p := Real.sqrt b with hp
        have hp0 : 0 ≤ p := Real.sqrt_nonneg b
        have hpb : p ^ 2 = b := Real.sq_sqrt hb
        have hp1 : p < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h)
        have h1 : unitLaw.real {u | unitClamp u ^ 2 ≤ b} ≤ p := by
          refine (measureReal_mono fun u hu => ?_).trans_eq (unitLaw_Iic (a := p) ⟨hp0, hp1.le⟩)
          exact le_of_unitClamp_le hp1 (Real.le_sqrt_of_sq_le hu)
        rcases le_total 0 (3 * m - b) with h2 | h2
        · rw [max_eq_left h2]
          refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
          rw [← hrm, ← hpb]
          nlinarith [mul_nonneg (sq_nonneg (p - r)) (by linarith : 0 ≤ p + 2 * r)]
        · rw [max_eq_right h2, mul_zero]
          exact hW
      · refine (mul_le_of_le_one_left (le_max_right _ _) measureReal_le_one).trans (max_le ?_ hW)
        rw [← hrm]
        nlinarith [mul_nonneg (sq_nonneg (1 - r)) (by linarith : 0 ≤ 1 + 2 * r)]
    · change _ ≤ unitLaw.real {u | unitClamp u ^ 2 < m} * (3 * m - m)
      have h1 : r ≤ unitLaw.real {u | unitClamp u ^ 2 < m} := by
        rw [← unitLaw_Iic (a := r) ⟨hr0, hr1⟩]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [unitLaw_ae r] with u hu (hle : u ≤ r)
        rw [unitClamp_of_mem hu.1.1.le hu.1.2.le, ← hrm]
        exact pow_lt_pow_left₀ (lt_of_le_of_ne hle hu.2) hu.1.1.le two_ne_zero
      calc r * (2 * m) ≤ unitLaw.real {u | unitClamp u ^ 2 < m} * (2 * m) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = _ := by ring
    · filter_upwards [unitLaw_ae r] with u hu
      change unitClamp u ^ 2 ≠ m
      rw [unitClamp_of_mem hu.1.1.le hu.1.2.le, ← hrm]
      exact fun h => hu.2 ((pow_left_inj₀ hu.1.1.le hr0 two_ne_zero).1 h)

/-! ### Revenues -/

/-- `∫₀¹ max {q, 2 u - 1} du = (1 + q)² / 4` for `q ∈ [0, 1]`. -/
theorem flat_inner_max {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..1, max q (max (2 * u - 1) 0) = (1 + q) ^ 2 / 4 := by
  have hc : ∀ a b, IntervalIntegrable (fun u : ℝ => max q (max (2 * u - 1) 0)) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 ((1 + q) / 2)) (hc _ 1),
    intervalIntegral.integral_congr (g := fun _ => q) fun u hu => ?_,
    intervalIntegral.integral_congr (a := (1 + q) / 2) (g := fun u => 2 * u - 1) fun u hu => ?_,
    intervalIntegral.integral_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change max q (max (2 * u - 1) 0) = 2 * u - 1
    rw [max_eq_left (by linarith [hu.1] : 0 ≤ 2 * u - 1), max_eq_right (by linarith [hu.1])]
  · rw [Set.uIcc_of_le (by linarith)] at hu
    exact max_eq_left (max_le (by linarith [hu.2]) h0)

/-- `∫₀¹ min {1 + 2 q, 3 max {2 u - 1, 0}} du = (1 + 2 q) (5 - 2 q) / 12` for `q ∈ [0, 1]`. -/
theorem flat_inner_min {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..1, min (1 + 2 * q) (3 * max (2 * u - 1) 0) =
      (1 + 2 * q) * (5 - 2 * q) / 12 := by
  have hc : ∀ a b, IntervalIntegrable (fun u : ℝ => min (1 + 2 * q) (3 * max (2 * u - 1) 0))
      volume a b := fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (1 / 2)) (hc _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (1 / 2) ((2 + q) / 3)) (hc _ 1),
    intervalIntegral.integral_congr (b := 1 / 2) (g := fun _ => 0) fun u hu => ?_,
    intervalIntegral.integral_congr (a := 1 / 2) (g := fun u => 6 * u - 3) fun u hu => ?_,
    intervalIntegral.integral_congr (a := (2 + q) / 3) (g := fun _ => 1 + 2 * q) fun u hu => ?_,
    intervalIntegral.integral_const, intervalIntegral.integral_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    have h2 := le_max_left (2 * u - 1) 0
    exact min_eq_left (by linarith [hu.1])
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change min (1 + 2 * q) (3 * max (2 * u - 1) 0) = 6 * u - 3
    rw [max_eq_left (by linarith [hu.1] : 0 ≤ 2 * u - 1), min_eq_right (by linarith [hu.2])]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change min (1 + 2 * q) (3 * max (2 * u - 1) 0) = 0
    rw [max_eq_right (by linarith [hu.2] : 2 * u - 1 ≤ 0), mul_zero, min_eq_right (by linarith)]

/-- Expectations over two independent uniform signals as iterated integrals. -/
theorem unit_pair_integral {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {C : ℝ}
    (hC : ∀ s u, |g (unitClamp s) (unitClamp u)| ≤ C) :
    ∫ x : Fin 2 → ℝ, g (unitClamp (x 0)) (unitClamp (x 1)) ∂(Measure.pi fun _ => unitLaw) =
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g s u := by
  have := unitLaw_prob
  have hm : Measurable fun p : ℝ × ℝ => g (unitClamp p.1) (unitClamp p.2) :=
    hg.measurable.comp ((measurable_unitClamp.comp measurable_fst).prodMk
      (measurable_unitClamp.comp measurable_snd))
  have h1 := measurePreserving_finTwoArrow unitLaw
  have h2 := integral_map (μ := Measure.pi fun _ : Fin 2 => unitLaw)
    (f := fun p : ℝ × ℝ => g (unitClamp p.1) (unitClamp p.2))
    h1.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h1.map_eq] at h2
  refine h2.symm.trans ?_
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC _ _)), unitLaw_integral]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  change ∫ u, g (unitClamp s) (unitClamp u) ∂unitLaw = _
  rw [unitLaw_integral, unitClamp_of_mem hs.1 hs.2]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  rw [unitClamp_of_mem hu.1 hu.2]

/-- **p. 206** (Krishna), "one or the other auction may be superior": here the expected revenue is
`14/15` in the discriminatory auction and `103/90` in the uniform-price and in the Vickrey
auction. -/
theorem flat_example_revenue :
    expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatStrategy i t)) = 14 / 15 ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatValue i t)) = 103 / 90 ∧
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatValue i t)) = 103 / 90 := by
  have hmin : ∫ x : Fin 2 → ℝ, 2 * min (1 + 2 * unitClamp (x 0) ^ 2)
      (3 * max (2 * unitClamp (x 1) - 1) 0) ∂(Measure.pi fun _ => unitLaw) = 103 / 90 := by
    rw [unit_pair_integral (g := fun s u => 2 * min (1 + 2 * s ^ 2) (3 * max (2 * u - 1) 0))
      (by fun_prop) (C := 6) fun s u => ?_]
    · have h1 : ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          2 * min (1 + 2 * s ^ 2) (3 * max (2 * u - 1) 0) =
            ∫ s in (0 : ℝ)..1, (5 / 6 + 4 / 3 * s ^ 2 - 2 / 3 * s ^ 4) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [intervalIntegral.integral_const_mul,
            flat_inner_min (sq_nonneg s) (pow_le_one₀ hs.1 hs.2)]
          ring
      rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow,
        intervalIntegral.integral_const]
      norm_num
    · have h1 := unitClamp_mem s
      have h2 := pow_le_one₀ h1.1 h1.2 (n := 2)
      have h3 : 0 ≤ min (1 + 2 * unitClamp s ^ 2) (3 * max (2 * unitClamp u - 1) 0) :=
        le_min (by positivity) (by positivity)
      have h4 := min_le_left (1 + 2 * unitClamp s ^ 2) (3 * max (2 * unitClamp u - 1) 0)
      rw [abs_of_nonneg (by positivity)]
      linarith
  have hmax : ∫ x : Fin 2 → ℝ, 2 * max (unitClamp (x 0) ^ 2)
      (max (2 * unitClamp (x 1) - 1) 0) ∂(Measure.pi fun _ => unitLaw) = 14 / 15 := by
    rw [unit_pair_integral (g := fun s u => 2 * max (s ^ 2) (max (2 * u - 1) 0))
      (by fun_prop) (C := 2) fun s u => ?_]
    · have h1 : ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, 2 * max (s ^ 2) (max (2 * u - 1) 0) =
            ∫ s in (0 : ℝ)..1, (1 / 2 + s ^ 2 + 1 / 2 * s ^ 4) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [intervalIntegral.integral_const_mul,
            flat_inner_max (sq_nonneg s) (pow_le_one₀ hs.1 hs.2)]
          ring
      rw [h1, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, intervalIntegral.integral_const]
      norm_num
    · have h1 := unitClamp_mem s
      have h2 := pow_le_one₀ h1.1 h1.2 (n := 2)
      have h3 := unitClamp_mem u
      have h4 : max (unitClamp s ^ 2) (max (2 * unitClamp u - 1) 0) ≤ 1 :=
        max_le h2 (max_le (by linarith) zero_le_one)
      have h5 : 0 ≤ max (unitClamp s ^ 2) (max (2 * unitClamp u - 1) 0) :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_of_nonneg (by positivity)]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatStrategy j (x j)).1)).trans hmax
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatValue j (x j)).2.1)).trans hmin
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatValue j (x j)).2.2)).trans hmin

/-- **p. 206** (Krishna): "no general ranking of the revenues can be obtained - depending on the
distribution of values one or the other auction may be superior". The expected revenues in
equilibria with independent private values satisfy

* `U < V` and `U < D` in Example 13.1, where `D` is the revenue in any equilibrium of the
  discriminatory auction with bounded bids;
* `V < U < D` in the example with a strong bidder;
* `D < U = V` in the example with flat demands.

So for each two of the three auctions, each one can have the higher revenue. -/
theorem claim_14_no_ranking :
    haveI := unitLaw_prob
    haveI := pairLaw_prob
    (expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => zeroSecond) <
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => uniformValues 2) (fun _ => valueBid) ∧
      ∀ β : Fin 2 → valueSet 1 2 → BidVec 2, (∀ i, Measurable (β i)) →
        (∃ C, ∀ i t k, (β i t).1 k ≤ C) →
        ((ofFormat (discriminatory (Fin 2) 2)).game (symmetricSignals (Fin 2) (uniformValues 2)
          (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsBNE β →
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
            (fun _ => zeroSecond) <
          expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => uniformValues 2) β) ∧
    ((((ofFormat (vickrey (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongValue ∧
        ((ofFormat (uniformPrice (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongValue ∧
        ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongBid) ∧
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => pairLaw) strongValue <
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue <
        expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => pairLaw) strongBid) ∧
    (((ofFormat (vickrey (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
          fun i t => flatBid (flatValue i t)).IsBNE (fun i t => flatBid (flatValue i t)) ∧
        ((ofFormat (uniformPrice (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
          fun i t => flatBid (flatValue i t)).IsBNE (fun i t => flatBid (flatValue i t)) ∧
        ((ofFormat (discriminatory (Fin 2) 2)).game
          (SignalStructure.indep fun _ : Fin 2 => unitLaw)
            fun i t => flatBid (flatValue i t)).IsBNEOn (fun i => {s | i = 0 → 0 < s})
              fun i t => flatBid (flatStrategy i t)) ∧
      expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatStrategy i t)) <
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatValue i t)) ∧
      expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatStrategy i t)) <
        expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatValue i t)) := by
  have := unitLaw_prob
  have := pairLaw_prob
  obtain ⟨a1, a2, a3⟩ := claim_14_example_13_1
  obtain ⟨b1, b2, b3⟩ := strong_revenue
  obtain ⟨c1, c2, c3⟩ := flat_example_revenue
  refine ⟨⟨a1.trans_lt a2, fun β hβ hC heq => a1.trans_lt (a3 β hβ hC heq)⟩,
    ⟨⟨(strong_vickrey_equilibrium _).2.1, (strong_uniform_equilibrium _).1,
      strong_discriminatory_equilibrium⟩, ?_, ?_⟩,
    ⟨?_, (flat_uniform_equilibrium _ measurable_flatValue).1, flat_discriminatory_equilibrium⟩,
      ?_, ?_⟩
  · rw [b2, b3]
    norm_num
  · rw [b1, b2]
    norm_num
  · rw [ofFormat_game]
    exact (proposition_13_1_exPost _ _ fun i =>
      measurable_flatBid.comp (measurable_flatValue i)).1
  · rw [c1, c2]
    norm_num
  · rw [c1, c3]
    norm_num

end Krishna.MultiunitRevenue
