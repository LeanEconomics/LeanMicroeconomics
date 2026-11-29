/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.KSPriceGame
import MWGMarketPower.MixedBertrand

/-!
# Kreps–Scheinkman: mixed strategies and the choice of capacities

Tirole, *The Theory of Industrial Organization*, §5.7.2.1-§5.7.2.2, pp. 230-232.

A mixed strategy is a probability measure on prices (its cdf is `footnote_5_30`). Against the
rival's mixed strategy `τ`, a firm charging `p` sells `min{q̄ᵢ, D(p)}` when the rival's price is
higher, the tie quantity when it is equal, and the efficient residual `min{q̄ᵢ, (D(p) − q̄ⱼ)⁺}`
when it is lower; `ksExpSales` is the expectation (`ksExpSales_eq_integral`), `ksPay` the
expected profit. Following Tirole (p. 230: "only prices that maximize firm i's expected profit
are chosen"), `IsKSMixedEqm` says that no price earns more than the equilibrium value and that
almost every price charged earns exactly that value. Pure equilibria are mixed equilibria in Dirac
measures (`ks_mixed_of_pure`).

* `claim_5_7_z` (Lemma 3): in the mixed-strategy region, the firm with the larger capacity
  earns exactly its Stackelberg follower profit `Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))`; `ks_lemma3_le`:
  whenever `q̄ᵢ ≥ q̄ⱼ > 0` it never earns more; `claim_5_7_z_instance`: a genuinely mixed
  equilibrium in the linear example. The proof follows Tirole's steps:
  `claim_5_7_z_step1` (the lower end of the supports), `eq_5_16` (the firm with the higher
  prices earns at most its follower profit), `claim_5_7_z_step3` (no common atom at the top),
  `eq_5_17` (the guarantee `Π^F(q̄ⱼ)`), `footnote_5_32`, `footnote_5_33`, `footnote_5_34`.
* `claim_5_7_x_mixed`: in the pure-strategy region every (mixed) equilibrium pays
  `q̄ᵢP(q̄₁ + q̄₂)`: the reduced form is exactly Cournot.
* `figure_5_13`, `claim_5_7_aa`: `R(q**) ≥ q**` (strictly with a differentiable `P`) and
  `q** ≤ q*`.
* `claim_5_7_ab` = `kreps_scheinkman` (Tirole's §5.7.2.2 result, cited in §5.3): with Cournot
  capacities `q**` (cost `c₀ > 0`), `(P(2q**), P(2q**))` is a price equilibrium, every price
  equilibrium at `(q**, q**)` pays `q**P(2q**)`, and no capacity deviation followed by any price
  equilibrium pays more than `q**[P(2q**) − c₀]`; `claim_5_7_ac`: hence `(q**, q**)` is a Nash
  equilibrium of the reduced capacity game for every selection of price equilibria.
* `claim_5_7_ab_printed`: p. 232's "gets exactly `R(q**){P[R(q**) + q**] − c₀}`" is false: the
  deviator's gross profit is exactly `Π^F(q**)`, so its net profit is strictly less.

Departures: Lemma 3 is proved by a different route from Tirole's sketch (bounds at the bottom and
top of the supports, without the densities he cites); (5.16) and (5.17) are proved as the
inequalities the argument needs; `footnote_5_34` needs `R(q̄ⱼ) ≤ q̄ᵢ`, which Tirole draws from
footnote 32. Existence of mixed equilibria (Dasgupta–Maskin) and uniqueness of the capacity
equilibrium (Kreps–Scheinkman 1983) are cited and not formalised; `claim_5_7_ac` is stated for any
selection of price equilibria.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MeasureTheory Filter Topology

variable {D P : ℝ → ℝ}

/-! ### Mixed strategies in the price game (p. 230) -/

/-- Expected sales of a firm with capacity `qi` charging `p` when its rival (capacity `qj`) plays
the mixed strategy `τ` (efficient rationing, MWG's tie rule). -/
noncomputable def ksExpSales (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) (p : ℝ) : ℝ :=
  τ.real (Set.Ioi p) * min qi (D p) + τ.real {p} * min qi (max (D p / 2) (D p - qj)) +
    τ.real (Set.Iio p) * min qi (max (D p - qj) 0)

/-- Expected profit (`c = 0`) of charging `p` against the mixed strategy `τ`. -/
noncomputable def ksPay (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) (p : ℝ) : ℝ :=
  p * ksExpSales D qi qj τ p

/-- A mixed-strategy equilibrium of the price game with capacities `q̄₁, q̄₂` (Tirole, p. 230):
`σ₁, σ₂` are probability measures on prices with values `V₁, V₂`; no price earns firm `i` more
than `Vᵢ`, and almost every price that firm `i` charges earns exactly `Vᵢ`. -/
def IsKSMixedEqm (D : ℝ → ℝ) (q1 q2 : ℝ) (σ1 σ2 : Measure ℝ) (V1 V2 : ℝ) : Prop :=
  IsProbabilityMeasure σ1 ∧ IsProbabilityMeasure σ2 ∧
    (∀ p, ksPay D q1 q2 σ2 p ≤ V1) ∧ (∀ᵐ p ∂σ1, ksPay D q1 q2 σ2 p = V1) ∧
    (∀ p, ksPay D q2 q1 σ1 p ≤ V2) ∧ ∀ᵐ p ∂σ2, ksPay D q2 q1 σ1 p = V2

theorem IsKSMixedEqm.symm {q1 q2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) : IsKSMixedEqm D q2 q1 σ2 σ1 V2 V1 :=
  ⟨E.2.1, E.1, E.2.2.2.2.1, E.2.2.2.2.2, E.2.2.1, E.2.2.2.1⟩

/-- Expected sales are the integral of the sales against the rival's mixed strategy. -/
theorem ksExpSales_eq_integral (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (p : ℝ) : ksExpSales D qi qj τ p = ∫ p', capSales D qi qj p p' ∂τ := by
  have hfun : (fun p' => capSales D qi qj p p') = fun p' =>
      (Set.Ioi p).indicator (fun _ => min qi (D p)) p' +
        ({p} : Set ℝ).indicator (fun _ => min qi (max (D p / 2) (D p - qj))) p' +
        (Set.Iio p).indicator (fun _ => min qi (max (D p - qj) 0)) p' := by
    funext p'
    rcases lt_trichotomy p p' with h | h | h
    · rw [capSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']),
        Set.indicator_of_notMem (by simp [h.le])]
      ring
    · rw [← h, capSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), Set.indicator_of_notMem (by simp)]
      ring
    · rw [capSales_gt h, Set.indicator_of_notMem (by simp [h.le]),
        Set.indicator_of_notMem (by simp [h.ne]), Set.indicator_of_mem (Set.mem_Iio.2 h)]
      ring
  rw [hfun, integral_add, integral_add, integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton p),
    integral_indicator_const _ measurableSet_Iio]
  · simp only [smul_eq_mul]
    rfl
  · exact (integrable_const _).indicator measurableSet_Ioi
  · exact (integrable_const _).indicator (measurableSet_singleton p)
  · exact ((integrable_const _).indicator measurableSet_Ioi).add
      ((integrable_const _).indicator (measurableSet_singleton p))
  · exact (integrable_const _).indicator measurableSet_Iio

/-- Against a pure strategy `p'` (a Dirac measure) expected sales are MWG's `capSales`. -/
theorem ksExpSales_dirac (D : ℝ → ℝ) (qi qj p p' : ℝ) :
    ksExpSales D qi qj (Measure.dirac p') p = capSales D qi qj p p' := by
  rw [ksExpSales_eq_integral, integral_dirac]

/-- A pure-strategy equilibrium (`IsCapNE` with `c = 0`) is a mixed-strategy equilibrium in
Dirac measures. -/
theorem ks_mixed_of_pure {q1 q2 p1 p2 : ℝ} (hne : IsCapNE D 0 q1 q2 p1 p2) :
    IsKSMixedEqm D q1 q2 (Measure.dirac p1) (Measure.dirac p2) (capProfit D 0 q1 q2 p1 p2)
      (capProfit D 0 q2 q1 p2 p1) := by
  have e : ∀ qi qj p p', ksPay D qi qj (Measure.dirac p') p = capProfit D 0 qi qj p p' := by
    intro qi qj p p'
    unfold ksPay capProfit
    rw [ksExpSales_dirac, sub_zero]
  refine ⟨inferInstance, inferInstance, fun p => ?_, ?_, fun p => ?_, ?_⟩
  · rw [e]; exact hne.1 p
  · rw [ae_dirac_eq, Filter.eventually_pure, e]
  · rw [e]; exact hne.2 p
  · rw [ae_dirac_eq, Filter.eventually_pure, e]

/-! ### Elementary bounds on expected sales -/

theorem ks_real_sum (τ : Measure ℝ) [IsProbabilityMeasure τ] (p : ℝ) :
    τ.real (Set.Ioi p) + τ.real {p} + τ.real (Set.Iio p) = 1 := by
  have h1 : τ.real (Set.Ici p) = τ.real {p} + τ.real (Set.Ioi p) := by
    rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]
  have h2 : τ.real (Set.Iio p) = 1 - τ.real (Set.Ici p) := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  linarith

theorem ks_real_Ici (τ : Measure ℝ) [IsProbabilityMeasure τ] (p : ℝ) :
    τ.real (Set.Ici p) = τ.real {p} + τ.real (Set.Ioi p) := by
  rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]

/-- The three possible sales: residual `≤` tie `≤` full demand `≤` residual `+ q̄ⱼ`. -/
theorem ks_sales_order {q1 q2 d : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hd : 0 ≤ d) :
    min q1 (max (d - q2) 0) ≤ min q1 (max (d / 2) (d - q2)) ∧
      min q1 (max (d / 2) (d - q2)) ≤ min q1 d ∧ 0 ≤ min q1 (max (d - q2) 0) ∧
      min q1 d ≤ min q1 (max (d - q2) 0) + q2 := by
  refine ⟨min_le_min le_rfl (max_le (le_max_right _ _) (le_max_of_le_left (by linarith))),
    min_le_min le_rfl (max_le (by linarith) (by linarith)), le_min hq1 (le_max_right _ _), ?_⟩
  rcases le_total q1 (max (d - q2) 0) with h | h
  · rw [min_eq_left h]; linarith [min_le_left q1 d]
  · rw [min_eq_right h]; linarith [min_le_right q1 d, le_max_left (d - q2) 0]

variable (τ : Measure ℝ) [IsProbabilityMeasure τ]

theorem ks_es_le_res {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    ksExpSales D q1 q2 τ p ≤ min q1 (max (D p - q2) 0) + q2 * τ.real (Set.Ici p) := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have hI := ks_real_Ici τ p
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  unfold ksExpSales
  rw [hI]
  nlinarith [mul_le_mul_of_nonneg_left o4 w1, mul_le_mul_of_nonneg_left (o2.trans o4) w2]

theorem ks_es_le_cap {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    ksExpSales D q1 q2 τ p ≤ min q1 (D p) := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  have w3 : 0 ≤ τ.real (Set.Iio p) := measureReal_nonneg
  unfold ksExpSales
  nlinarith [mul_le_mul_of_nonneg_left o2 w2, mul_le_mul_of_nonneg_left (o1.trans o2) w3]

theorem ks_es_ge {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    τ.real (Set.Ioi p) * min q1 (D p) + (1 - τ.real (Set.Ioi p)) * min q1 (max (D p - q2) 0) ≤
      ksExpSales D q1 q2 τ p := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  unfold ksExpSales
  nlinarith [mul_le_mul_of_nonneg_left o1 w2]

theorem ks_es_ge_res {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    min q1 (max (D p - q2) 0) ≤ ksExpSales D q1 q2 τ p := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have h := ks_es_ge τ (D := D) (p := p) hq1 hq2 hD
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left (o1.trans o2) w1]

theorem ks_es_nonneg {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    0 ≤ ksExpSales D q1 q2 τ p :=
  (ks_sales_order hq1 hq2 hD).2.2.1.trans (ks_es_ge_res τ hq1 hq2 hD)

/-- If the rival charges more than `p` almost surely, the firm sells `min{q̄ᵢ, D(p)}`. -/
theorem ks_es_of_null {q1 q2 p : ℝ} (h : τ (Set.Iic p) = 0) :
    ksExpSales D q1 q2 τ p = min q1 (D p) := by
  have h1 : τ.real {p} = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h)
  have h2 : τ.real (Set.Iio p) = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null Set.Iio_subset_Iic_self h)
  have hs := ks_real_sum τ p
  unfold ksExpSales
  rw [h1, h2] at *
  rw [show τ.real (Set.Ioi p) = 1 by linarith]
  ring

omit [IsProbabilityMeasure τ] in
theorem ks_pay_zero (D : ℝ → ℝ) (q1 q2 : ℝ) : ksPay D q1 q2 τ 0 = 0 := by
  unfold ksPay; ring

/-! ### Lemma 3: the steps of the proof (pp. 230-231) -/

/-- **Step (3) of the proof of Lemma 3** (Tirole, p. 231): both firms cannot have an atom at the
top price `t` of the supports when `t > P(q̄₁ + q̄₂)` (i.e. `D(t) < q̄ᵢ + q̄ⱼ`): the firm with the
larger capacity (`D(t) < 2q̄ᵢ`) fails to sell its demand at the tie with positive probability and
gains by charging slightly less than `t`. Stated for that firm: if its rival has an atom at `t`
and charges more than `t` with probability `0`, `t` is not an optimal price. -/
theorem claim_5_7_z_step3 (H : KSDemand D P) {qi qj V t : ℝ} (hqi : 0 ≤ qi) (hqj : 0 < qj)
    (ht : 0 < t) (hD0 : 0 < D t) (hDq : D t < qi + qj) (hD2 : D t < 2 * qi)
    (ha : 0 < τ.real {t}) (hup : τ.real (Set.Ioi t) = 0) (hV : ksPay D qi qj τ t = V)
    (hbr : ∀ p, ksPay D qi qj τ p ≤ V) : False := by
  have hs := ks_real_sum τ t
  have hIio : τ.real (Set.Iio t) = 1 - τ.real {t} := by linarith
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hqi hqj.le (H.nonneg t)
  set a := τ.real {t} with ha_def
  set A := min qi (D t) with hA_def
  set T := min qi (max (D t / 2) (D t - qj)) with hT_def
  set Rs := min qi (max (D t - qj) 0) with hRs_def
  have hM : max (D t / 2) (D t - qj) < qi := max_lt (by linarith) (by linarith)
  have hTA : T < A := by
    rw [hT_def, min_eq_right hM.le]
    exact lt_min hM (max_lt (by linarith) (by linarith))
  have ha1 : a ≤ 1 := measureReal_le_one
  have hpayt : ksPay D qi qj τ t = t * (a * T + (1 - a) * Rs) := by
    unfold ksPay ksExpSales
    rw [hup, hIio]
    ring
  set X := a * A + (1 - a) * Rs with hX
  set Y := a * T + (1 - a) * Rs with hY
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ T := o3.trans o1
    have : 0 ≤ (1 - a) * Rs := mul_nonneg (by linarith) o3
    have : 0 ≤ a * T := mul_nonneg ha.le (o3.trans o1)
    linarith
  have hXY : Y < X := by
    have : a * T < a * A := mul_lt_mul_of_pos_left hTA ha
    linarith
  have hX0 : 0 < X := lt_of_le_of_lt hY0 hXY
  set p' := t * (X + Y) / (2 * X) with hp'
  have hp'0 : 0 ≤ p' := by positivity
  have hp't : p' < t := by
    rw [hp', div_lt_iff₀ (by positivity)]
    nlinarith
  -- the deviation `p'` earns at least `p'X`
  have hDp : D t ≤ D p' := ks_D_antitone H hp't.le
  have hA' : A ≤ min qi (D p') := min_le_min le_rfl hDp
  have hRs' : Rs ≤ min qi (max (D p' - qj) 0) :=
    min_le_min le_rfl (max_le_max (by linarith) le_rfl)
  have hw : a ≤ τ.real (Set.Ioi p') :=
    measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hp't))
  have hw1 : τ.real (Set.Ioi p') ≤ 1 := measureReal_le_one
  have hge := ks_es_ge τ (D := D) (p := p') hqi hqj.le (H.nonneg p')
  have hES : X ≤ ksExpSales D qi qj τ p' := by
    have hAR : Rs ≤ A := o1.trans o2
    nlinarith [mul_le_mul_of_nonneg_left hA' (show 0 ≤ τ.real (Set.Ioi p') by linarith),
      mul_le_mul_of_nonneg_left hRs' (show 0 ≤ 1 - τ.real (Set.Ioi p') by linarith),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ A - Rs by linarith)]
  have hdev : p' * X ≤ ksPay D qi qj τ p' := mul_le_mul_of_nonneg_left hES hp'0
  have hval : p' * X = t * (X + Y) / 2 := by rw [hp']; field_simp
  have := hbr p'
  rw [← hV, hpayt] at this
  nlinarith [mul_pos ht (sub_pos.2 hXY)]

/-- A null set and its complement cannot both be null for a probability measure. -/
theorem ks_not_both_null {s t : Set ℝ} (hs : τ s = 0) (ht : τ t = 0)
    (hst : s ∪ t = Set.univ) : False := by
  have := measure_union_null hs ht
  rw [hst, measure_univ] at this
  exact one_ne_zero this

theorem ks_Ioi_iUnion (t : ℝ) :
    Set.Ioi t = ⋃ n : ℕ, Set.Ioi (t + 1 / ((n : ℝ) + 1)) := by
  ext p
  simp only [Set.mem_Ioi, Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem ks_Iio_iUnion (t : ℝ) :
    Set.Iio t = ⋃ n : ℕ, Set.Iio (t - 1 / ((n : ℝ) + 1)) := by
  ext p
  simp only [Set.mem_Iio, Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **Step (1) of the proof of Lemma 3** (Tirole, p. 230), with footnote 31. Let `p̲` be the lower
bound of the support of firm 1's strategy. If firm 1 earns `V₁ > 0`, then
`V₁ ≤ p̲·min{q̄₁, D(p̲)}` (at prices `p ≥ p̲` firm 1 sells at most `min{q̄₁, D(p)}`; by continuity,
footnote 31, when `p̲` is an infimum), while at every `p ∈ [0, p̲)` firm 2 undercuts firm 1 with
probability one and so earns at least `p·min{q̄₂, D(p)}`. -/
theorem claim_5_7_z_step1 (H : KSDemand D P) {q1 q2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hV1 : 0 < V1) :
    ∃ b, 0 ≤ b ∧ V1 ≤ b * min q1 (D b) ∧ ∀ p, 0 ≤ p → p < b → p * min q2 (D p) ≤ V2 := by
  obtain ⟨hσ1, hσ2, hbr1, hae1, hbr2, hae2⟩ := E
  have hA : ∀ᵐ p ∂σ1, 0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1 := by
    filter_upwards [hae1] with p hp
    have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, hp⟩
    by_contra h
    push Not at h
    have : ksExpSales D q1 q2 σ2 p ≤ 0 := hcap.trans ((min_le_right _ _).trans h)
    have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le this
    linarith
  have h0S : σ1 (Set.Iio 0) = 0 := by
    have hsub : Set.Iio (0 : ℝ) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      linarith [hc.1, Set.mem_Iio.1 hp]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hP0 : σ1 (Set.Ici (P 0)) = 0 := by
    have hsub : Set.Ici (P 0) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      have := H.choke p hp
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hbdd : BddAbove {a : ℝ | σ1 (Set.Iio a) = 0} := by
    refine ⟨P 0, fun a ha => ?_⟩
    by_contra h
    push Not at h
    refine ks_not_both_null σ1 ha hP0 (Set.eq_univ_of_forall fun x => ?_)
    rcases lt_or_ge x a with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Set.mem_Ici.2 (h.le.trans h'))
  have hne : ({a : ℝ | σ1 (Set.Iio a) = 0}).Nonempty := ⟨0, h0S⟩
  set b := sSup {a : ℝ | σ1 (Set.Iio a) = 0} with hbdef
  have hb0 : 0 ≤ b := le_csSup hbdd h0S
  have hIio : σ1 (Set.Iio b) = 0 := by
    rw [ks_Iio_iUnion b]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hab⟩ := exists_lt_of_lt_csSup hne
      (show b - 1 / ((n : ℝ) + 1) < b by linarith)
    exact measure_mono_null (Set.Iio_subset_Iio hab.le) ha
  refine ⟨b, hb0, ?_, fun p hp0 hpb => ?_⟩
  · have hup : ∀ ε, 0 < ε → V1 ≤ (b + ε) * min q1 (D b) := by
      intro ε hε
      have hne' : σ1 (Set.Ico b (b + ε)) ≠ 0 := by
        intro h0
        have hm : b + ε ∈ {a : ℝ | σ1 (Set.Iio a) = 0} := by
          change σ1 (Set.Iio (b + ε)) = 0
          rw [← Set.Iio_union_Ico_eq_Iio (show b ≤ b + ε by linarith)]
          exact measure_union_null hIio h0
        have := le_csSup hbdd hm
        linarith
      obtain ⟨p, ⟨hpl, hpu⟩, -, -, hpay⟩ := mb_exists_mem hne' hA
      have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      have hm : min q1 (D p) ≤ min q1 (D b) := min_le_min le_rfl (ks_D_antitone H hpl)
      have hm0 : 0 ≤ min q1 (D p) := le_min hq1 (H.nonneg p)
      calc V1 = p * ksExpSales D q1 q2 σ2 p := hpay.symm
        _ ≤ p * min q1 (D p) := mul_le_mul_of_nonneg_left hcap (by linarith)
        _ ≤ (b + ε) * min q1 (D b) := mul_le_mul hpu.le hm hm0 (by linarith)
    have hm0 : 0 ≤ min q1 (D b) := le_min hq1 (H.nonneg b)
    by_contra hlt
    push Not at hlt
    have hε : 0 < (V1 - b * min q1 (D b)) / (min q1 (D b) + 1) :=
      div_pos (by linarith) (by linarith)
    have h := hup _ hε
    have : (V1 - b * min q1 (D b)) / (min q1 (D b) + 1) * min q1 (D b) <
        V1 - b * min q1 (D b) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · have hnull : σ1 (Set.Iic p) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 hpb) hIio
    have := hbr2 p
    unfold ksPay at this
    rwa [ks_es_of_null σ1 hnull] at this

/-- **Equation (5.16)** (Tirole, p. 231), in the form the proof of Lemma 3 uses. Suppose firm 1
earns more than `C₁`, a bound on its undercut profit `p·min{q̄₁, (D(p) − q̄₂)⁺}`. Then almost every
price of firm 1 is matched or undercut by firm 2 with positive probability, so firm 2 names the
highest prices: at the top `p̄` of its support firm 1 has no atom (step (3)) and firm 2 is undercut
almost surely, so firm 2 earns at most any bound `C₂` on its undercut profit
`p·min{q̄₂, (D(p) − q̄₁)⁺}`; with `C₂ = Π^F(q̄₁)` this is "the top firm earns `Π^F`". -/
theorem eq_5_16 (H : KSDemand D P) {q1 q2 V1 V2 C1 C2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (h1 : ∀ p, p * min q1 (max (D p - q2) 0) ≤ C1)
    (h2 : ∀ p, p * min q2 (max (D p - q1) 0) ≤ C2) (hV : C1 < V1) : V2 ≤ C2 := by
  obtain ⟨hσ1, hσ2, hbr1, hae1, hbr2, hae2⟩ := E
  have hC1 : 0 ≤ C1 := by have := h1 0; rwa [zero_mul] at this
  have hC2 : 0 ≤ C2 := by have := h2 0; rwa [zero_mul] at this
  by_contra hV2
  push Not at hV2
  have hA : ∀ᵐ p ∂σ1, 0 < p ∧ 0 < σ2.real (Set.Ici p) ∧ D p < q1 + q2 ∧
      ksPay D q1 q2 σ2 p = V1 := by
    filter_upwards [hae1] with p hp
    have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, ?_, hp⟩
    · by_contra h
      push Not at h
      have hz : σ2.real (Set.Ici p) = 0 := le_antisymm h measureReal_nonneg
      have hle := ks_es_le_res σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      rw [hz, mul_zero, add_zero] at hle
      have : ksPay D q1 q2 σ2 p ≤ p * min q1 (max (D p - q2) 0) :=
        mul_le_mul_of_nonneg_left hle hp0.le
      linarith [h1 p]
    · by_contra h
      push Not at h
      have hRs : min q1 (max (D p - q2) 0) = q1 := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      have : ksPay D q1 q2 σ2 p ≤ p * min q1 (max (D p - q2) 0) := by
        rw [hRs]
        exact mul_le_mul_of_nonneg_left (hcap.trans (min_le_left _ _)) hp0.le
      linarith [h1 p]
  have hB : ∀ᵐ p ∂σ2, 0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2 := by
    filter_upwards [hae2] with p hp
    have hES0 := ks_es_nonneg σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hcap := ks_es_le_cap σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q2 q1 σ1 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, hp⟩
    by_contra h
    push Not at h
    have : ksExpSales D q2 q1 σ1 p ≤ 0 := hcap.trans ((min_le_right _ _).trans h)
    have : ksPay D q2 q1 σ1 p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le this
    linarith
  -- the top `t` of firm 2's support
  have hT0 : ∀ a, σ2 (Set.Ioi a) = 0 → 0 ≤ a := by
    intro a ha
    by_contra h
    push Not at h
    have hsub : Set.Iic a ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2)} := by
      intro p hp hc
      linarith [hc.1, Set.mem_Iic.1 hp]
    exact ks_not_both_null σ2 (measure_mono_null hsub (ae_iff.1 hB)) ha Set.Iic_union_Ioi
  have hP0T : σ2 (Set.Ioi (P 0)) = 0 := by
    have hsub : Set.Ioi (P 0) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2)} := by
      intro p hp hc
      have := H.choke p (le_of_lt hp)
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hB)
  have hTne : ({a : ℝ | σ2 (Set.Ioi a) = 0}).Nonempty := ⟨P 0, hP0T⟩
  have hbdd : BddBelow {a : ℝ | σ2 (Set.Ioi a) = 0} := ⟨0, fun a ha => hT0 a ha⟩
  set t := sInf {a : ℝ | σ2 (Set.Ioi a) = 0} with htdef
  have ht0 : 0 ≤ t := le_csInf hTne fun a ha => hT0 a ha
  have hσ2t : σ2 (Set.Ioi t) = 0 := by
    rw [ks_Ioi_iUnion t]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hTne
      (show t < t + 1 / ((n : ℝ) + 1) by linarith)
    exact measure_mono_null (Set.Ioi_subset_Ioi hat.le) ha
  have htpos : ∀ ε, 0 < ε → σ2 (Set.Ioi (t - ε)) ≠ 0 := by
    intro ε hε h
    have := csInf_le hbdd (show t - ε ∈ {a : ℝ | σ2 (Set.Ioi a) = 0} from h)
    linarith
  have hσ1t : σ1 (Set.Ioi t) = 0 := by
    have hsub : Set.Ioi t ⊆ {p | ¬(0 < p ∧ 0 < σ2.real (Set.Ici p) ∧ D p < q1 + q2 ∧
        ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      have h0 : σ2 (Set.Ici p) = 0 := measure_mono_null (Set.Ici_subset_Ioi.2 hp) hσ2t
      have : σ2.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hσ2tR : σ2.real (Set.Ioi t) = 0 := (measureReal_eq_zero_iff).2 hσ2t
  have hσ1tR : σ1.real (Set.Ioi t) = 0 := (measureReal_eq_zero_iff).2 hσ1t
  -- step (3): firm 1 has no atom at `t`
  have hatom : σ1 {t} = 0 := by
    by_contra hne
    obtain ⟨p, hp, htp, hIci, hDq, hpay1⟩ := mb_exists_mem hne hA
    rw [Set.mem_singleton_iff] at hp
    rw [hp] at htp hIci hDq hpay1
    have ha2 : 0 < σ2.real {t} := by have := ks_real_Ici σ2 t; linarith
    have ha1 : 0 < σ1.real {t} :=
      lt_of_le_of_ne measureReal_nonneg fun h => hne ((measureReal_eq_zero_iff).1 h.symm)
    have hne2 : σ2 {t} ≠ 0 := fun h => by
      rw [(measureReal_eq_zero_iff).2 h] at ha2
      exact lt_irrefl 0 ha2
    obtain ⟨p2, hp2, -, -, hpay2⟩ := mb_exists_mem hne2 hB
    rw [Set.mem_singleton_iff] at hp2
    rw [hp2] at hpay2
    have hES1 := ks_es_le_cap σ2 (D := D) (p := t) hq1 hq2 (H.nonneg t)
    have hES2 := ks_es_le_cap σ1 (D := D) (p := t) hq2 hq1 (H.nonneg t)
    have hpos1 : 0 < ksExpSales D q1 q2 σ2 t := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htp.le h
      linarith
    have hpos2 : 0 < ksExpSales D q2 q1 σ1 t := by
      by_contra h
      push Not at h
      have : ksPay D q2 q1 σ1 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htp.le h
      linarith
    have hD0 : 0 < D t := lt_of_lt_of_le hpos1 (hES1.trans (min_le_right _ _))
    have hq1p : 0 < q1 := lt_of_lt_of_le hpos1 (hES1.trans (min_le_left _ _))
    have hq2p : 0 < q2 := lt_of_lt_of_le hpos2 (hES2.trans (min_le_left _ _))
    rcases le_total q2 q1 with h | h
    · exact claim_5_7_z_step3 σ2 H hq1 hq2p htp hD0 hDq (by linarith) ha2 hσ2tR hpay1 hbr1
    · exact claim_5_7_z_step3 σ1 H hq2 hq1p htp hD0 (by linarith) (by linarith) ha1 hσ1tR
        hpay2 hbr2
  -- firm 1's mass just below `t` vanishes
  have hanti : Antitone fun n : ℕ => Set.Ico (t - 1 / ((n : ℝ) + 1)) t := by
    intro m n hmn
    refine Set.Ico_subset_Ico ?_ le_rfl
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hinter : (⋂ n : ℕ, Set.Ico (t - 1 / ((n : ℝ) + 1)) t) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    rw [Set.mem_iInter] at hp
    by_cases hpt : p < t
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hpt)
      have := (hp n).1
      linarith
    · exact hpt (hp 0).2
  have hlim : Tendsto (fun n : ℕ => σ1 (Set.Ico (t - 1 / ((n : ℝ) + 1)) t)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := σ1)
      (s := fun n : ℕ => Set.Ico (t - 1 / ((n : ℝ) + 1)) t)
      (fun _ => measurableSet_Ico.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at this
    exact this
  have key : ∀ η, 0 < η → V2 ≤ C2 + t * q1 * η := by
    intro η hη
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hlim (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.2 hη)
    have hsN := hN N le_rfl
    have hδ : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hne : σ2 (Set.Ioc (t - 1 / ((N : ℝ) + 1)) t) ≠ 0 := by
      intro h0
      apply htpos _ hδ
      rw [← Set.Ioc_union_Ioi_eq_Ioi (show t - 1 / ((N : ℝ) + 1) ≤ t by linarith)]
      exact measure_union_null h0 hσ2t
    obtain ⟨p, ⟨hpl, hpu⟩, hp0, -, hpay⟩ := mb_exists_mem hne hB
    have hES := ks_es_le_res σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hIci : σ1.real (Set.Ici p) ≤ η := by
      have hsub : Set.Ici p ⊆ Set.Ico (t - 1 / ((N : ℝ) + 1)) t ∪ ({t} ∪ Set.Ioi t) := by
        intro x hx
        rw [Set.mem_Ici] at hx
        rcases lt_trichotomy x t with h | h | h
        · exact Or.inl ⟨by linarith, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h0 : σ1 ({t} ∪ Set.Ioi t) = 0 := measure_union_null hatom hσ1t
      have hle : σ1 (Set.Ici p) ≤ σ1 (Set.Ico (t - 1 / ((N : ℝ) + 1)) t) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      rw [measureReal_def]
      have e1 := ENNReal.toReal_mono (measure_ne_top _ _) hle
      have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsN
      rw [ENNReal.toReal_ofReal hη.le] at e2
      linarith
    have hq1σ : q1 * σ1.real (Set.Ici p) ≤ q1 * η := mul_le_mul_of_nonneg_left hIci hq1
    have hm : p * (q1 * σ1.real (Set.Ici p)) ≤ t * (q1 * η) :=
      mul_le_mul hpu hq1σ (mul_nonneg hq1 measureReal_nonneg) ht0
    have hle2 : ksPay D q2 q1 σ1 p ≤
        p * (min q2 (max (D p - q1) 0) + q1 * σ1.real (Set.Ici p)) :=
      mul_le_mul_of_nonneg_left hES hp0.le
    have := h2 p
    rw [hpay] at hle2
    nlinarith
  have htq : 0 ≤ t * q1 := mul_nonneg ht0 hq1
  have hη : 0 < (V2 - C2) / (2 * (t * q1 + 1)) := div_pos (by linarith) (by linarith)
  have h := key _ hη
  have : t * q1 * ((V2 - C2) / (2 * (t * q1 + 1))) < V2 - C2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [mul_nonneg htq (sub_nonneg.2 hV2.le)]
  linarith

/-- **Equation (5.17)** (Tirole, p. 231): a firm whose capacity is at least its follower output
`R(q̄ⱼ)` can guarantee itself `Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))` by charging `P(q̄ⱼ + R(q̄ⱼ))`,
so its equilibrium profit is at least `Π^F(q̄ⱼ)` (Tirole: `p̲q̄ⱼ ≥ Π^F(q̄ᵢ)`). -/
theorem eq_5_17 (H : KSDemand D P) {q1 q2 V1 V2 b : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hb : IsCournotBRc P 0 q2 b) (hbq : b ≤ q1) : b * P (q2 + b) ≤ V1 := by
  have := E.2.1
  rcases eq_or_lt_of_le hb.1 with h0 | h0
  · rw [← h0, zero_mul]
    have := E.2.2.1 0
    rwa [ks_pay_zero] at this
  · have hpos := ks_br_pos_price H hq2 hb h0
    rw [add_comm] at hpos
    have hxD : D (P (q2 + b)) = q2 + b := H.inv _ (by linarith)
    have hres := ks_es_ge_res σ2 (D := D) (p := P (q2 + b)) hq1 hq2 (H.nonneg _)
    rw [hxD, show q2 + b - q2 = b by ring, max_eq_left hb.1, min_eq_right hbq] at hres
    have := E.2.2.1 (P (q2 + b))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]

/-- **Footnote 32** (Tirole, p. 231). If the firm charging the highest price sells
`q ≠ R(q̄ⱼ)` along its residual demand (`p̄ = P(q + q̄ⱼ)`), it earns strictly less than the follower
profit; if `q > R(q̄ⱼ)` it does better by raising its price to `P(q̄ⱼ + R(q̄ⱼ)) > p̄`. -/
theorem footnote_5_32 (H : KSDemand D P) {r b q : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hq : 0 ≤ q) (hqb : q ≠ b) :
    q * P (q + r) < b * P (b + r) ∧ (b < q → P (q + r) < P (b + r)) := by
  refine ⟨?_, fun h => ks_P_anti H (by linarith [hb.1]) (by linarith)⟩
  by_contra h
  push Not at h
  have hqbr : IsCournotBRc P 0 r q := by
    refine ⟨hq, fun y hy => ?_⟩
    have := ks_br hb hy
    rw [sub_zero, sub_zero]
    linarith [mul_comm (P (y + r)) y, mul_comm (P (q + r)) q]
  exact hqb (claim_5_7_t H hr hqbr hb)

/-- **Footnote 33** (Tirole, p. 231). Total output `x + R(x)` along the reaction function is
nondecreasing (the reaction curve has slope `≥ −1`), so `q̄ᵢ ≤ q̄ⱼ` implies
`P[q̄ⱼ + R(q̄ⱼ)] ≤ P[q̄ᵢ + R(q̄ᵢ)]`. (Monotone comparative statics; no derivatives needed. The
strict version is `footnote_5_33_strict`.) -/
theorem footnote_5_33 (H : KSDemand D P) {x x' b b' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x')
    (hb : IsCournotBRc P 0 x b) (hb' : IsCournotBRc P 0 x' b') :
    x + b ≤ x' + b' ∧ P (x' + b') ≤ P (x + b) := by
  have key : x + b ≤ x' + b' := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hxx with e | e
    · rw [← e] at hb' hlt
      have := claim_5_7_t H hx hb hb'
      linarith
    · have h1 := ks_br hb' (y := x + b - x') (by linarith [hb'.1])
      have h2 := ks_br hb (y := x' + b' - x) (by linarith [hb'.1])
      rw [show x + b - x' + x' = x + b by ring] at h1
      rw [show x' + b' - x + x = x' + b' by ring] at h2
      have hP := ks_P_anti H (by linarith [hb'.1]) hlt
      rw [add_comm b' x'] at h1
      rw [add_comm b x] at h2
      nlinarith [mul_lt_mul_of_pos_left hP (show 0 < x' - x by linarith)]
  exact ⟨key, ks_P_le H (by linarith [hb.1]) key⟩

/-- The first-order condition at an interior maximum of `y ↦ y(P(y + x) − c)`. -/
theorem ks_foc {P' : ℝ → ℝ} (hP' : ∀ Q, HasDerivAt P (P' Q) Q) {x b c : ℝ} (hb0 : 0 < b)
    (hmax : ∀ y, 0 ≤ y → y * (P (y + x) - c) ≤ b * (P (b + x) - c)) :
    P (b + x) - c + b * P' (b + x) = 0 := by
  have h1 : HasDerivAt (fun y => P (y + x)) (P' (b + x)) b := (hP' (b + x)).comp_add_const b x
  have hd : HasDerivAt (fun y => y * (P (y + x) - c))
      (1 * (P (b + x) - c) + b * P' (b + x)) b :=
    (hasDerivAt_id' b).mul (h1.sub_const c)
  have hloc : IsLocalMax (fun y => y * (P (y + x) - c)) b :=
    Filter.mem_of_superset (lt_mem_nhds hb0) fun y hy => hmax y (le_of_lt hy)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Footnote 33**, strict form (Tirole, p. 231: "reaction curves ... have slope `> −1`, as can
easily be shown by differentiating the first-order conditions"). With `P` differentiable, if
`0 ≤ x < x'` and `P(x') > 0`, then `x + R(x) < x' + R(x')` and
`P[x' + R(x')] < P[x + R(x)]`. -/
theorem footnote_5_33_strict (H : KSDemand D P) {P' : ℝ → ℝ}
    (hP' : ∀ Q, HasDerivAt P (P' Q) Q) {x x' b b' : ℝ} (hx : 0 ≤ x) (hxx : x < x')
    (hpos : 0 < P x') (hb : IsCournotBRc P 0 x b) (hb' : IsCournotBRc P 0 x' b') :
    x + b < x' + b' ∧ P (x' + b') < P (x + b) := by
  have hle := (footnote_5_33 H hx hxx.le hb hb').1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hP' x').continuousAt.eventually (lt_mem_nhds hpos))
  have hy : 0 < P (x' + ε / 2) := hball (by
    rw [Real.dist_eq, show x' + ε / 2 - x' = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith)
  have hprof' : 0 < b' * P (b' + x') := by
    have := ks_br hb' (y := ε / 2) (by positivity)
    rw [add_comm (ε / 2) x'] at this
    have : 0 < ε / 2 * P (x' + ε / 2) := mul_pos (by positivity) hy
    linarith
  have hb'0 : 0 < b' := by
    rcases eq_or_lt_of_le hb'.1 with h | h
    · rw [← h, zero_mul] at hprof'; exact absurd hprof' (lt_irrefl 0)
    · exact h
  have hprof : 0 < b * P (b + x) := by
    have := ks_br hb (y := x' - x + ε / 2) (by linarith)
    rw [show x' - x + ε / 2 + x = x' + ε / 2 by ring] at this
    have : 0 < (x' - x + ε / 2) * P (x' + ε / 2) := mul_pos (by linarith) hy
    linarith
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h, zero_mul] at hprof; exact absurd hprof (lt_irrefl 0)
    · exact h
  have key : x + b < x' + b' := by
    rcases eq_or_lt_of_le hle with e | e
    · exfalso
      have f1 := ks_foc hP' (x := x) (b := b) (c := 0) hb0 fun y hy => by
        have := ks_br hb hy
        rw [sub_zero, sub_zero]
        exact this
      have f2 := ks_foc hP' (x := x') (b := b') (c := 0) hb'0 fun y hy => by
        have := ks_br hb' hy
        rw [sub_zero, sub_zero]
        exact this
      rw [show b' + x' = b + x by linarith] at f2 hprof'
      have hd : (b - b') * P' (b + x) = 0 := by linarith
      have hP'0 : P' (b + x) = 0 := by
        rcases mul_eq_zero.1 hd with h | h
        · linarith
        · exact h
      rw [hP'0] at f1
      have : P (b + x) = 0 := by linarith
      rw [this, mul_zero] at hprof'
      exact lt_irrefl 0 hprof'
    · exact e
  exact ⟨key, ks_P_anti H (by linarith) key⟩

/-- **Footnote 34** (Tirole, p. 231). If `q̄ᵢ ≤ q̄ⱼ` and `R(q̄ⱼ) ≤ q̄ᵢ` (which Tirole obtains from
footnote 32), then `Δ ≡ Π^F(q̄ⱼ)q̄ⱼ − Π^F(q̄ᵢ)q̄ᵢ ≤ 0`, where `Π^F(x) = R(x)P(x + R(x))`.
(Proved without the integral: at total output `Q = q̄ⱼ + R(q̄ⱼ)`, the rival output `Q − q̄ᵢ` is
available to the follower of `q̄ᵢ`, and `q̄ᵢ(Q − q̄ᵢ) ≥ q̄ⱼ(Q − q̄ⱼ)`.) -/
theorem footnote_5_34 (H : KSDemand D P) {k K bk bK : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hRK : bK ≤ k) :
    K * (bK * P (K + bK)) ≤ k * (bk * P (k + bk)) := by
  have hy : 0 ≤ K + bK - k := by linarith [hbK.1]
  have h1 := ks_br hbk hy
  rw [show K + bK - k + k = K + bK by ring, add_comm bk k] at h1
  rcases eq_or_lt_of_le hbK.1 with h0 | h0
  · rw [← h0, zero_mul, mul_zero]
    have := ks_br_nonneg hbk
    rw [add_comm] at this
    exact mul_nonneg hk this
  · have hP := (ks_br_pos_price H (by linarith) hbK h0).le
    rw [add_comm] at hP
    nlinarith [mul_le_mul_of_nonneg_left h1 hk,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hkK) (sub_nonneg.2 hRK)) hP]

/-- **Footnote 34**, strict form (Tirole, p. 231: `Δ < 0`): if `q̄ᵢ < q̄ⱼ`, `R(q̄ⱼ) < q̄ᵢ` and
`P(q̄ⱼ + R(q̄ⱼ)) > 0`, then `Π^F(q̄ⱼ)q̄ⱼ < Π^F(q̄ᵢ)q̄ᵢ`. -/
theorem footnote_5_34_strict {k K bk bK : ℝ} (hk : 0 ≤ k) (hkK : k < K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hRK : bK < k)
    (hP : 0 < P (K + bK)) : K * (bK * P (K + bK)) < k * (bk * P (k + bk)) := by
  have hy : 0 ≤ K + bK - k := by linarith [hbK.1]
  have h1 := ks_br hbk hy
  rw [show K + bK - k + k = K + bK by ring, add_comm bk k] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hk,
    mul_pos (mul_pos (sub_pos.2 hkK) (sub_pos.2 hRK)) hP]

/-- The link between the two firms' profits at the lower end `p̲` of firm 1's support (from
`claim_5_7_z_step1`): if firm 1 has the larger capacity, `V₁q̄₂ ≤ V₂q̄₁`. -/
theorem ks_link (H : KSDemand D P) {k K b V1 V2 : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K) (hb : 0 ≤ b)
    (hV2 : 0 ≤ V2) (h1 : V1 ≤ b * min K (D b))
    (h2 : ∀ p, 0 ≤ p → p < b → p * min k (D p) ≤ V2) : V1 * k ≤ V2 * K := by
  have hm0 : 0 ≤ min k (D b) := le_min hk (H.nonneg b)
  have hlow : b * min k (D b) ≤ V2 := by
    by_contra hlt
    push Not at hlt
    have hmpos : 0 < min k (D b) := by
      rcases eq_or_lt_of_le hm0 with e | e
      · rw [← e, mul_zero] at hlt; linarith
      · exact e
    have hVb : V2 / min k (D b) < b := by rw [div_lt_iff₀ hmpos]; linarith
    have hVm : 0 ≤ V2 / min k (D b) := div_nonneg hV2 hm0
    have hp0 : 0 ≤ (V2 / min k (D b) + b) / 2 := by linarith
    have hpb : (V2 / min k (D b) + b) / 2 < b := by linarith
    have h3 := h2 _ hp0 hpb
    have hmm : min k (D b) ≤ min k (D ((V2 / min k (D b) + b) / 2)) :=
      min_le_min le_rfl (ks_D_antitone H hpb.le)
    have h4 := (mul_le_mul_of_nonneg_left hmm hp0).trans h3
    have h5 : V2 / min k (D b) < (V2 / min k (D b) + b) / 2 := by linarith
    rw [div_lt_iff₀ hmpos] at h5
    linarith
  have hmin : min K (D b) * k ≤ min k (D b) * K := by
    rcases le_total (D b) k with h | h
    · rw [min_eq_right (h.trans hkK), min_eq_right h]
      exact mul_le_mul_of_nonneg_left hkK (H.nonneg b)
    · rw [min_eq_left h, mul_comm k K]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk
  calc V1 * k ≤ b * min K (D b) * k := mul_le_mul_of_nonneg_right h1 hk
    _ = b * (min K (D b) * k) := by ring
    _ ≤ b * (min k (D b) * K) := mul_le_mul_of_nonneg_left hmin hb
    _ = b * min k (D b) * K := by ring
    _ ≤ V2 * K := mul_le_mul_of_nonneg_right hlow (hk.trans hkK)

/-- The upper half of Lemma 3, for any capacities: in any mixed-strategy equilibrium, a firm whose
capacity `q̄ᵢ` is at least its rival's `q̄ⱼ > 0` earns at most its follower profit
`Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))`. -/
theorem ks_lemma3_le (H : KSDemand D P) {k K bk bK V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D K k σ1 σ2 V1 V2) (hk : 0 < k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) : V1 ≤ bk * P (k + bk) := by
  have hK : 0 ≤ K := by linarith
  by_contra hV
  push Not at hV
  have h1 : ∀ p, p * min K (max (D p - k) 0) ≤ bk * P (k + bk) := fun p => by
    have := ks_res_le_br H hk.le hbk hK p
    rwa [add_comm bk k] at this
  have hF : 0 ≤ bk * P (k + bk) := by
    have := ks_br_nonneg hbk
    rwa [add_comm] at this
  obtain ⟨b, hb0, hb1, hb2⟩ := claim_5_7_z_step1 H E hK hk.le (by linarith)
  have hV2 : 0 ≤ V2 := by
    have := E.1
    have := E.2.2.2.2.1 0
    rwa [ks_pay_zero] at this
  have hlink := ks_link H hk.le hkK hb0 hV2 hb1 hb2
  rcases le_total k bK with hc | hc
  · have h2 : ∀ p, p * min k (max (D p - K) 0) ≤ k * P (k + K) := fun p =>
      ks_res_le H hK hbK hk.le le_rfl hc p
    have hV2' := eq_5_16 H E hK hk.le h1 h2 hV
    have hKk : K * P (K + k) ≤ bk * P (bk + k) := ks_br hbk hK
    rw [add_comm bk k, add_comm K k] at hKk
    have : V1 * k ≤ K * P (k + K) * k := by
      nlinarith [mul_le_mul_of_nonneg_right hV2' hK]
    have := le_of_mul_le_mul_right this hk
    linarith
  · have h2 : ∀ p, p * min k (max (D p - K) 0) ≤ bK * P (bK + K) := fun p =>
      ks_res_le_br H hK hbK hk.le p
    have hV2' := eq_5_16 H E hK hk.le h1 h2 hV
    have h34 := footnote_5_34 H hk.le hkK hbk hbK hc
    rw [add_comm bK K] at hV2'
    have : V1 * k ≤ bk * P (k + bk) * k := by
      nlinarith [mul_le_mul_of_nonneg_right hV2' hK]
    have := le_of_mul_le_mul_right this hk
    linarith

/-- **Lemma 3** (Tirole, §5.7.2.1, p. 230). In the mixed-strategy region (`q̄ᵢ > R(q̄ⱼ)` for at
least one firm), in any (mixed-strategy) equilibrium of the price game the firm with the highest
capacity (here firm 1, capacity `q̄₁ = K ≥ q̄₂ = k > 0`) earns exactly its Stackelberg follower
profit `Π¹ = Π^F(q̄₂) = R(q̄₂)P(q̄₂ + R(q̄₂))`. -/
theorem claim_5_7_z (H : KSDemand D P) {k K bk bK V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D K k σ1 σ2 V1 V2) (hk : 0 < k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hmix : bk < K ∨ bK < k) :
    V1 = bk * P (k + bk) := by
  have hbkK : bk ≤ K := by
    rcases hmix with h | h
    · exact h.le
    · have := (footnote_5_33 H hk.le hkK hbk hbK).1
      linarith
  exact le_antisymm (ks_lemma3_le H E hk hkK hbk hbK) (eq_5_17 H E (by linarith) hk.le hbk hbkK)

/-- In the pure-strategy region no (mixed) equilibrium pays firm 1 more than `q̄₁P(q̄₁ + q̄₂)`. -/
theorem ks_pure_region_le (H : KSDemand D P) {q1 q2 b1 b2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) : V1 ≤ q1 * P (q1 + q2) := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  have hDps : D (P (q1 + q2)) = q1 + q2 := H.inv _ (by linarith)
  by_contra hV
  push Not at hV
  have h1 : ∀ p, p * min q1 (max (D p - q2) 0) ≤ q1 * P (q1 + q2) := fun p =>
    ks_res_le H hq2.le hb1 hq1.le le_rfl hqb1 p
  have h2 : ∀ p, p * min q2 (max (D p - q1) 0) ≤ q2 * P (q1 + q2) := fun p => by
    have := ks_res_le H hq1.le hb2 hq2.le le_rfl hqb2 p
    rwa [add_comm q2 q1] at this
  have hV2 := eq_5_16 H E hq1.le hq2.le h1 h2 hV
  have hV1 : 0 < V1 := by have := mul_pos hq1 hpos; linarith
  obtain ⟨b, hb0, hbo1, hbo2⟩ := claim_5_7_z_step1 H E hq1.le hq2.le hV1
  have hbps : P (q1 + q2) < b := by
    by_contra h
    push Not at h
    have : b * min q1 (D b) ≤ P (q1 + q2) * q1 :=
      mul_le_mul h (min_le_left _ _) (le_min hq1.le (H.nonneg b)) hpos.le
    linarith
  have hgt : q2 < D (P (q1 + q2)) := by rw [hDps]; linarith
  have hev : ∀ᶠ p in 𝓝[>] P (q1 + q2), q2 < D p ∧ p < b :=
    nhdsWithin_le_nhds ((H.cont.continuousAt.eventually (lt_mem_nhds hgt)).and
      (Iio_mem_nhds hbps))
  obtain ⟨p, ⟨hDp, hpb⟩, hpp⟩ := (hev.and self_mem_nhdsWithin).exists
  have hpp' : P (q1 + q2) < p := hpp
  have := hbo2 p (by linarith) hpb
  rw [min_eq_left hDp.le] at this
  nlinarith [mul_lt_mul_of_pos_right hpp' hq2]

/-- **Claim** (Tirole, §5.7.2.1, p. 230), for mixed strategies: in the pure-strategy region
(positive capacities under both reaction curves) every equilibrium of the price game, pure or
mixed, pays `Πⁱ = q̄ᵢP(q̄₁ + q̄₂)`: the reduced-form profits have the exact Cournot form. -/
theorem claim_5_7_x_mixed (H : KSDemand D P) {q1 q2 b1 b2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) : V1 = q1 * P (q1 + q2) ∧ V2 = q2 * P (q1 + q2) := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  have hDps : D (P (q1 + q2)) = q1 + q2 := H.inv _ (by linarith)
  have := E.1
  have := E.2.1
  have lo1 : q1 * P (q1 + q2) ≤ V1 := by
    have hres := ks_es_ge_res σ2 (D := D) (p := P (q1 + q2)) hq1.le hq2.le (H.nonneg _)
    rw [hDps, show q1 + q2 - q2 = q1 by ring, max_eq_left hq1.le, min_self] at hres
    have := E.2.2.1 (P (q1 + q2))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]
  have lo2 : q2 * P (q1 + q2) ≤ V2 := by
    have hres := ks_es_ge_res σ1 (D := D) (p := P (q1 + q2)) hq2.le hq1.le (H.nonneg _)
    rw [hDps, show q1 + q2 - q1 = q2 by ring, max_eq_left hq2.le, min_self] at hres
    have := E.2.2.2.2.1 (P (q1 + q2))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]
  have up2 := ks_pure_region_le H E.symm hq2 hq1 hb2 hqb2 hb1 hqb1
  rw [add_comm q2 q1] at up2
  exact ⟨le_antisymm (ks_pure_region_le H E hq1 hq2 hb1 hqb1 hb2 hqb2) lo1,
    le_antisymm up2 lo2⟩

/-! ### §5.7.2.2 Choice of capacities (pp. 231-232) -/

/-- **Figure 5.13** (Tirole, p. 232). Let `q**` maximise `q[P(q + q**) − c₀]` (Cournot capacities
with installation cost `c₀ > 0`), and `R` the second-period reaction function (capacity cost
sunk). Then `R(q**) ≥ q**` (the reaction curves move out once the capacity cost is sunk), and
`q** ≤ q*` for any Cournot capacity `q* = R(q*)` with cost sunk. -/
theorem figure_5_13 (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 ≤ qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    qs ≤ R qs ∧ ∀ qc, 0 ≤ qc → R qc = qc → qs ≤ qc := by
  have h1 : qs ≤ R qs := by
    by_contra h
    push Not at h
    have e1 := ks_br (hR qs hqs0) hqs0
    have e2 := hqs (R qs) (hR qs hqs0).1
    nlinarith [mul_pos hc0 (sub_pos.2 h)]
  refine ⟨h1, fun qc hqc hfix => ?_⟩
  by_contra h
  push Not at h
  have := claim_5_7_t_anti H hqc h.le (hR qc hqc) (hR qs hqs0)
  linarith

/-- **Claim** (Tirole, §5.7.2.2, p. 231): `R(q**) > q**` (strictly), when `P` is
differentiable. -/
theorem claim_5_7_aa (H : KSDemand D P) {P' : ℝ → ℝ} (hP' : ∀ Q, HasDerivAt P (P' Q) Q)
    {R : ℝ → ℝ} (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0)
    (hqs0 : 0 < qs) (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    qs < R qs := by
  rcases eq_or_lt_of_le (figure_5_13 H hR hc0 hqs0.le hqs).1 with e | e
  · exfalso
    have f1 := ks_foc hP' (x := qs) (b := qs) (c := 0) hqs0 fun y hy => by
      have := ks_br (hR qs hqs0.le) hy
      rw [← e] at this
      rw [sub_zero, sub_zero]
      exact this
    have f2 := ks_foc hP' (x := qs) (b := qs) (c := c0) hqs0 hqs
    linarith
  · exact e

/-- **Claim** (Tirole, §5.7.2.2, pp. 231-232: the Kreps–Scheinkman result). Let capacities be
installed at unit cost `c₀ > 0` before the price game (`c = 0`), and let `q**` maximise
`q[P(q + q**) − c₀]` (the Cournot capacities). Then
* `(P(2q**), P(2q**))` is an equilibrium of the price game at `(q**, q**)`;
* every equilibrium (pure or mixed) of that price game pays each firm `q**P(2q**)`;
* after any capacity `q ≥ 0` of firm `j` (rival `q**`), every equilibrium (pure or mixed) of the
  price game pays `j` at most `q**[P(2q**) − c₀]` net of its capacity cost: for
  `q ≤ R(q**)` the reduced form is Cournot (`claim_5_7_x_mixed`), for `q > R(q**)` firm `j` has
  the larger capacity and earns `Π^F(q**)` gross (Lemma 3), at most
  `R(q**)[P(R(q**) + q**) − c₀] ≤ q**[P(2q**) − c₀]` net.
So the Cournot outcome is the outcome of the two-stage game (`claim_5_7_ac`), with second-stage
price `P(2q**)`. -/
theorem claim_5_7_ab (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    IsCapNE D 0 qs qs (P (qs + qs)) (P (qs + qs)) ∧
      (∀ σ1 σ2 V1 V2, IsKSMixedEqm D qs qs σ1 σ2 V1 V2 →
        V1 = qs * P (qs + qs) ∧ V2 = qs * P (qs + qs)) ∧
      ∀ q, 0 ≤ q → ∀ σ1 σ2 V1 V2, IsKSMixedEqm D q qs σ1 σ2 V1 V2 →
        V1 - c0 * q ≤ qs * P (qs + qs) - c0 * qs := by
  have hb := hR qs hqs0.le
  have hRqs := (figure_5_13 H hR hc0 hqs0.le hqs).1
  refine ⟨claim_5_7_w H hqs0.le hqs0.le (by linarith) hb hRqs hb hRqs,
    fun σ1 σ2 V1 V2 E => claim_5_7_x_mixed H E hqs0 hqs0 hb hRqs hb hRqs,
    fun q hq σ1 σ2 V1 V2 E => ?_⟩
  rcases eq_or_lt_of_le hq with h0 | h0
  · have hV : V1 = 0 := by
      have := E.1
      have := E.2.1
      obtain ⟨p, hp⟩ := E.2.2.2.1.exists
      have hES := ks_es_le_cap σ2 (D := D) (p := p) hq hqs0.le (H.nonneg p)
      have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq hqs0.le (H.nonneg p)
      rw [← h0] at hES hES0
      have : ksExpSales D 0 qs σ2 p = 0 := le_antisymm (hES.trans (min_le_left _ _)) hES0
      rw [← hp]
      unfold ksPay
      rw [← h0, this, mul_zero]
    have := hqs 0 le_rfl
    rw [hV, ← h0]
    linarith
  · rcases le_or_gt q (R qs) with hc | hc
    · have hb' := hR q hq
      have hRR : qs ≤ R (R qs) := by
        have := (footnote_5_33 H hqs0.le hRqs hb (hR (R qs) (by linarith))).1
        linarith
      have hqsRq : qs ≤ R q :=
        hRR.trans (claim_5_7_t_anti H hq hc hb' (hR (R qs) (by linarith)))
      have hV := (claim_5_7_x_mixed H E h0 hqs0 hb hc hb' hqsRq).1
      have h2 := hqs q hq
      rw [hV]
      linarith
    · have hle := ks_lemma3_le H E hqs0 (by linarith) hb (hR q hq)
      have h2 := hqs (R qs) hb.1
      rw [add_comm (R qs) qs] at h2
      nlinarith [mul_lt_mul_of_pos_left hc hc0]

/-- **The Kreps–Scheinkman theorem** (Tirole, §5.7.2.2, pp. 231-232; cited in §5.3, p. 216:
with concave demand and efficient rationing the two-stage capacity-then-price game has the
Cournot outcome). Alias of `claim_5_7_ab`. -/
theorem kreps_scheinkman (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    IsCapNE D 0 qs qs (P (qs + qs)) (P (qs + qs)) ∧
      (∀ σ1 σ2 V1 V2, IsKSMixedEqm D qs qs σ1 σ2 V1 V2 →
        V1 = qs * P (qs + qs) ∧ V2 = qs * P (qs + qs)) ∧
      ∀ q, 0 ≤ q → ∀ σ1 σ2 V1 V2, IsKSMixedEqm D q qs σ1 σ2 V1 V2 →
        V1 - c0 * q ≤ qs * P (qs + qs) - c0 * qs :=
  claim_5_7_ab H hR hc0 hqs0 hqs

/-- **Correction** (Tirole, §5.7.2.2, p. 232). Tirole writes that a firm deviating to
`q > R(q**)` "gets exactly `Π^F(q**) = R(q**){P[R(q**) + q**] − c₀}`". By Lemma 3 its gross
profit is exactly `Π^F(q**) = R(q**)P(q** + R(q**))`, so its net profit
`Π^F(q**) − c₀q` is strictly less than the printed `R(q**){P[R(q**) + q**] − c₀}`: "exactly"
should read "at most". -/
theorem claim_5_7_ab_printed (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) {q V1 V2 : ℝ}
    {σ1 σ2 : Measure ℝ} (hq : R qs < q) (E : IsKSMixedEqm D q qs σ1 σ2 V1 V2) :
    V1 = R qs * P (qs + R qs) ∧ V1 - c0 * q < R qs * (P (R qs + qs) - c0) := by
  have hRqs := (figure_5_13 H hR hc0 hqs0.le hqs).1
  have hV := claim_5_7_z H E hqs0 (by linarith) (hR qs hqs0.le) (hR q (by linarith))
    (Or.inl hq)
  refine ⟨hV, ?_⟩
  rw [hV, add_comm qs (R qs)]
  nlinarith [mul_lt_mul_of_pos_left hq hc0]

/-- **Claim** (Tirole, §5.7.2.2, p. 232: "the Cournot equilibrium with cost `c₀` is the
equilibrium in the first-stage capacity game"). For every selection of price-game equilibria
(pure or mixed) after every pair of capacities, the Cournot capacities `(q**, q**)` form a Nash
equilibrium of the reduced capacity game with payoffs `Vᵢ − c₀q̄ᵢ` (by backward induction,
`claim_introII_b`, a subgame-perfect equilibrium). Existence of a price equilibrium in every
subgame (Dasgupta–Maskin) is cited by Tirole and not formalised. -/
theorem claim_5_7_ac (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0))
    (sel : ℝ → ℝ → Measure ℝ × Measure ℝ × ℝ × ℝ)
    (hsel : ∀ q1 q2, 0 ≤ q1 → 0 ≤ q2 → IsKSMixedEqm D q1 q2 (sel q1 q2).1 (sel q1 q2).2.1
      (sel q1 q2).2.2.1 (sel q1 q2).2.2.2) :
    IsNashPair (fun x y : {q : ℝ // 0 ≤ q} => (sel x.1 y.1).2.2.1 - c0 * x.1)
      (fun y x : {q : ℝ // 0 ≤ q} => (sel x.1 y.1).2.2.2 - c0 * y.1) ⟨qs, hqs0.le⟩
      ⟨qs, hqs0.le⟩ := by
  obtain ⟨-, hon, hdev⟩ := claim_5_7_ab H hR hc0 hqs0 hqs
  have e := hon _ _ _ _ (hsel qs qs hqs0.le hqs0.le)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := hdev x.1 x.2 _ _ _ _ (hsel x.1 qs x.2 hqs0.le)
    dsimp only
    rw [e.1]
    linarith
  · have := hdev y.1 y.2 _ _ _ _ (hsel qs y.1 hqs0.le y.2).symm
    dsimp only
    rw [e.2]
    linarith

/-! ### A mixed-strategy equilibrium in the linear example (Lemma 3 is not vacuous) -/

/-- The equilibrium price distribution of the linear example with `q̄₁ = q̄₂ = 1/2`:
`F(p) = (8p − 1)/(16p²)` on `[1/8, 1/4]`, `0` below and `1` above. -/
noncomputable def ksMixCdf (p : ℝ) : ℝ :=
  (8 * max (1 / 8) (min p (1 / 4)) - 1) / (16 * max (1 / 8) (min p (1 / 4)) ^ 2)

theorem ksMixCdf_clamp (p : ℝ) :
    1 / 8 ≤ max (1 / 8 : ℝ) (min p (1 / 4)) ∧ max (1 / 8 : ℝ) (min p (1 / 4)) ≤ 1 / 4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem ksMixCdf_cont : Continuous ksMixCdf := by
  have hc : Continuous fun p : ℝ => max (1 / 8 : ℝ) (min p (1 / 4)) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine ((continuous_const.mul hc).sub continuous_const).div
    (continuous_const.mul (hc.pow 2)) fun p => ?_
  have := (ksMixCdf_clamp p).1
  positivity

theorem ksMixCdf_mono : Monotone ksMixCdf := by
  intro p p' h
  obtain ⟨h1, h2⟩ := ksMixCdf_clamp p
  obtain ⟨h1', h2'⟩ := ksMixCdf_clamp p'
  have hm : max (1 / 8 : ℝ) (min p (1 / 4)) ≤ max (1 / 8) (min p' (1 / 4)) :=
    max_le_max le_rfl (min_le_min h le_rfl)
  unfold ksMixCdf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hxy : 0 ≤ max (1 / 8 : ℝ) (min p (1 / 4)) + max (1 / 8 : ℝ) (min p' (1 / 4)) -
      8 * max (1 / 8 : ℝ) (min p (1 / 4)) * max (1 / 8 : ℝ) (min p' (1 / 4)) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ max (1 / 8 : ℝ) (min p (1 / 4)) by linarith)
      (show 0 ≤ 2 - 8 * max (1 / 8 : ℝ) (min p' (1 / 4)) by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) hxy]

theorem ksMixCdf_of_le {p : ℝ} (h : p ≤ 1 / 8) : ksMixCdf p = 0 := by
  unfold ksMixCdf
  rw [max_eq_left ((min_le_left _ _).trans h)]
  norm_num

theorem ksMixCdf_of_ge {p : ℝ} (h : 1 / 4 ≤ p) : ksMixCdf p = 1 := by
  unfold ksMixCdf
  rw [min_eq_right h, max_eq_right (by norm_num)]
  norm_num

theorem ksMixCdf_mid {p : ℝ} (h1 : 1 / 8 ≤ p) (h2 : p ≤ 1 / 4) :
    ksMixCdf p = (8 * p - 1) / (16 * p ^ 2) := by
  unfold ksMixCdf
  rw [min_eq_left h2, max_eq_right h1]

/-- `F` as a Stieltjes function. -/
noncomputable def ksMixF : StieltjesFunction ℝ :=
  ⟨ksMixCdf, ksMixCdf_mono, fun _ => ksMixCdf_cont.continuousWithinAt⟩

theorem ksMixF_bot : Tendsto ksMixF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (1 / 8 : ℝ)] with p hp
  exact (ksMixCdf_of_le hp).symm

theorem ksMixF_top : Tendsto ksMixF atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / 4 : ℝ)] with p hp
  exact (ksMixCdf_of_ge hp).symm

/-- The mixed strategy: the price distribution with cdf `F`. -/
noncomputable def ksMixMeasure : Measure ℝ := ksMixF.measure

theorem ksMix_prob : IsProbabilityMeasure ksMixMeasure :=
  ksMixF.isProbabilityMeasure ksMixF_bot ksMixF_top

theorem ksMix_Ioi (p : ℝ) : ksMixMeasure.real (Set.Ioi p) = 1 - ksMixCdf p := by
  have hle : ksMixCdf p ≤ 1 :=
    (ksMixCdf_mono (le_max_left p (1 / 4))).trans (ksMixCdf_of_ge (le_max_right _ _)).le
  have e : ksMixMeasure (Set.Ioi p) = ENNReal.ofReal (1 - ksMixCdf p) :=
    ksMixF.measure_Ioi ksMixF_top p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith)]

theorem ksMix_single_null (p : ℝ) : ksMixMeasure {p} = 0 := by
  have hl : Function.leftLim ksMixF p = ksMixF p :=
    leftLim_eq_of_tendsto ((ksMixCdf_cont.tendsto p).mono_left nhdsWithin_le_nhds)
  change ksMixF.measure {p} = 0
  rw [ksMixF.measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

theorem ksMix_Iio (p : ℝ) : ksMixMeasure.real (Set.Iio p) = ksMixCdf p := by
  have := ksMix_prob
  have hs := ks_real_sum ksMixMeasure p
  rw [ksMix_Ioi, measureReal_def, ksMix_single_null, ENNReal.toReal_zero] at hs
  linarith

theorem ksMix_pay (p : ℝ) : ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p =
    p * ((1 - ksMixCdf p) * min (1 / 2) (capDemandEx p) +
      ksMixCdf p * min (1 / 2) (max (capDemandEx p - 1 / 2) 0)) := by
  unfold ksPay ksExpSales
  rw [ksMix_Ioi, ksMix_Iio, measureReal_def, ksMix_single_null, ENNReal.toReal_zero]
  ring

theorem ksMix_pay_mid {p : ℝ} (h1 : 1 / 8 ≤ p) (h2 : p ≤ 1 / 4) :
    ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p = 1 / 16 := by
  rw [ksMix_pay, ksMixCdf_mid h1 h2, ce_D_of_le (by linarith), min_eq_left (by linarith),
    max_eq_left (by linarith), min_eq_right (by linarith)]
  have hp : p ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem ksMix_pay_le (p : ℝ) : ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p ≤ 1 / 16 := by
  rcases le_total p (1 / 8) with h | h
  · rw [ksMix_pay, ksMixCdf_of_le h, ce_D_of_le (by linarith), min_eq_left (by linarith)]
    nlinarith
  · rcases le_total p (1 / 4) with h' | h'
    · exact (ksMix_pay_mid h h').le
    · rw [ksMix_pay, ksMixCdf_of_ge h']
      rcases le_or_gt (capDemandEx p - 1 / 2) 0 with hD | hD
      · rw [max_eq_right hD, min_eq_right (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
        nlinarith
      · have hDp : capDemandEx p = 1 - p := by
          unfold capDemandEx at hD ⊢
          rcases le_total 0 (1 - p) with h0 | h0
          · rw [max_eq_right h0]
          · rw [max_eq_left h0] at hD
            linarith
        rw [max_eq_left hD.le, hDp, min_eq_right (show 1 - p - 1 / 2 ≤ (1 : ℝ) / 2 by linarith)]
        nlinarith [sq_nonneg (p - 1 / 4)]

/-- **Lemma 3 is not vacuous** (Tirole, p. 230): a genuinely mixed equilibrium in the
mixed-strategy region. With `D(p) = max{0, 1 − p}` and `q̄₁ = q̄₂ = 1/2 > R(1/2) = 1/4`, both
firms drawing their prices from `F(p) = (8p − 1)/(16p²)` on `[1/8, 1/4]` (no atoms) is an
equilibrium of the price game; each earns `1/16 = Π^F(1/2) = R(1/2)P(1/2 + R(1/2))`, as
Lemma 3 (`claim_5_7_z`) requires. -/
theorem claim_5_7_z_instance :
    IsKSMixedEqm capDemandEx (1 / 2) (1 / 2) ksMixMeasure ksMixMeasure (1 / 16) (1 / 16) ∧
      IsCournotBRc (fun Q => 1 - Q) 0 (1 / 2) (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (1 / 4 : ℝ) * (1 - (1 / 2 + 1 / 4)) = 1 / 16 ∧ ∀ p, ksMixMeasure {p} = 0 := by
  have hP := ksMix_prob
  have hnull : ksMixMeasure (Set.Iio (1 / 8) ∪ Set.Ioi (1 / 4)) = 0 := by
    refine measure_union_null ((measureReal_eq_zero_iff).1 ?_) ((measureReal_eq_zero_iff).1 ?_)
    · rw [ksMix_Iio, ksMixCdf_of_le le_rfl]
    · rw [ksMix_Ioi, ksMixCdf_of_ge le_rfl, sub_self]
  have hae : ∀ᵐ p ∂ksMixMeasure, ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p = 1 / 16 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hnull
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hc
    exact hp (ksMix_pay_mid hc.1 hc.2)
  refine ⟨⟨hP, hP, ksMix_pay_le, hae, ksMix_pay_le, hae⟩, ⟨by norm_num, fun y _ => ?_⟩,
    by norm_num, by norm_num, ksMix_single_null⟩
  change (1 - (y + 1 / 2) - 0) * y ≤ (1 - (1 / 4 + 1 / 2) - 0) * (1 / 4)
  nlinarith [sq_nonneg (y - 1 / 4)]

end TIO.ShortRunPriceCompetition
