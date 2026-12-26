/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.TwoBidderSecondPrice

/-!
# Example 8.4: discontinuous and inefficient equilibria

Krishna, *Auction Theory*, pp. 119-120. Two symmetric bidders with signals in `[0, 1]` have the
values `v₁(x, y) = v(x, y)` and `v₂(x, y) = v(y, x)`. For `0 < z' < z'' < 1` the strategies
`gapBids v z' z''` differ from `β^II(x) = v(x, x)` on `[z', z'']`, where bidder 1 bids
`v₂(x, z'')` and bidder 2 bids `v₁(z', y)`.

* `SymmetricValues`: the assumptions on `v`, among them single crossing: the bidder with the higher
  signal has the higher value.
* `example_8_4`: the strategies are an ex post equilibrium, at all pairs of signals.
* `example_8_4_discontinuous`, `example_8_4_inefficient`.
* `example_8_4_undominated`: they are undominated if `z''` is close enough to `z'`; for the values
  in Figure 8.2 this is not true for all `z' < z''` (`example_8_4_dominated`).
* `example_8_4_continuum`: a continuum of undominated ex post equilibria.
* `example_8_4_bounds_printed_false`: the strict bounds on p. 120 fail at the signals `0` and `1`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- Symmetric values `v₁(x, y) = v(x, y)`, `v₂(x, y) = v(y, x)`: continuous, nonnegative, strictly
increasing in both signals, and the bidder with the higher signal has the higher value. -/
structure SymmetricValues (v : Sig 1 → Sig 1 → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ v x y
  own : ∀ y, StrictMono fun x => v x y
  other : ∀ x, StrictMono (v x)
  cont : Continuous fun p : Sig 1 × Sig 1 => v p.1 p.2
  crossing : ∀ x y, y < x → v y x < v x y

/-- The values of Figure 8.2 (Krishna, p. 119): `v₁(x, y) = 2x/3 + y/3`. -/
noncomputable def figureValue (x y : Sig 1) : ℝ := 2 / 3 * (x : ℝ) + 1 / 3 * (y : ℝ)

theorem figureValue_symmetricValues : SymmetricValues figureValue where
  nonneg x y := by unfold figureValue; linarith [x.2.1, y.2.1]
  own y x x' h := by have : (x : ℝ) < x' := h; simp only [figureValue]; linarith
  other x y y' h := by have : (y : ℝ) < y' := h; simp only [figureValue]; linarith
  cont := by unfold figureValue; fun_prop
  crossing x y h := by have : (y : ℝ) < x := h; simp only [figureValue]; linarith

open Classical in
/-- The strategies of Example 8.4 (Krishna, p. 119). -/
noncomputable def gapBids (v : Sig 1 → Sig 1 → ℝ) (z' z'' : Sig 1) : Fin 2 → Sig 1 → ℝ :=
  ![fun x => if x ∈ Set.Icc z' z'' then v z'' x else v x x,
    fun y => if y ∈ Set.Icc z' z'' then v z' y else v y y]

variable {v : Sig 1 → Sig 1 → ℝ} {z' z'' : Sig 1}

theorem gapBids_one_in {x : Sig 1} (h : x ∈ Set.Icc z' z'') : gapBids v z' z'' 0 x = v z'' x := by
  change (if x ∈ Set.Icc z' z'' then v z'' x else v x x) = _
  simp only [h, ↓reduceIte]

theorem gapBids_one_out {x : Sig 1} (h : x ∉ Set.Icc z' z'') : gapBids v z' z'' 0 x = v x x := by
  change (if x ∈ Set.Icc z' z'' then v z'' x else v x x) = _
  simp only [h, ↓reduceIte]

theorem gapBids_two_in {y : Sig 1} (h : y ∈ Set.Icc z' z'') : gapBids v z' z'' 1 y = v z' y := by
  change (if y ∈ Set.Icc z' z'' then v z' y else v y y) = _
  simp only [h, ↓reduceIte]

theorem gapBids_two_out {y : Sig 1} (h : y ∉ Set.Icc z' z'') : gapBids v z' z'' 1 y = v y y := by
  change (if y ∈ Set.Icc z' z'' then v z' y else v y y) = _
  simp only [h, ↓reduceIte]

theorem SymmetricValues.mono (h : SymmetricValues v) {x x' y y' : Sig 1} (hx : x ≤ x')
    (hy : y ≤ y') : v x y ≤ v x' y' := ((h.own y).monotone hx).trans ((h.other x').monotone hy)

theorem not_mem_gap {x : Sig 1} (h : x ∉ Set.Icc z' z'') : x < z' ∨ z'' < x := by
  by_contra hc
  push Not at hc
  exact h ⟨hc.1, hc.2⟩

/-- **Inside the interval bidder 1 always wins** (Krishna, p. 119): `β₂(y) ≤ v₁(z', z'') <
v₂(z', z'') ≤ β₁(x)` for `x` and `y` in `[z', z'']`. -/
theorem gapBids_inside (h : SymmetricValues v) (hz : z' < z'') {x y : Sig 1}
    (hx : x ∈ Set.Icc z' z'') (hy : y ∈ Set.Icc z' z'') :
    gapBids v z' z'' 1 y < gapBids v z' z'' 0 x := by
  rw [gapBids_one_in hx, gapBids_two_in hy]
  calc v z' y ≤ v z' z'' := h.mono le_rfl hy.2
    _ < v z'' z' := h.crossing _ _ hz
    _ ≤ v z'' x := h.mono le_rfl hx.1

/-- The higher bidder does not regret winning and the lower one does not regret losing, at every
pair of signals. -/
theorem gapBids_test (h : SymmetricValues v) (hz : z' < z'') (x y : Sig 1) :
    (gapBids v z' z'' 1 y ≤ gapBids v z' z'' 0 x →
        gapBids v z' z'' 1 y ≤ v x y ∧ v y x ≤ gapBids v z' z'' 0 x) ∧
      (gapBids v z' z'' 0 x ≤ gapBids v z' z'' 1 y →
        gapBids v z' z'' 0 x ≤ v y x ∧ v x y ≤ gapBids v z' z'' 1 y) := by
  have hd : ∀ {a b : Sig 1}, a < b → v a a < v b b := fun hab =>
    (h.own _ hab).trans (h.other _ hab)
  by_cases hx : x ∈ Set.Icc z' z'' <;> by_cases hy : y ∈ Set.Icc z' z''
  · have h1 := gapBids_inside h hz hx hy
    refine ⟨fun _ => ?_, fun hc => absurd hc (not_le.2 h1)⟩
    rw [gapBids_one_in hx, gapBids_two_in hy]
    exact ⟨h.mono hx.1 le_rfl, h.mono hy.2 le_rfl⟩
  · rw [gapBids_one_in hx, gapBids_two_out hy]
    rcases not_mem_gap hy with h1 | h1
    · have hyx := h1.trans_le hx.1
      refine ⟨fun _ => ⟨h.mono hyx.le le_rfl, h.mono (h1.trans hz).le le_rfl⟩, fun hc => ?_⟩
      exact absurd hc (not_le.2 ((h.own _ (h1.trans hz)).trans (h.other _ hyx)))
    · have hxy := hx.2.trans_lt h1
      refine ⟨fun hc => ?_, fun _ => ⟨h.mono h1.le le_rfl, h.mono hxy.le le_rfl⟩⟩
      exact absurd hc (not_le.2 ((h.other _ hxy).trans (h.own _ h1)))
  · rw [gapBids_one_out hx, gapBids_two_in hy]
    rcases not_mem_gap hx with h1 | h1
    · have hxy := h1.trans_le hy.1
      refine ⟨fun hc => ?_, fun _ => ⟨h.mono hxy.le le_rfl, h.mono h1.le le_rfl⟩⟩
      exact absurd hc (not_le.2 ((h.own _ h1).trans (h.other _ hxy)))
    · have hyx := hy.2.trans_lt h1
      refine ⟨fun _ => ⟨h.mono (hz.trans h1).le le_rfl, h.mono hyx.le le_rfl⟩, fun hc => ?_⟩
      exact absurd hc (not_le.2 ((h.other _ hyx).trans (h.own _ (hz.trans h1))))
  · rw [gapBids_one_out hx, gapBids_two_out hy]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hyx : y ≤ x := not_lt.1 fun h1 => absurd hc (not_le.2 (hd h1))
      exact ⟨h.mono hyx le_rfl, h.mono hyx le_rfl⟩
    · have hxy : x ≤ y := not_lt.1 fun h1 => absurd hc (not_le.2 (hd h1))
      exact ⟨h.mono hxy le_rfl, h.mono hxy le_rfl⟩

theorem gapBids_nonneg (h : SymmetricValues v) (i : Fin 2) (x : Sig 1) :
    0 ≤ gapBids v z' z'' i x := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · by_cases hx : x ∈ Set.Icc z' z''
    · rw [gapBids_one_in hx]; exact h.nonneg _ _
    · rw [gapBids_one_out hx]; exact h.nonneg _ _
  · by_cases hx : x ∈ Set.Icc z' z''
    · rw [gapBids_two_in hx]; exact h.nonneg _ _
    · rw [gapBids_two_out hx]; exact h.nonneg _ _

/-- **Example 8.4: equilibrium** (Krishna, pp. 119-120). For all `z' < z''` the strategies form an
ex post equilibrium, for every distribution of the signals. Nobody has regrets at any pair of
signals, including the points `z'` and `z''` and ties. -/
theorem example_8_4 (h : SymmetricValues v) (hz : z' < z'')
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (duel S v fun x y => v y x).IsExPost (gapBids v z' z'') := by
  have hC : ∀ x y, |v x y| ≤ v (sigTop zero_le_one) (sigTop zero_le_one) := fun x y => by
    rw [abs_of_nonneg (h.nonneg x y)]; exact h.mono (le_sigTop _ x) (le_sigTop _ y)
  have hdiag : Measurable fun x : Sig 1 => v x x :=
    (h.cont.comp (continuous_id.prodMk continuous_id)).measurable
  have hr : ∀ a, Measurable (v a) := fun a =>
    (h.cont.comp (continuous_const.prodMk continuous_id)).measurable
  refine IncompleteGame.NoRegret.isExPost (duel_noRegret (fun x => gapBids_nonneg h 0 x)
    (fun y => gapBids_nonneg h 1 y) (fun x y => (gapBids_test h hz x y).1)
      fun x y => (gapBids_test h hz x y).2) ?_
  refine duel_interimIntegrable (B := v (sigTop zero_le_one) (sigTop zero_le_one)) h.cont.measurable
    (h.cont.comp continuous_swap).measurable hC (fun x y => hC y x)
    (Measurable.ite measurableSet_Icc (hr z'') hdiag)
    (Measurable.ite measurableSet_Icc (hr z') hdiag) (fun x => ?_) fun y => ?_
  · split_ifs <;> exact hC _ _
  · split_ifs <;> exact hC _ _

theorem sig_neBot_left {z : Sig 1} (h : sigLow zero_le_one < z) :
    (nhdsWithin z (Set.Iio z)).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨_, h⟩

theorem sig_neBot_right {z : Sig 1} (h : z < sigTop zero_le_one) :
    (nhdsWithin z (Set.Ioi z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, h⟩

/-- **Example 8.4: both strategies are discontinuous** (Krishna, p. 119): `β₁` jumps up at `z'` and
`β₂` at `z''`. -/
theorem example_8_4_discontinuous (h : SymmetricValues v) (h0 : sigLow zero_le_one < z')
    (hz : z' < z'') (h1 : z'' < sigTop zero_le_one) :
    ¬ ContinuousAt (gapBids v z' z'' 0) z' ∧ ¬ ContinuousAt (gapBids v z' z'' 1) z'' := by
  have hdiag : Continuous fun x : Sig 1 => v x x := h.cont.comp (continuous_id.prodMk continuous_id)
  constructor
  · intro hc
    have := sig_neBot_left h0
    have h2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio z')))
    have h3 : Tendsto (gapBids v z' z'' 0) (nhdsWithin z' (Set.Iio z')) (nhds (v z' z')) := by
      refine ((hdiag.tendsto z').mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (gapBids_one_out fun hc => absurd hc.1 (not_le.2 hx)).symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [gapBids_one_in ⟨le_rfl, hz.le⟩] at h4
    exact absurd h4 (h.own _ hz).ne'
  · intro hc
    have := sig_neBot_right h1
    have h2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi z'')))
    have h3 : Tendsto (gapBids v z' z'' 1) (nhdsWithin z'' (Set.Ioi z'')) (nhds (v z'' z'')) := by
      refine ((hdiag.tendsto z'').mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (gapBids_two_out fun hc => absurd hc.2 (not_le.2 hx)).symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [gapBids_two_in ⟨hz.le, le_rfl⟩] at h4
    exact absurd h4 (h.own _ hz).ne

/-- **Example 8.4: inefficiency** (Krishna, p. 120). If `z' ≤ x < y ≤ z''`, then bidder 1 wins for
sure although the object is worth more to bidder 2. This has positive probability if every
nonempty open set of signals has. -/
theorem example_8_4_inefficient (h : SymmetricValues v) (hz : z' < z'') :
    (∀ x : Fin 2 → Sig 1, z' ≤ x 0 → x 0 < x 1 → x 1 ≤ z'' →
        winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧ v (x 0) (x 1) < v (x 1) (x 0)) ∧
      ∀ S : SignalStructure fun _ : Fin 2 => Sig 1, S.prior.IsOpenPosMeasure →
        0 < S.prior {x | winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧
          v (x 0) (x 1) < v (x 1) (x 0)} := by
  have key : ∀ x : Fin 2 → Sig 1, z' ≤ x 0 → x 0 < x 1 → x 1 ≤ z'' →
      winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧ v (x 0) (x 1) < v (x 1) (x 0) :=
    fun x h1 h2 h3 => by
      refine ⟨winProb_of_forall_lt (gapBids_nonneg h 0 _) fun j hj => ?_, h.crossing _ _ h2⟩
      have hj' : j = 1 := by omega
      subst hj'
      exact gapBids_inside h hz ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩
  refine ⟨key, fun S hS => ?_⟩
  set U : Set (Fin 2 → Sig 1) := {x | z' < x 0 ∧ x 0 < x 1 ∧ x 1 < z''}
  have c0 : ∀ i, Continuous fun x : Fin 2 → Sig 1 => x i := fun i => continuous_apply i
  have o1 : IsOpen {x : Fin 2 → Sig 1 | z' < x 0} := isOpen_lt continuous_const (c0 0)
  have o2 : IsOpen {x : Fin 2 → Sig 1 | x 0 < x 1} := isOpen_lt (c0 0) (c0 1)
  have o3 : IsOpen {x : Fin 2 → Sig 1 | x 1 < z''} := isOpen_lt (c0 1) continuous_const
  have hU : IsOpen U := o1.inter (o2.inter o3)
  have hne : U.Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := exists_between hz
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    exact ⟨![a, b], ha1, hb1, hb2⟩
  exact (hU.measure_pos S.prior hne).trans_le
    (measure_mono fun x hx => key x hx.1.le hx.2.1 hx.2.2.le)

/-- The strategies are undominated if `v₁(z'', x) ≤ v₁(x, 1)` and `v₁(y, 0) ≤ v₁(z', y)` for
signals in the interval; elsewhere they always are within the bounds. -/
theorem gapBids_undominated_iff (h : SymmetricValues v)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z' z'' i)) ↔
      ∀ x ∈ Set.Icc z' z'', v z'' x ≤ v x (sigTop zero_le_one) ∧
        v x (sigLow zero_le_one) ≤ v z' x := by
  have e1 := duel_undominated_iff (S := S) (v₁ := v) (v₂ := fun x y => v y x) (ω := 1) zero_le_one
    h.nonneg (fun x => (h.other x).monotone) (gapBids_nonneg (z' := z') (z'' := z'') h 0)
  have e2 := duel_undominated_iff_two (S := S) (v₁ := v) (v₂ := fun x y => v y x) (ω := 1)
    zero_le_one (fun x y => h.nonneg y x) (fun x => (h.other x).monotone)
    (gapBids_nonneg (z' := z') (z'' := z'') h 1)
  constructor
  · intro hu x hx
    have h1 := (e1.1 (hu 0) x).2
    have h2 := (e2.1 (hu 1) x).1
    rw [gapBids_one_in hx] at h1
    rw [gapBids_two_in hx] at h2
    exact ⟨h1, h2⟩
  · intro hb i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · refine e1.2 fun x => ?_
      by_cases hx : x ∈ Set.Icc z' z''
      · rw [gapBids_one_in hx]; exact ⟨h.mono hx.2 (sigLow_le _ _), (hb x hx).1⟩
      · rw [gapBids_one_out hx]
        exact ⟨h.mono le_rfl (sigLow_le _ _), h.mono le_rfl (le_sigTop _ _)⟩
    · refine e2.2 fun x => ?_
      by_cases hx : x ∈ Set.Icc z' z''
      · rw [gapBids_two_in hx]; exact ⟨(hb x hx).2, h.mono hx.1 (le_sigTop _ _)⟩
      · rw [gapBids_two_out hx]
        exact ⟨h.mono le_rfl (sigLow_le _ _), h.mono le_rfl (le_sigTop _ _)⟩

/-- **Example 8.4: undominated if `z'` and `z''` are close** (Krishna, p. 120). For every `z'` in
`(0, 1)` there is a point `c > z'` such that for all `z''` between `z'` and `c` neither strategy is
dominated. -/
theorem example_8_4_undominated (h : SymmetricValues v) (h0 : sigLow zero_le_one < z')
    (h1 : z' < sigTop zero_le_one) :
    ∃ c, z' < c ∧ ∀ z'', z' < z'' → z'' < c → ∀ S : SignalStructure fun _ : Fin 2 => Sig 1,
      ∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z' z'' i) := by
  have c1 : Continuous fun x : Sig 1 => v x x := h.cont.comp (continuous_id.prodMk continuous_id)
  have c2 : Continuous fun x : Sig 1 => v x (sigLow zero_le_one) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  have e1 : ∀ᶠ x in nhds z', v x x < v z' (sigTop zero_le_one) :=
    c1.continuousAt.eventually_lt continuousAt_const (h.other _ h1)
  have e2 : ∀ᶠ x in nhds z', v x (sigLow zero_le_one) < v z' z' :=
    c2.continuousAt.eventually_lt continuousAt_const (h.other _ h0)
  obtain ⟨c, hc, hc'⟩ := exists_Ico_subset_of_mem_nhds (e1.and e2) ⟨_, h1⟩
  refine ⟨c, hc, fun z'' hz hzc S => (gapBids_undominated_iff h S).2 fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hc' ⟨hz.le, hzc⟩
  refine ⟨(h.mono le_rfl hx.2).trans (h2.le.trans (h.mono hx.1 le_rfl)), ?_⟩
  exact (h.mono hx.2 le_rfl).trans (h3.le.trans (h.mono le_rfl hx.1))

/-- The signal `1/4`. -/
noncomputable def sigQuarter : Sig 1 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The signal `3/4`. -/
noncomputable def sigThreeQuarters : Sig 1 := ⟨3 / 4, by norm_num, by norm_num⟩

/-- **Closeness is needed**: for the values of Figure 8.2 and `z' = 1/4`, `z'' = 3/4`, the strategy
of bidder 1 is dominated, since `β₁(1/4) = 7/12` exceeds the highest possible value `v₁(1/4, 1) =
1/2`. -/
theorem example_8_4_dominated (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    ∃ α, (duel S figureValue fun x y => figureValue y x).Dominates 0 α
      (gapBids figureValue sigQuarter sigThreeQuarters 0) := by
  refine claim_8_2_dominated zero_le_one figureValue_symmetricValues.nonneg
    (fun x => (figureValue_symmetricValues.other x).monotone)
    (gapBids_nonneg figureValue_symmetricValues 0) (x := sigQuarter) ?_
  have hle : sigQuarter ≤ sigThreeQuarters := by
    change (1 / 4 : ℝ) ≤ 3 / 4
    norm_num
  rw [gapBids_one_in ⟨le_rfl, hle⟩]
  simp only [figureValue, sigTop, sigQuarter, sigThreeQuarters]
  norm_num

/-- **The strict bounds on p. 120 fail at the ends**: the text states `v₁(x, 0) < β₁(x) < v₁(x, 1)`
for `z'` and `z''` close enough; but `β₁(0) = v₁(0, 0)` and `β₁(1) = v₁(1, 1)` for all `z'` and
`z''` in `(0, 1)`. The weak inequalities are what is needed. -/
theorem example_8_4_bounds_printed_false (h0 : sigLow zero_le_one < z')
    (h1 : z'' < sigTop zero_le_one) :
    gapBids v z' z'' 0 (sigLow zero_le_one) = v (sigLow zero_le_one) (sigLow zero_le_one) ∧
      gapBids v z' z'' 0 (sigTop zero_le_one) = v (sigTop zero_le_one) (sigTop zero_le_one) :=
  ⟨gapBids_one_out fun hc => absurd hc.1 (not_le.2 h0),
    gapBids_one_out fun hc => absurd hc.2 (not_le.2 h1)⟩

/-- **Example 8.4: a continuum of undominated ex post equilibria** (Krishna, p. 120), all of them
discontinuous: one for each `z'` in `(0, 1)`. -/
theorem example_8_4_continuum (h : SymmetricValues v)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    ∃ B : Set.Ioo (sigLow zero_le_one) (sigTop zero_le_one) → Fin 2 → Sig 1 → ℝ,
      Function.Injective B ∧ ∀ z, (duel S v fun x y => v y x).IsExPost (B z) ∧
        (∀ i, (duel S v fun x y => v y x).IsUndominated i (B z i)) ∧
        ∀ i, ¬ Continuous (B z i) := by
  have key : ∀ z : Set.Ioo (sigLow (zero_le_one (α := ℝ))) (sigTop zero_le_one),
      ∃ z'' : Sig 1, (z : Sig 1) < z'' ∧ z'' < sigTop zero_le_one ∧
        ∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z z'' i) := fun z => by
    obtain ⟨c, hc, hu⟩ := example_8_4_undominated h z.2.1 z.2.2
    obtain ⟨z'', h1, h2⟩ := exists_between (lt_min hc z.2.2)
    exact ⟨z'', h1, h2.trans_le (min_le_right _ _), hu z'' h1 (h2.trans_le (min_le_left _ _)) S⟩
  choose top h1 h2 h3 using key
  have hne : ∀ z w : Set.Ioo (sigLow (zero_le_one (α := ℝ))) (sigTop zero_le_one),
      (z : Sig 1) < w → gapBids v z (top z) ≠ gapBids v w (top w) := fun z w hzw he => by
    have h4 := congrFun (congrFun he 0) z
    rw [gapBids_one_in ⟨le_rfl, (h1 z).le⟩, gapBids_one_out fun hc => absurd hc.1 (not_le.2 hzw)]
      at h4
    exact absurd h4 (h.own _ (h1 z)).ne'
  refine ⟨fun z => gapBids v z (top z), fun z w he => ?_, fun z =>
    ⟨example_8_4 h (h1 z) S, h3 z, fun i => ?_⟩⟩
  · rcases lt_trichotomy (z : Sig 1) w with hzw | hzw | hzw
    · exact absurd he (hne z w hzw)
    · exact Subtype.ext hzw
    · exact absurd he.symm (hne w z hzw)
  · obtain ⟨d1, d2⟩ := example_8_4_discontinuous h z.2.1 (h1 z) (h2 z)
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact fun hc => d1 hc.continuousAt
    · exact fun hc => d2 hc.continuousAt

end Krishna.Asymmetries
