/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.IndependentSignals
import KrishnaInterdependentValues.EnglishEquilibrium

/-!
# Regret, and the uniqueness of the solution of (6.6)

Krishna, *Auction Theory*, pp. 87-94.

* `firstPrice_regret`: the symmetric equilibrium of the first-price auction is never an ex post
  equilibrium.
* `equation_6_6_unique`: `β^I` is the only solution of the differential equation (6.6) that is
  bounded near `0`, so in particular the only one with the boundary condition `β(0) = 0`.
* `averageModel`: three bidders whose signals are independent and uniform on `[0, 1]`, with the
  common value `(x₁ + x₂ + x₃) / 3`. Here `v(x, y) = (2 x + 3 y) / 6`.
* `uniformAverage_regret`: in this example the equilibrium of the second-price auction is not an ex
  post equilibrium, and its strategies are not dominant.
* `claim_6_nonequivalence`: in the same example the winner pays a different price in the English
  auction, so the two auctions are not equivalent with three bidders.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- **Regret in the first-price auction** (Krishna, p. 93). Let `β ≥ 0` be a strictly increasing
strategy, such as the equilibrium `β^I`. Whenever a bidder has the highest signal, he would have
preferred a lower bid after the fact. So `β` is not an ex post equilibrium, for any number of
bidders and any values. -/
theorem firstPrice_regret {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω))
    (h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) :
    (∀ x ∈ cube (k + 2) M.ω, ∀ i, highestRival x i < x i → ∃ b,
      (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x <
        (M.auction (firstPrice _ 0)).payoff i (Function.update (playAt (fun _ => β) x) i b) x) ∧
      ¬ (M.auction (firstPrice _ 0)).NoRegret (fun _ => β) ∧
      ¬ (M.auction (firstPrice _ 0)).IsExPost fun _ => β := by
  have key : ∀ x ∈ cube (k + 2) M.ω, ∀ i, highestRival x i < x i → ∃ b,
      (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x <
        (M.auction (firstPrice _ 0)).payoff i
          (Function.update (playAt (fun _ => β) x) i b) x := by
    intro x hx i h1
    have hy := highestRival_mem hx i
    have hlt := hβ hy (mem_cube.1 hx i) h1
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    refine ⟨b, ?_⟩
    have e1 : (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x =
        M.val i x - β (x i) :=
      payoff_equilibrium (firstPrice_paysByHighest 0) hβ h0 hx i h1 _
    have hw : winProb 0 (Function.update (playAt (fun _ => β) x) i b) i = 1 := by
      refine winProb_of_forall_lt ?_ fun j hj => ?_
      · rw [Function.update_self]; exact (h0 _ hy).trans hb1.le
      · rw [Function.update_self, Function.update_of_ne hj]
        exact (hβ.monotoneOn (mem_cube.1 hx j) hy (le_highestRival x hj)).trans_lt hb1
    have e2 : (M.auction (firstPrice _ 0)).payoff i
        (Function.update (playAt (fun _ => β) x) i b) x = M.val i x - b := by
      change winProb 0 _ i * (M.val i x - Function.update (playAt (fun _ => β) x) i b i) +
        (1 - winProb 0 _ i) * (0 - 0) = _
      rw [hw, Function.update_self]; ring
    rw [e1, e2]
    linarith
  obtain ⟨t, ht⟩ := openSupport_nonempty M.ω_pos
  have htc := openSupport_subset_closedSupport _ ht
  have h1 : ¬ (M.auction (firstPrice _ 0)).NoRegret fun _ => β := fun hn => by
    set x : Fin (k + 2) → ℝ := Fin.cons t fun _ => 0
    have hx : x ∈ cube (k + 2) M.ω :=
      cons_mem_cube.2 ⟨htc, mem_cube.2 fun _ => ⟨le_rfl, by simpa using M.ω_pos.le⟩⟩
    obtain ⟨b, hb⟩ := key x hx 0 ((highestRival_lt_iff _ _ _).2 fun j hj => by
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
      simpa [x] using ht.1)
    exact absurd (hn 0 x b) (not_le.2 hb)
  exact ⟨key, h1, fun h => h1 h.2⟩

/-- The uniqueness argument for a single signal `x`: a solution of (6.6) on `(0, x]` that is bounded
near `0` has the value `β^I(x)` at `x`. -/
theorem firstPriceBid_eq_of_ode (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {β : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ M.bidDomain) (hx0 : 0 < x)
    (hβ : ∀ a, 0 < a → a < x → AbsolutelyContinuousOnInterval β a x ∧
      ∀ᵐ t, t ∈ Set.uIcc a x → HasDerivAt β
        ((v t t - β t) * (M.highestDensity t t / M.highestCdf t t)) t)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    β x = M.firstPriceBid v x := by
  have key : ∀ y, 0 < y → y < x → (β x - M.firstPriceBid v x) =
      (β y - M.firstPriceBid v y) * M.lossCdf y x := by
    intro y hy hyx
    obtain ⟨a1, d1⟩ := hβ y hy hyx
    obtain ⟨a2, d2⟩ := (equation_6_6 hv hR).1 y x hy hyx hx
    have hrI := hR.isRate.int y x hy hyx.le hx
    have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := x) Set.right_mem_uIcc
    set F : ℝ → ℝ := fun z => (β z - M.firstPriceBid v z) * Real.exp (∫ t in x..z, M.hazard t)
    have hF := (a1.sub a2).mul (ac_exp aP)
    have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F 0 z := by
      filter_upwards [d1, d2, hrI.ae_hasDerivAt_integral] with z h1 h2 h3 hz
      refine (((h1 hz).sub (h2 hz)).mul (h3 hz x Set.right_mem_uIcc).exp).congr_deriv ?_
      simp only [Pi.sub_apply, hazard]
      ring
    have h2 := (ac_integral_eq_sub (F := F) hF hd).2
    rw [intervalIntegral.integral_zero] at h2
    have e1 : F x = β x - M.firstPriceBid v x := by simp [F]
    have e2 : F y = (β y - M.firstPriceBid v y) * M.lossCdf y x := by
      simp only [F]
      rw [equation_6_7 hy hyx.le, intervalIntegral.integral_symm y x]
      rfl
    rw [← e1, ← e2]
    linarith
  have hlim := (lossCdf_isDistribution hR hx0 hx).2.2.2.1
  have hb : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |β x - M.firstPriceBid v x| ≤ (C + v x x) * M.lossCdf y x := by
    have h1 : Set.Ioo 0 (min δ x) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hδ hx0)
    filter_upwards [h1] with y hy
    have hyx := hy.2.trans_le (min_le_right _ _)
    have hyc := mem_bidDomain_of_le hR hy.1.le hyx.le hx
    obtain ⟨-, p2, -⟩ := firstPriceBid_properties hv hR
    have hL : 0 ≤ M.lossCdf y x := by
      rw [equation_6_7 hy.1 hyx.le]; exact (Real.exp_pos _).le
    rw [key y hy.1 hyx, abs_mul, abs_of_nonneg hL]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (hC y hy.1 (hy.2.trans_le (min_le_left _ _))) ?_)) hL
    rw [abs_of_nonneg (p2 y hyc.1).1]
    exact (p2 y hyc.1).2.trans (hv.monotoneOn_diag hyc.1 hx.1 hyx.le)
  have h3 := ge_of_tendsto (hlim.const_mul (C + v x x)) hb
  rw [mul_zero] at h3
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

/-- The same for a function that is continuous on `(0, x]` and differentiable on `(0, x)`. -/
theorem firstPriceBid_eq_of_hasDerivAt (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    {β β' : ℝ → ℝ} {x : ℝ} (hx : x ∈ M.bidDomain) (hx0 : 0 < x) (hc : ContinuousOn β (Set.Ioc 0 x))
    (hd : ∀ t ∈ Set.Ioo 0 x, HasDerivAt β (β' t) t ∧ β' t = (v t t - β t) * M.hazard t)
    (hi : ∀ a ∈ Set.Ioo 0 x, IntervalIntegrable β' volume a x)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    β x = M.firstPriceBid v x := by
  refine firstPriceBid_eq_of_ode hv hR hx hx0 (fun a ha hax => ⟨?_, ?_⟩) hδ hC
  · have h1 := (hi a ⟨ha, hax⟩).absolutelyContinuousOnInterval_intervalIntegral (c := a)
      Set.left_mem_uIcc
    have h2 : LipschitzOnWith 1 (fun y => β a + y) (Set.univ : Set ℝ) :=
      (LipschitzWith.of_dist_le_mul fun y z => by simp).lipschitzOnWith
    refine (h2.comp_absolutelyContinuousOnInterval (fun _ _ => trivial) h1).congr fun z hz => ?_
    rw [Set.uIcc_of_le hax.le] at hz
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      (hc.mono fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hz.2⟩)
      (fun t ht => (hd t ⟨ha.trans ht.1, ht.2.trans_le hz.2⟩).1)
      ((hi a ⟨ha, hax⟩).mono_set (by
        rw [Set.uIcc_of_le hz.1, Set.uIcc_of_le hax.le]; exact Set.Icc_subset_Icc_right hz.2))
    simp only [Function.comp_apply, h3]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) x)] with t ht
      htI
    rw [Set.uIcc_of_le hax.le] at htI
    obtain ⟨h1, h2⟩ := hd t ⟨ha.trans_le htI.1, lt_of_le_of_ne htI.2 ht⟩
    exact h1.congr_deriv h2

/-- **`β^I` is the solution of (6.6) with the boundary condition `β(0) = 0`** (Krishna, p. 94). If
`β` is absolutely continuous on compact subintervals of `(0, ω]`, satisfies the differential
equation (6.6) almost everywhere, and is bounded near `0`, then `β(x) = β^I(x)` for all `0 < x ≤
ω`. The boundary condition is used only through the boundedness. -/
theorem equation_6_6_unique (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {β : ℝ → ℝ}
    (hβ : ∀ a b, 0 < a → a < b → b ∈ M.bidDomain → AbsolutelyContinuousOnInterval β a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt β
        ((v x x - β x) * (M.highestDensity x x / M.highestCdf x x)) x)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    ∀ x ∈ M.bidDomain, 0 < x → β x = M.firstPriceBid v x :=
  fun _ hx hx0 => firstPriceBid_eq_of_ode hv hR hx hx0 (fun a ha hax => hβ a _ ha hax hx) hδ hC

end SymmetricModel

/-! ### Three bidders with the average signal as common value -/

/-- The average of three signals. -/
noncomputable def averageOfThree (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

theorem averageOfThree_cons (t s : ℝ) (z : Fin 1 → ℝ) :
    averageOfThree (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) = (t + s + z 0) / 3 := rfl

theorem indepValues_average :
    IndepValues (ValueDist.uniformDist 1 one_pos) 1 averageOfThree := by
  refine indepValues_bounded _ (EReal.coe_lt_top 1) (by unfold averageOfThree; fun_prop)
    (fun σ x y => ?_) (fun x _ y _ hxy => ?_) (by simp [averageOfThree])
  · have h0 : ∀ (τ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), y (τ 0) + y (τ 1) = y 0 + y 1 :=
      fun τ y => by simpa only [Fin.sum_univ_two] using Equiv.sum_comp τ y
    have h1 := h0 σ y
    change (x + y (σ 0) + y (σ 1)) / 3 = (x + y 0 + y 1) / 3
    rw [add_assoc, h1, add_assoc]
  · have h0 := hxy 0
    have h1 := hxy 1
    have h2 := hxy 2
    unfold averageOfThree
    linarith

/-- **Three bidders, uniform independent signals, and the average signal as common value.** -/
noncomputable def averageModel : SymmetricModel 1 := indepModel indepValues_average

theorem averageModel_strictOwn : averageModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0 + w 1) / 3 < (t' + w 0 + w 1) / 3
  linarith

/-- In this example `v(x, y) = (2 x + 3 y) / 6` for signals in `(0, 1)`. -/
theorem averageModel_value {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : v x y = (2 * x + 3 * y) / 6 := by
  set D := ValueDist.uniformDist 1 one_pos
  have hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D.f t = 1 := fun t ht => by
    rw [ValueDist.uniformDist_f one_pos ht]; norm_num
  have hF : D.F y = y := by
    rw [ValueDist.uniformDist_F one_pos (Set.Ioo_subset_Icc_self hy), div_one]
  have hpm : averageModel.pairMass x y = y := by
    refine (indepModel_pairMass indepValues_average x y).trans ?_
    rw [hf x hx, hf y hy, hF]; ring
  have hp : (x, y) ∈ averageModel.pairs := by
    change 0 < averageModel.pairMass x y
    rw [hpm]; exact hy.1
  rw [hv.eq_condVal _ _ hp, SymmetricModel.condVal, hpm]
  have e1 : ∀ z : Fin 1 → ℝ, averageModel.u (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) *
      averageModel.f (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) =
        (x + y + z 0) / 3 * D.f (z 0) := fun z => by
    have : averageModel.f (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) = D.f x * (D.f y * D.f (z 0)) :=
        by
      change ∏ i, D.f ((Fin.cons x (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) i) = _
      simp [Fin.prod_univ_succ]
    rw [this, hf x hx, hf y hy, one_mul, one_mul]; rfl
  simp only [e1]
  have e2 : ∫ z in Set.Iic (fun _ : Fin 1 => y), (x + y + z 0) / 3 * D.f (z 0) =
      ∫ s in Set.Iic y, (x + y + s) / 3 * D.f s := by
    have := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun s => (x + y + s) / 3 * D.f s) (Set.Iic y)
    rw [← this]
    refine setIntegral_congr_set (Filter.EventuallyEq.of_eq ?_)
    ext z
    simp only [Set.mem_Iic, Set.mem_preimage]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  have e3 : ∫ s in Set.Iic y, (x + y + s) / 3 * D.f s = ∫ s in (0 : ℝ)..y, (x + y + s) / 3 := by
    rw [intervalIntegral.integral_of_le hy.1.le, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Iic (Set.Ioc_subset_Iic_self : Set.Ioc 0 y ⊆ Set.Iic y) fun s hs => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hf s ⟨hs.1, hs.2.trans_lt hy.2⟩, mul_one]
    · have h0 : ¬ 0 < s := fun h => hs.2 ⟨h, hs.1⟩
      have : D.f s = 0 := by
        change (openSupport ((1 : ℝ) : EReal)).indicator (fun _ => 1 / 1) s = 0
        exact Set.indicator_of_notMem (fun h => h0 h.1) _
      rw [this, mul_zero]
  rw [e2, e3]
  have e4 : ∫ s in (0 : ℝ)..y, (x + y + s) / 3 = (2 * x * y + 3 * y ^ 2) / 6 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, sub_zero, smul_eq_mul]
    ring
  rw [e4]
  have := hy.1.ne'
  field_simp

/-- The signals `(0.7, 0.6, 0)`. -/
noncomputable def regretProfile : Fin 3 → ℝ := Fin.cons (7 / 10) (Fin.cons (6 / 10) fun _ => 0)

theorem regretProfile_mem : regretProfile ∈ cube 3 averageModel.ω := by
  have h : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → t ∈ closedSupport averageModel.ω := fun t ht => by
    change t ∈ closedSupport ((1 : ℝ) : EReal)
    rwa [closedSupport_coe]
  exact cons_mem_cube.2 ⟨h _ (by norm_num), cons_mem_cube.2 ⟨h _ (by norm_num),
    mem_cube.2 fun _ => h _ (by norm_num)⟩⟩

theorem regretProfile_highestRival : highestRival regretProfile 0 = 6 / 10 := by
  refine le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
    (le_highestRival regretProfile (i := 0) (j := 1) (by decide))
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
  refine Fin.cases le_rfl (fun l => ?_) l
  change (0 : ℝ) ≤ 6 / 10
  norm_num

/-- **Three bidders can regret the outcome of the second-price auction** (Krishna, p. 93). At the
signals `(0.7, 0.6, 0)` bidder `1` wins at the price `v(0.6, 0.6) = 0.5`, but the object is worth
`1.3 / 3` to him. So the equilibrium of Proposition 6.1 is not an ex post equilibrium; and `β^II` is
not a dominant strategy (Krishna, p. 90). -/
theorem uniformAverage_regret {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) :
    averageModel.IsSymmetricEq (secondPrice _ 0) (fun x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).NoRegret (fun _ x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).IsExPost (fun _ x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).IsDominant 0 fun x => v x x := by
  have hd := (indepModel_regular indepValues_average).hasPosDiag
  have hs := hv.strictMonoOn_diag averageModel_strictOwn.strictTogether hd
  have hval : averageModel.val 0 regretProfile = 13 / 30 := by
    rw [SymmetricModel.val, ownFirst_first]
    change (7 / 10 + 6 / 10 + 0 : ℝ) / 3 = 13 / 30
    norm_num
  have h1 : highestRival regretProfile 0 < regretProfile 0 := by
    rw [regretProfile_highestRival]
    change (6 / 10 : ℝ) < 7 / 10
    norm_num
  have h2 : averageModel.val 0 regretProfile <
      v (highestRival regretProfile 0) (highestRival regretProfile 0) := by
    rw [hval, regretProfile_highestRival, averageModel_value hv (by norm_num) (by norm_num)]
    norm_num
  have h3 : averageModel.val 0 regretProfile < v (regretProfile 0) (regretProfile 0) := by
    rw [hval]
    change _ < v (7 / 10) (7 / 10)
    rw [averageModel_value hv (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨-, r2, r3⟩ := SymmetricModel.secondPrice_regret hv hs regretProfile_mem h1 h2
  exact ⟨SymmetricModel.proposition_6_1 hv hs, r2, r3,
    (SymmetricModel.secondPrice_not_dominant regretProfile_mem h3).2⟩

/-- **The English and the second-price auction are not equivalent with three bidders** (Krishna,
p. 87). At the signals `(0.7, 0.6, 0)` bidder `1` wins both auctions in equilibrium. He pays `0.5`
in the second-price auction, but `0.4` in the English auction, where he and the last rival have
observed the exit of the bidder with signal `0`. -/
theorem claim_6_nonequivalence {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) :
    (englishOutcome (averageModel.englishProfile regretProfile)).1 0 = 1 ∧
      (englishOutcome (averageModel.englishProfile regretProfile)).2 = 4 / 10 ∧
      winProb 0 (fun j => v (regretProfile j) (regretProfile j)) 0 = 1 ∧
      (secondPrice (Fin 3) 0).payment (fun j => v (regretProfile j) (regretProfile j)) 0 =
        5 / 10 := by
  have hd := (indepModel_regular indepValues_average).hasPosDiag
  have hu := averageModel_strictOwn.strictTogether
  have hs := hv.strictMonoOn_diag hu hd
  have h1 : highestRival regretProfile 0 < regretProfile 0 := by
    rw [regretProfile_highestRival]
    change (6 / 10 : ℝ) < 7 / 10
    norm_num
  obtain ⟨o1, -, o3⟩ := SymmetricModel.englishOutcome_englishBid hu regretProfile_mem 0
  have hn : ∀ s ∈ closedSupport averageModel.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
  have hw : winProb 0 (fun j => v (regretProfile j) (regretProfile j)) 0 = 1 :=
    winProb_of_forall_lt (b := fun j => v (regretProfile j) (regretProfile j))
      (hn _ (mem_cube.1 regretProfile_mem 0)) fun j hj =>
        hs (mem_cube.1 regretProfile_mem j) (mem_cube.1 regretProfile_mem 0)
          ((highestRival_lt_iff _ _ _).1 h1 j hj)
  refine ⟨o1 h1, ?_, hw, ?_⟩
  · rw [o3 (by rw [o1 h1]; exact one_ne_zero), regretProfile_highestRival, SymmetricModel.val,
      ownFirst_first]
    change (6 / 10 + 6 / 10 + 0 : ℝ) / 3 = 4 / 10
    norm_num
  · change winProb 0 _ 0 * max 0 (highestRival _ 0) + (1 - winProb 0 _ 0) * 0 = _
    rw [hw, highestRival_comp hs.monotoneOn regretProfile_mem, regretProfile_highestRival,
      averageModel_value hv (by norm_num) (by norm_num)]
    norm_num

end Krishna.InterdependentValues
