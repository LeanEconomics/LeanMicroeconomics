/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.EnglishEquilibrium
import KrishnaInterdependentValues.FirstPriceEquilibrium
import KrishnaInterdependentValues.SecondPriceEquilibrium

/-!
# Expected revenues as averages over a bidder's payments

Krishna, *Auction Theory*, §6.5 (pp. 97-99).

* `payIf q`: the payment of the first bidder if he has the highest signal, as a function of the
  profile; `englishPay M`: the same for the English auction, `u(Y₁, Y₁, Y₂, ..., Y_{N-1})`.
* `expRevenue_eq`, `englishRevenue_eq`: the expected revenue in the equilibrium of the game is `N`
  times the expected payment of a bidder.
* `integral_payIf`: given the own signal `t` this payment has the mean `∫_{s < t} q(t, s) dG(s |
  t)`.
* `integral_mono_of_interim`: comparing the payments type by type.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- A nondecreasing function on `[0, ω]`, extended by zero, is Borel measurable. -/
theorem measurable_indicator_of_monotoneOn {ω : EReal} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (closedSupport ω)) : Measurable ((closedSupport ω).indicator β) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {s | s ∈ closedSupport ω ∧ β s ≤ c} :=
    Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => by
      have h := (ordConnected_closedSupport ω).out hx.1 hy.1 hz
      exact ⟨h, (hβ h hy.1 hz.2).trans hy.2⟩⟩
  have h2 : (closedSupport ω).indicator β ⁻¹' Set.Iic c =
      {s | s ∈ closedSupport ω ∧ β s ≤ c} ∪ ((closedSupport ω)ᶜ ∩ {_s | 0 ≤ c}) := by
    ext s
    by_cases hs : s ∈ closedSupport ω
    · rw [Set.mem_preimage, Set.indicator_of_mem hs]
      exact ⟨fun h => Or.inl ⟨hs, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hs h.1⟩
    · rw [Set.mem_preimage, Set.indicator_of_notMem hs]
      exact ⟨fun h => Or.inr ⟨hs, h⟩, fun h => h.elim (fun h => absurd h.1 hs) fun h => h.2⟩
  rw [h2]
  exact h1.union ((measurableSet_closedSupport ω).compl.inter (MeasurableSet.const _))

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k}

/-- The highest of the others' signals in a profile with the own signal first. -/
noncomputable def topOther (y : Fin (k + 2) → ℝ) : ℝ := orderStat 1 (Fin.tail y)

theorem measurable_topOther : Measurable (topOther : (Fin (k + 2) → ℝ) → ℝ) :=
  (measurable_orderStat 1).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem topOther_cons (t : ℝ) (w : Fin (k + 1) → ℝ) :
    topOther (Fin.cons t w : Fin (k + 2) → ℝ) = orderStat 1 w := by
  rw [topOther, Fin.tail_cons]

theorem topOther_ownFirst (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) :
    topOther (ownFirst i x) = highestRival x i := by
  rw [highestRival_eq_orderStat, ownFirst, topOther_cons]

/-- The payment `q(x₁, Y₁)` of bidder `1` if he has the highest signal, and `0` otherwise. -/
noncomputable def payIf (q : ℝ → ℝ → ℝ) (y : Fin (k + 2) → ℝ) : ℝ :=
  if topOther y < y 0 then q (y 0) (topOther y) else 0

/-- The payment of bidder `1` in the English auction: `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` if he has the
highest signal, and `0` otherwise. -/
noncomputable def englishPay (M : SymmetricModel k) (y : Fin (k + 2) → ℝ) : ℝ :=
  if topOther y < y 0 then M.u (Fin.cons (topOther y) (Fin.tail y)) else 0

theorem measurable_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) :
    Measurable (payIf q : (Fin (k + 2) → ℝ) → ℝ) :=
  Measurable.ite (measurableSet_lt measurable_topOther (measurable_pi_apply 0))
    (hq.comp ((measurable_pi_apply 0).prodMk measurable_topOther)) measurable_const

theorem measurable_consTop : Measurable fun y : Fin (k + 2) → ℝ =>
    (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) := by
  have h : Measurable fun y : Fin (k + 2) → ℝ => (topOther y, Fin.tail y) :=
    measurable_topOther.prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  exact (measurable_fin_cons (k + 1)).comp h

theorem measurable_englishPay : Measurable (M.englishPay) :=
  Measurable.ite (measurableSet_lt measurable_topOther (measurable_pi_apply 0))
    (M.u_meas.comp measurable_consTop) measurable_const

/-- Almost surely the signals lie in `[0, ω]` and are pairwise different. -/
theorem ae_law_injective : ∀ᵐ x ∂M.law, x ∈ cube (k + 2) M.ω ∧ Function.Injective x :=
  M.ae_law_mem_cube.and (M.law_absolutelyContinuous.ae_le (ae_injective_pi (k + 2)))

theorem highestRival_ne {x : Fin (k + 2) → ℝ} (hx : Function.Injective x) (i : Fin (k + 2)) :
    highestRival x i ≠ x i := by
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
  rw [he]; exact hx.ne hj

theorem topOther_mem {y : Fin (k + 2) → ℝ} (hy : y ∈ cube (k + 2) M.ω) :
    topOther y ∈ closedSupport M.ω := by
  have := highestRival_mem hy 0
  rwa [← topOther_ownFirst, ownFirst_first] at this

/-- The expected revenue as a sum over the bidders' payments, each of which has the same
expectation. -/
theorem integral_sum_ownFirst {g : (Fin (k + 2) → ℝ) → ℝ} (hg : Measurable g)
    (hi : Integrable g M.law) :
    ∫ x, ∑ i, g (ownFirst i x) ∂M.law = (k + 2) * ∫ x, g x ∂M.law := by
  have h1 : ∀ i : Fin (k + 2), Integrable (fun x => g (ownFirst i x)) M.law := fun i =>
    (M.measurePreserving_ownFirst i).integrable_comp_of_integrable hi
  have h2 : ∀ i : Fin (k + 2), ∫ x, g (ownFirst i x) ∂M.law = ∫ x, g x ∂M.law := fun i => by
    conv_rhs => rw [← (M.measurePreserving_ownFirst i).map_eq]
    exact (integral_map (measurable_ownFirst i).aemeasurable hg.aestronglyMeasurable).symm
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem measurable_payRule {ω : EReal} {p : ℝ → ℝ → ℝ} (hp : Measurable fun a : ℝ × ℝ => p a.1 a.2)
    {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport ω)) :
    Measurable fun a : ℝ × ℝ => p ((closedSupport ω).indicator β a.1)
      ((closedSupport ω).indicator β a.2) := by
  have hm := measurable_indicator_of_monotoneOn hβ
  have h : Measurable fun a : ℝ × ℝ => ((closedSupport ω).indicator β a.1,
      (closedSupport ω).indicator β a.2) := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  exact hp.comp h

/-- **Expected revenue of a sealed-bid auction** in a symmetric equilibrium `β` that is strictly
increasing: `N` times the expected payment of a bidder. -/
theorem expRevenue_eq {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (hp : Measurable fun a : ℝ × ℝ => p a.1 a.2) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s)
    (hi : Integrable (payIf fun t s => p ((closedSupport M.ω).indicator β t)
      ((closedSupport M.ω).indicator β s)) M.law) :
    M.expRevenue A β = (k + 2) * ∫ y, payIf (fun t s => p ((closedSupport M.ω).indicator β t)
      ((closedSupport M.ω).indicator β s)) y ∂M.law := by
  rw [← integral_sum_ownFirst (measurable_payIf (measurable_payRule hp hβ.monotoneOn)) hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_law_injective] with x ⟨hx, hinj⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi := mem_cube.1 hx i
  have hy := highestRival_mem hx i
  unfold payIf Format.payment
  rw [topOther_ownFirst, ownFirst_zero, hA.lose, hA.win, mul_zero, add_zero,
    highestRival_comp hβ.monotoneOn hx]
  simp only [Set.indicator_of_mem hxi, Set.indicator_of_mem hy]
  rcases lt_or_gt_of_ne (highestRival_ne hinj i) with h | h
  · simp only [h, ↓reduceIte]
    rw [winProb_of_forall_lt (b := fun j => β (x j)) (hr _ hxi) fun j hj =>
      hβ (mem_cube.1 hx j) hxi ((highestRival_lt_iff x i _).1 h j hj), one_mul]
  · simp only [not_lt.2 h.le, ↓reduceIte]
    obtain ⟨j, -, he⟩ := exists_highestRival_eq x i
    rw [he] at h
    rw [winProb_of_lt (b := fun j => β (x j)) (j := j) (hβ hxi (mem_cube.1 hx j) h), zero_mul]

/-- The expected revenue of the English auction when all bidders follow (6.4)-(6.5). -/
noncomputable def englishRevenue (M : SymmetricModel k) : ℝ :=
  ∫ x, ∑ i, (englishOutcome (M.englishProfile x)).1 i * (englishOutcome (M.englishProfile x)).2
    ∂M.law

theorem englishPay_le {y : Fin (k + 2) → ℝ} (hy : y ∈ cube (k + 2) M.ω) :
    0 ≤ M.englishPay y ∧ M.englishPay y ≤ M.u y := by
  unfold englishPay
  split_ifs with h
  · have hm : (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
      cons_mem_cube.2 ⟨topOther_mem hy, mem_cube.2 fun j => mem_cube.1 hy _⟩
    refine ⟨M.u_nonneg hm, M.u_mono hm hy ?_⟩
    conv_rhs => rw [← Fin.cons_self_tail y]
    exact Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, M.u_nonneg hy⟩

/-- Integrability of `u(X)` under the law of the signals. -/
theorem integrable_u_law : Integrable M.u M.law := by
  rw [law, integrable_withDensity_iff_integrable_smul' M.f_meas.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine M.u_int.congr (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (M.f_nonneg x), smul_eq_mul, mul_comm]

theorem integrable_englishPay : Integrable M.englishPay M.law := by
  refine integrable_u_law.mono measurable_englishPay.aestronglyMeasurable ?_
  filter_upwards [M.ae_law_mem_cube] with y hy
  obtain ⟨h1, h2⟩ := englishPay_le hy
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
  exact h2

/-- **Expected revenue of the English auction**: `N` times the expected payment of a bidder, who
pays `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` if he has the highest signal (Krishna, p. 98). -/
theorem englishRevenue_eq (hu : M.StrictTogether) :
    M.englishRevenue = (k + 2) * ∫ y, M.englishPay y ∂M.law := by
  rw [← integral_sum_ownFirst measurable_englishPay integrable_englishPay]
  refine integral_congr_ae ?_
  filter_upwards [ae_law_injective] with x ⟨hx, hinj⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := englishOutcome_englishBid hu hx i
  unfold englishPay
  rw [topOther_ownFirst, ownFirst_zero]
  rcases lt_or_gt_of_ne (highestRival_ne hinj i) with h | h
  · simp only [h, ↓reduceIte]
    rw [h1 h, one_mul, h3 (by rw [h1 h]; exact one_ne_zero), val]
    congr 1
    unfold ownFirst
    rw [Function.update_self, Fin.removeNth_update, Fin.tail_cons]
  · simp only [not_lt.2 h.le, ↓reduceIte]
    rw [h2 h, zero_mul]

/-! ### Averages given the own signal -/

/-- The expected payment given the own signal `t`: `∫_{s < t} q(t, s) dG(s | t)`. -/
theorem integral_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) (t : ℝ) :
    ∫ w, payIf q (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
      ∫ s in Set.Iio t, q t s ∂(M.highestLaw t) := by
  have hm : Measurable ((Set.Iio t).indicator (q t)) :=
    (hq.comp measurable_prodMk_left).indicator measurableSet_Iio
  rw [← integral_indicator measurableSet_Iio, highestLaw,
    integral_map (measurable_orderStat 1).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [payIf, topOther_cons, Fin.cons_zero, Set.indicator, Set.mem_Iio]

/-- **Comparison type by type** (the argument on p. 98): if for every type `t` the conditional
expectation of `g ≥ 0` is at most that of `g'`, then `E[g(X)] ≤ E[g'(X)]`. -/
theorem integral_mono_of_interim {g g' : (Fin (k + 2) → ℝ) → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hi' : Integrable g' M.law)
    (hs : ∀ t ∈ M.types, Integrable (fun w => g (Fin.cons t w)) (M.belief t))
    (h : ∀ t ∈ M.types, ∫ w, g (Fin.cons t w) ∂(M.belief t) ≤
      ∫ w, g' (Fin.cons t w) ∂(M.belief t)) :
    Integrable g M.law ∧ ∫ x, g x ∂M.law ≤ ∫ x, g' x ∂M.law := by
  have hty := M.ae_mem_types 0
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  obtain ⟨j1, j2⟩ := M.integral_law_eq 0 (h := g') (by rw [hof]; exact hi')
  rw [hof] at j2
  have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂M.law =
      ∫⁻ t, ENNReal.ofReal (∫ w, g (Fin.cons t w) ∂(M.belief t)) ∂(M.law.map fun x => x 0) := by
    have hspec := M.signals.post_spec 0
    have := hspec.markov
    have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂M.law =
        ∫⁻ t, ∫⁻ x, ENNReal.ofReal (g x) ∂(M.signals.post 0 t) ∂(M.law.map fun x => x 0) := by
      conv_lhs => rw [← show (M.law.map fun x => x 0).bind (M.signals.post 0) = M.law from
        hspec.average]
      exact Measure.lintegral_bind (M.signals.post 0).measurable.aemeasurable
        hg.ennreal_ofReal.aemeasurable
    rw [h1]
    refine lintegral_congr_ae (hty.mono fun t ht => ?_)
    have h2 := M.integral_post ht 0 g
    have h3 := (M.integrable_post_iff ht 0 g).2 (hs t ht)
    rw [hof] at h2 h3
    simp only
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h3 (.of_forall hg0)]
  have hi : Integrable g M.law := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hg0), hlin]
    exact (lintegral_mono_ae (hty.mono fun t ht => ENNReal.ofReal_le_ofReal (h t ht))).trans_lt
      j1.lintegral_lt_top
  refine ⟨hi, ?_⟩
  obtain ⟨j3, j4⟩ := M.integral_law_eq 0 (h := g) (by rw [hof]; exact hi)
  rw [hof] at j4
  rw [j2, j4]
  exact integral_mono_ae j3 j1 (hty.mono fun t ht => h t ht)

/-- A bounded payment rule has an expectation given the own signal. -/
theorem integrable_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) {t C : ℝ}
    (ht : t ∈ M.types) (h : ∀ s < t, |q t s| ≤ C) (hC : 0 ≤ C) :
    Integrable (fun w => payIf q (Fin.cons t w : Fin (k + 2) → ℝ)) (M.belief t) := by
  have := M.isProbabilityMeasure_belief ht
  refine Integrable.of_bound (C := C) ((measurable_payIf hq).comp ((measurable_fin_cons (k +
      1)).comp
    measurable_prodMk_left)).aestronglyMeasurable (.of_forall fun w => ?_)
  simp only [payIf, topOther_cons, Fin.cons_zero]
  split_ifs with hlt
  · exact h _ hlt
  · simpa using hC

end SymmetricModel

end Krishna.InterdependentValues
