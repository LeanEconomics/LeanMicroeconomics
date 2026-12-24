/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.RevenueFormulas

/-!
# Revenue comparisons

Krishna, *Auction Theory*, §6.5 (pp. 97-101).

* `equation_6_8`: `v(y, y) ≤ E[u(Y₁, Y₁, Y₂, ..., Y_{N-1}) | X₁ = x, Y₁ = y]` for `y ≤ x`.
* `proposition_6_4`: the English auction yields at least the revenue of the second-price auction.
* `lowerCdf` is `K(· | x)` of (6.9); `lowerCdf_le_lossCdf`: `K(· | x)` dominates `L(· | x)`.
* `proposition_6_5`: the second-price auction yields at least the revenue of the first-price
  auction, and a bidder with any signal `x` pays more on average on winning.
* `proposition_6_6`: the ranking of the three auctions.
* `claim_6_equality_*`: the English and the second-price auction yield the same with private values,
  with independent signals, and with two bidders.
* `claim_6_winners_curse_firstPrice`, `claim_6_winners_curse_secondPrice`: on winning, the bid and
  the expected price are below the expected value conditional on winning (pp. 100-101).
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

/-- Higher distribution functions give lower means of a nondecreasing bounded function; for laws
without atoms on the line. -/
theorem integral_le_of_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) (h : ∀ y, ν.real (Set.Iic y) ≤ μ.real (Set.Iic y))
    {W : ℝ → ℝ} (hW : Monotone W) (hW0 : ∀ y, 0 ≤ W y) (hi : Integrable W ν) :
    Integrable W μ ∧ ∫ y, W y ∂μ ≤ ∫ y, W y ∂ν := by
  have hup : ∀ U : Set ℝ, IsUpperSet U → μ U ≤ ν U := by
    intro U hU
    rcases U.eq_empty_or_nonempty with he | hne
    · simp [he]
    by_cases hb : BddBelow U
    · have hae : ∀ ρ : Measure ℝ, ρ ≪ volume → U =ᵐ[ρ] Set.Ioi (sInf U) := fun ρ hρ => by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hρ (measure_singleton (sInf U)))] with y hy
        refine propext ⟨fun h => lt_of_le_of_ne (csInf_le hb h) fun h' => hy h'.symm, fun h => ?_⟩
        obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne h
        exact hU hzy.le hz
      rw [measure_congr (hae μ hμ), measure_congr (hae ν hν), ← Set.compl_Iic,
        prob_compl_eq_one_sub measurableSet_Iic, prob_compl_eq_one_sub measurableSet_Iic]
      refine tsub_le_tsub_left ?_ 1
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h _)
    · have : U = Set.univ := Set.eq_univ_of_forall fun y => by
        by_contra hy
        exact hb ⟨y, fun z hz => le_of_not_ge fun hzy => hy (hU hzy hz)⟩
      simp [this]
  have hlin : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (W y) ∂ν := by
    rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hW0) hW.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall hW0) hW.measurable.aemeasurable]
    exact lintegral_mono fun t => hup _ fun a b hab ha => lt_of_lt_of_le ha (hW hab)
  have hiμ : Integrable W μ := ⟨hW.measurable.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hW0)]
    exact hlin.trans_lt hi.lintegral_lt_top⟩
  refine ⟨hiμ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiμ (.of_forall hW0),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW0)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hW0)).1 hlin

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-! ### The English and the second-price auction -/

/-- The function `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` of the profile. -/
noncomputable def lastExit (M : SymmetricModel k) (y : Fin (k + 2) → ℝ) : ℝ :=
  M.u (Fin.cons (topOther y) (Fin.tail y))

theorem isValueLike_lastExit : M.IsValueLike M.lastExit := by
  have hmem : ∀ y ∈ cube (k + 2) M.ω,
      (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun y hy =>
    cons_mem_cube.2 ⟨topOther_mem hy, mem_cube.2 fun j => mem_cube.1 hy _⟩
  refine ⟨M.u_meas.comp measurable_consTop, fun σ x y => ?_, fun x hx y hy hxy => ?_,
    fun x hx => M.u_nonneg (hmem x hx)⟩
  · unfold lastExit
    rw [topOther_cons, topOther_cons, Fin.tail_cons, Fin.tail_cons, M.u_symm,
      show (y ∘ σ) = fun j => y (σ j) from rfl, orderStat_comp_equiv σ 1 y]
  · refine M.u_mono (hmem x hx) (hmem y hy) (Fin.cons_le_cons.2 ⟨?_, fun j => hxy _⟩)
    exact (orderStat_one_le_iff _ _).2 fun j => (hxy _).trans (le_orderStat_one (Fin.tail y) j)

/-- On `Y₁ = s ≥ X₂, ..., X_N` the value of `lastExit` is `u(s, s, ...)`. -/
theorem lastExit_cons (t : ℝ) {s : ℝ} {z : Fin k → ℝ} (hz : z ∈ Set.Iic fun _ => s) :
    M.lastExit (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) =
      M.u (Fin.cons s (Fin.cons s z : Fin (k + 1) → ℝ)) := by
  unfold lastExit
  rw [topOther_cons, Fin.tail_cons, orderStat_one_cons hz]

/-- **Equation (6.8)** (Krishna, p. 97): for `y ≤ x`,
`v(y, y) = E[u(Y₁, Y₁, ..., Y_{N-1}) | X₁ = y, Y₁ = y] ≤ E[u(Y₁, Y₁, ..., Y_{N-1}) | X₁ = x, Y₁ =
y]`, at pairs with positive joint density. -/
theorem equation_6_8 (hv : M.IsReducedValue v) {x y : ℝ} (h : (y, y) ∈ M.pairs)
    (h' : (x, y) ∈ M.pairs) (hyx : y ≤ x) :
    v y y = M.condVal M.lastExit y y ∧
      M.condVal M.lastExit y y ≤ M.condVal M.lastExit x y := by
  refine ⟨?_, isValueLike_lastExit.condVal_mono h h' hyx le_rfl⟩
  rw [hv.eq_condVal _ _ h]
  exact condVal_congr fun z hz _ => (lastExit_cons y hz).symm

/-- The payment rule of the second-price auction in equilibrium. -/
noncomputable def secondPay (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (_t s : ℝ) : ℝ :=
  max 0 ((closedSupport M.ω).indicator (fun x => v x x) s)

theorem measurable_max_snd : Measurable fun a : ℝ × ℝ => max (0 : ℝ) a.2 :=
  measurable_const.max measurable_snd

theorem measurable_secondPay (hv : M.IsReducedValue v) :
    Measurable fun a : ℝ × ℝ => M.secondPay v a.1 a.2 :=
  measurable_payRule (p := fun _ y => max 0 y) measurable_max_snd hv.monotoneOn_diag

theorem secondPay_nonneg (t s : ℝ) : 0 ≤ M.secondPay v t s := le_max_left _ _

theorem secondPay_eq (hv : M.IsReducedValue v) (t : ℝ) {s : ℝ} (hs : s ∈ closedSupport M.ω) :
    M.secondPay v t s = v s s := by
  rw [secondPay, Set.indicator_of_mem hs, max_eq_right (hv.nonneg hs hs)]

theorem payIf_nonneg {q : ℝ → ℝ → ℝ} (hq : ∀ t s, 0 ≤ q t s) (y : Fin (k + 2) → ℝ) :
    0 ≤ payIf q y := by
  unfold payIf; split_ifs
  exacts [hq _ _, le_rfl]

theorem integrable_secondPay_slice (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    Integrable (fun w => payIf (M.secondPay v) (Fin.cons t w : Fin (k + 2) → ℝ)) (M.belief t) := by
  have htc := M.types_subset ht
  refine integrable_payIf (measurable_secondPay hv) ht (C := v t t) (fun s hs => ?_)
    (hv.nonneg htc htc)
  rw [abs_of_nonneg (secondPay_nonneg _ _)]
  by_cases hsc : s ∈ closedSupport M.ω
  · rw [secondPay_eq hv t hsc]
    exact hv.monotoneOn_diag hsc htc hs.le
  · rw [secondPay, Set.indicator_of_notMem hsc, max_self]
    exact hv.nonneg htc htc

/-- The mean payment of a bidder with signal `t` in the second-price auction. -/
theorem secondPay_interim (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    ∫ w, payIf (M.secondPay v) (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
      ∫ s in Set.Iio t, v s s ∂(M.highestLaw t) := by
  rw [integral_payIf (measurable_secondPay hv)]
  refine setIntegral_congr_ae measurableSet_Iio ?_
  filter_upwards [M.ae_highestLaw ht] with s hs _ using secondPay_eq hv t hs.1

/-- The mean payment of a bidder with signal `t` in the English auction. -/
theorem englishPay_interim {t : ℝ} (ht : t ∈ M.types) :
    IntegrableOn (fun s => M.condVal M.lastExit t s) (Set.Iio t) (M.highestLaw t) ∧
    ∫ w, M.englishPay (Fin.cons t w) ∂(M.belief t) =
      ∫ s in Set.Iio t, M.condVal M.lastExit t s ∂(M.highestLaw t) := by
  have := M.isProbabilityMeasure_belief ht
  have hint := M.integrable_u_belief ht
  have hc : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
  -- `lastExit` cut off at `t` is dominated by the value
  set H : (Fin (k + 2) → ℝ) → ℝ := M.lastExit
  have hH : M.IsValueLike H := isValueLike_lastExit
  have hφm : Measurable ((Set.Iio t).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iio
  have hle : ∀ w ∈ cube (k + 1) M.ω, 0 ≤ M.englishPay (Fin.cons t w) ∧
      M.englishPay (Fin.cons t w) ≤ M.u (Fin.cons t w) := fun w hw =>
    englishPay_le (cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
  have he : ∀ w, M.englishPay (Fin.cons t w) =
      (Set.Iio t).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * H (Fin.cons t w) := fun w => by
    simp only [englishPay, topOther_cons, Fin.cons_zero, Set.indicator, Set.mem_Iio, H, lastExit]
    split_ifs <;> simp
  have hiE : Integrable (fun w => M.englishPay (Fin.cons t w)) (M.belief t) := by
    refine hint.mono (measurable_englishPay.comp hc).aestronglyMeasurable ?_
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    obtain ⟨h1, h2⟩ := hle w hw
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
    exact h2
  -- a function to which `integral_mul_highest` applies: `H` times the indicator is integrable
  set H' : (Fin (k + 2) → ℝ) → ℝ := fun y => (Set.Iio t).indicator (fun _ => (1 : ℝ))
    (topOther y) * H y
  have hH'm : Measurable H' := (hφm.comp measurable_topOther).mul hH.meas
  have hH'0 : ∀ y ∈ cube (k + 2) M.ω, 0 ≤ H' y := fun y hy =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hH.nonneg y hy)
  have hH's : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
      H' (Fin.cons x (y ∘ σ)) = H' (Fin.cons x y) := fun σ x y => by
    simp only [H', topOther_cons, hH.symm]
    rw [show (y ∘ σ) = fun j => y (σ j) from rfl, orderStat_comp_equiv σ 1 y]
  have hH'e : ∀ w, H' (Fin.cons t w) = M.englishPay (Fin.cons t w) := fun w => by
    rw [he]; simp only [H', topOther_cons]
  have hiH' : Integrable (fun w => H' (Fin.cons t w)) (M.belief t) := by simpa only [hH'e] using hiE
  obtain ⟨e1, e2⟩ := M.integral_mul_highest ht hH'm hH'0 hH's hiH'
    (aestronglyMeasurable_const (b := (1 : ℝ)))
  simp only [one_mul] at e1 e2
  have hcv : ∀ s, M.condVal H' t s =
      (Set.Iio t).indicator (fun s => M.condVal H t s) s := fun s => by
    by_cases hs : s ∈ Set.Iio t
    · rw [Set.indicator_of_mem hs]
      refine condVal_congr fun z hz _ => ?_
      simp only [H', topOther_cons, orderStat_one_cons hz, Set.indicator_of_mem hs, one_mul]
    · rw [Set.indicator_of_notMem hs]
      have : M.condVal H' t s = M.condVal (fun _ => 0) t s := condVal_congr fun z hz _ => by
        simp only [H', topOther_cons, orderStat_one_cons hz, Set.indicator_of_notMem hs, zero_mul]
      rw [this]; simp [condVal]
  simp only [hcv] at e1 e2
  refine ⟨(integrable_indicator_iff measurableSet_Iio).1 (e2.1 hiH'), ?_⟩
  rw [← integral_indicator measurableSet_Iio, ← e1]
  exact integral_congr_ae (.of_forall fun w => (hH'e w).symm)

/-- The expected revenue of the second-price auction in the equilibrium `β^II(x) = v(x, x)`. -/
noncomputable def secondPriceRevenue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : ℝ :=
  M.expRevenue (secondPrice _ 0) fun x => v x x

/-- The expected revenue of the first-price auction in the equilibrium `β^I`. -/
noncomputable def firstPriceRevenue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : ℝ :=
  M.expRevenue (firstPrice _ 0) (M.firstPriceBid v)

theorem ae_diag_mem_pairs (hd : M.HasPosDiag) {t : ℝ} (ht : t ∈ M.types) :
    ∀ᵐ s ∂(M.highestLaw t), s < t → s ∈ closedSupport M.ω ∧ (s, s) ∈ M.pairs ∧
      (t, s) ∈ M.pairs := by
  filter_upwards [M.ae_highestLaw ht, measure_eq_zero_iff_ae_notMem.1
    (M.highestLaw_absolutelyContinuous t (measure_singleton 0))] with s hs h0 hst
  exact ⟨hs.1, hd s (mem_open_of_lt (lt_of_le_of_ne hs.1.1 fun h => h0 h.symm) hst
    (M.types_subset ht)), hs.2⟩

/-- The payments in the second-price auction have a finite expectation, which is at most that of the
payments in the English auction. -/
theorem secondPay_le_englishPay (hv : M.IsReducedValue v) (hd : M.HasPosDiag) :
    Integrable (payIf (M.secondPay v)) M.law ∧
      ∫ y, payIf (M.secondPay v) y ∂M.law ≤ ∫ y, M.englishPay y ∂M.law := by
  refine integral_mono_of_interim (measurable_payIf (measurable_secondPay hv))
    (payIf_nonneg secondPay_nonneg) integrable_englishPay
    (fun t ht => integrable_secondPay_slice hv ht) fun t ht => ?_
  obtain ⟨i1, e1⟩ := englishPay_interim ht
  rw [e1, secondPay_interim hv ht]
  have htc := M.types_subset ht
  have := M.isProbabilityMeasure_highestLaw ht
  refine integral_mono_of_nonneg ?_ i1 ?_
  · refine (ae_restrict_iff' measurableSet_Iio).2 ?_
    filter_upwards [M.ae_highestLaw ht] with s hs _ using hv.nonneg hs.1 hs.1
  · refine (ae_restrict_iff' measurableSet_Iio).2 ?_
    filter_upwards [ae_diag_mem_pairs hd ht] with s hs hst
    obtain ⟨-, h2, h3⟩ := hs hst
    have := equation_6_8 hv h2 h3 (le_of_lt hst)
    exact this.1.trans_le this.2

theorem secondPriceRevenue_eq (hv : M.IsReducedValue v) (hd : M.HasPosDiag)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.secondPriceRevenue v = (k + 2) * ∫ y, payIf (M.secondPay v) y ∂M.law :=
  expRevenue_eq (secondPrice_paysByHighest 0) measurable_max_snd hs
    (fun _ hx => hv.nonneg hx hx) (secondPay_le_englishPay hv hd).1

/-- **Proposition 6.4** (Krishna, pp. 97-98): the expected revenue from the English auction, in the
equilibrium (6.4)-(6.5), is at least the expected revenue from the second-price auction, in the
equilibrium `β^II(x) = v(x, x)`. -/
theorem proposition_6_4 (hu : M.StrictTogether) (hd : M.HasPosDiag) (hv : M.IsReducedValue v) :
    M.secondPriceRevenue v ≤ M.englishRevenue := by
  rw [secondPriceRevenue_eq hv hd (hv.strictMonoOn_diag hu hd), englishRevenue_eq hu]
  exact mul_le_mul_of_nonneg_left (secondPay_le_englishPay hv hd).2 (by positivity)

/-- **When the two revenues agree** (Krishna, p. 98): it suffices that the conditional expectation
of the price `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` given `X₁ = x` and `Y₁ = y < x` does not depend on `x`.
-/
theorem english_eq_secondPrice (hu : M.StrictTogether) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) (h : ∀ x y, y < x → (y, y) ∈ M.pairs → (x, y) ∈ M.pairs →
      M.condVal M.lastExit x y = M.condVal M.lastExit y y) :
    M.englishRevenue = M.secondPriceRevenue v := by
  rw [secondPriceRevenue_eq hv hd (hv.strictMonoOn_diag hu hd), englishRevenue_eq hu]
  congr 1
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  have e1 := (M.integral_law_eq 0 (h := M.englishPay) (by rw [hof]; exact integrable_englishPay)).2
  have e2 := (M.integral_law_eq 0 (h := payIf (M.secondPay v))
    (by rw [hof]; exact (secondPay_le_englishPay hv hd).1)).2
  rw [hof] at e1 e2
  rw [e1, e2]
  refine integral_congr_ae ((M.ae_mem_types 0).mono fun t ht => ?_)
  simp only
  rw [(englishPay_interim ht).2, secondPay_interim hv ht]
  refine setIntegral_congr_ae measurableSet_Iio ?_
  filter_upwards [ae_diag_mem_pairs hd ht] with s hs hst
  obtain ⟨-, h2, h3⟩ := hs hst
  rw [h t s hst h2 h3, (equation_6_8 hv h2 h2 le_rfl).1]

/-- **Two bidders**: the English and the second-price auction yield the same expected revenue. -/
theorem claim_6_equality_two {M : SymmetricModel 0} (hu : M.StrictTogether) (hd : M.HasPosDiag)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) : M.englishRevenue = M.secondPriceRevenue v := by
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y =
      M.u (Fin.cons y (Fin.cons y Fin.elim0 : Fin 1 → ℝ)) := fun t ht => by
    have hp : 0 < M.pairMass t y := ht
    have : M.condVal M.lastExit t y =
        M.condVal (fun _ => M.u (Fin.cons y (Fin.cons y Fin.elim0 : Fin 1 → ℝ))) t y :=
      condVal_congr fun z hz _ => by
        rw [lastExit_cons t hz, Subsingleton.elim z Fin.elim0]
    rw [this, condVal, integral_const_mul]
    exact mul_div_cancel_right₀ _ hp.ne'
  rw [key x h', key y h]

/-- **Private values** (Krishna, p. 98): the English and the second-price auction yield the same
expected revenue. -/
theorem claim_6_equality_private (hp : ∀ x, M.u x = x 0) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) : M.englishRevenue = M.secondPriceRevenue v := by
  have hu : M.StrictTogether := fun w _ θ _ θ' _ h => by simpa [hp] using h
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y = y := fun t ht => by
    have hp' : 0 < M.pairMass t y := ht
    have : M.condVal M.lastExit t y = M.condVal (fun _ => y) t y :=
      condVal_congr fun z hz _ => by rw [lastExit_cons t hz, hp, Fin.cons_zero]
    rw [this, condVal, integral_const_mul]
    exact mul_div_cancel_right₀ _ hp'.ne'
  rw [key x h', key y h]

/-- **Independent signals** (Krishna, p. 98): the English and the second-price auction yield the
same expected revenue, also if values are interdependent. -/
theorem claim_6_equality_independent (hu : M.StrictTogether) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) {p : ℝ → ℝ} (hf : ∀ x, M.f x = ∏ i, p (x i)) :
    M.englishRevenue = M.secondPriceRevenue v := by
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have hcf : ∀ t (z : Fin k → ℝ), M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) =
      p t * (p y * ∏ i, p (z i)) := fun t z => by
    rw [hf, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y =
      (∫ z in Set.Iic (fun _ : Fin k => y),
        M.u (Fin.cons y (Fin.cons y z : Fin (k + 1) → ℝ)) * (p y * ∏ i, p (z i))) /
        ∫ z in Set.Iic (fun _ : Fin k => y), p y * ∏ i, p (z i) := fun t ht => by
    have hp' : 0 < M.pairMass t y := ht
    have hpt : p t ≠ 0 := fun h0 => hp'.ne' (by simp [pairMass, hcf, h0])
    have e : M.condVal M.lastExit t y =
        (∫ z in Set.Iic (fun _ : Fin k => y), p t *
          (M.u (Fin.cons y (Fin.cons y z : Fin (k + 1) → ℝ)) * (p y * ∏ i, p (z i)))) /
          ∫ z in Set.Iic (fun _ : Fin k => y), p t * (p y * ∏ i, p (z i)) := by
      unfold condVal pairMass
      simp only [hcf]
      congr 1
      refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
      simp only [lastExit_cons t hz]
      ring
    rw [e, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hpt]
  rw [key x h', key y h]

/-! ### The second-price and the first-price auction -/

/-- **`K(y | x) = G(y | x) / G(x | x)`** (Krishna, equation (6.9), p. 99) for `y ≤ x`: the
distribution function of `Y₁` given `X₁ = x` and `Y₁ < x`. -/
noncomputable def lowerCdf (M : SymmetricModel k) (y x : ℝ) : ℝ :=
  M.highestCdf x (min y x) / M.highestCdf x x

/-- The law of `Y₁` given `X₁ = x` and `Y₁ ≤ x`. -/
noncomputable def lowerLaw (M : SymmetricModel k) (x : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (M.highestLaw x) (Set.Iic x)

/-- **Equation (6.9)** (Krishna, p. 99): `K(· | x)` is a distribution function, that of `Y₁`
given `X₁ = x` and `Y₁ < x`. -/
theorem equation_6_9 {x : ℝ} (hx : x ∈ M.types) (hG : 0 < M.highestCdf x x) :
    IsProbabilityMeasure (M.lowerLaw x) ∧ (∀ y, (M.lowerLaw x).real (Set.Iic y) = M.lowerCdf y x) ∧
      M.lowerLaw x ≪ volume ∧ ∀ g : ℝ → ℝ, ∫ y, g y ∂(M.lowerLaw x) =
        (∫ y in Set.Iio x, g y ∂(M.highestLaw x)) / M.highestCdf x x := by
  have := M.isProbabilityMeasure_highestLaw hx
  have h0 : M.highestLaw x (Set.Iic x) ≠ 0 := fun h => by
    rw [highestCdf, measureReal_def, h] at hG; simp at hG
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure h0, fun y => ?_, ?_, fun g => ?_⟩
  · rw [lowerLaw, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Iic,
      Set.Iic_inter_Iic, lowerCdf, min_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, highestCdf,
      highestCdf, div_eq_inv_mul, measureReal_def, measureReal_def]
  · exact (ProbabilityTheory.cond_absolutelyContinuous).trans (M.highestLaw_absolutelyContinuous x)
  · rw [lowerLaw, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, div_eq_inv_mul,
      ENNReal.toReal_inv]
    congr 1
    refine (setIntegral_congr_set (Iio_ae_eq_Iic' ?_)).symm
    exact M.highestLaw_absolutelyContinuous x (measure_singleton x)

theorem highestCdf_pos_of_types (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types)
    (hx0 : 0 < x) : 0 < M.highestCdf x x := by
  have hxc := M.types_subset hx
  rcases (lt_or_eq_of_le hxc.2) with h | h
  · exact hR.cdf_pos x ⟨hx0, h⟩
  · have := M.isProbabilityMeasure_highestLaw hx
    have h1 : M.highestLaw x (Set.Iic x) = 1 := by
      refine (mem_ae_iff_prob_eq_one measurableSet_Iic).1 ?_
      filter_upwards [M.ae_highestLaw hx] with s hs
      have := hs.1.2
      rw [← h] at this
      exact Set.mem_Iic.2 (by exact_mod_cast this)
    rw [highestCdf, measureReal_def, h1]; norm_num

/-- **`K(y | x) ≤ L(y | x)`** (Krishna, p. 99): the law of `Y₁` given `X₁ = x` and `Y₁ < x`
stochastically dominates `L(· | x)`. -/
theorem lowerCdf_le_lossCdf (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (y : ℝ) : M.lowerCdf y x ≤ M.lossCdf y x := by
  have hxc := M.types_subset hx
  have hG := highestCdf_pos_of_types hR hx hx0
  unfold lowerCdf lossCdf rateCdf
  rw [div_le_iff₀ hG]
  rcases le_or_gt y 0 with hy | hy
  · simp only [hy, ↓reduceIte, zero_mul]
    exact (highestCdf_of_nonpos hx ((min_le_left _ _).trans hy)).le
  rcases le_or_gt x y with hxy | hxy
  · simp only [not_le.2 hy, hxy, ↓reduceIte, one_mul, min_eq_right, le_refl]
  simp only [not_le.2 hy, not_le.2 hxy, ↓reduceIte, min_eq_left hxy.le]
  have hr := hR.isRate
  have hrI := hr.int y x hy hxy.le (mem_bidDomain_of_types hR hx)
  have iG : IntervalIntegrable (M.highestDensity x) volume 0 x :=
    (integrable_highestDensity hx).intervalIntegrable
  have hsub : Set.uIcc y x ⊆ Set.uIcc 0 x := by
    rw [Set.uIcc_of_le hxy.le, Set.uIcc_of_le hx0.le]; exact Set.Icc_subset_Icc_left hy.le
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
    hsub
  have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := x) Set.right_mem_uIcc
  -- `G(z | x) exp (∫_z^x r)` is nondecreasing in `z`
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, M.highestDensity x s) *
    Real.exp (-∫ t in x..z, M.hazard t)
  have hF := aG.mul (ac_exp aP.neg)
  have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F ((M.highestDensity x z -
      M.hazard z * M.highestCdf x z) * Real.exp (-∫ t in x..z, M.hazard t)) z := by
    filter_upwards [iG.ae_hasDerivAt_integral, hrI.ae_hasDerivAt_integral] with z h1 h2 hz
    have hz0 : 0 < z := by rw [Set.uIcc_of_le hxy.le] at hz; exact hy.trans_le hz.1
    refine ((h1 (hsub hz) 0 Set.left_mem_uIcc).mul
      (h2 hz x Set.right_mem_uIcc).neg.exp).congr_deriv ?_
    rw [highestCdf_eq_interval hx hz0.le]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨-, h2⟩ := ac_integral_eq_sub (F := F) hF hd
  have hnn : 0 ≤ F x - F y := by
    rw [← h2, intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
    have hfin : ∀ᵐ z, M.FiniteAt x z := (ae_pairE_ne_top hx).mono fun z hz => M.finiteAt_iff.2 hz
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfin] with z hz hzf
    have hzo := mem_open_of_lt (hy.trans hz.1) hz.2 hxc
    have e1 := equation_6_1_ge hx (hR.types z hzo) hzf hz.2.le
    refine mul_nonneg (sub_nonneg.2 ?_) (Real.exp_pos _).le
    rw [hazard, div_mul_eq_mul_div, div_le_iff₀ (hR.cdf_pos z hzo)]
    exact e1
  have e1 : F x = M.highestCdf x x := by
    simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact (highestCdf_eq_interval hx hx0.le).symm
  have e2 : F y = M.highestCdf x y * Real.exp (∫ t in y..x, M.hazard t) := by
    simp only [F]
    rw [highestCdf_eq_interval hx hy.le, intervalIntegral.integral_symm y x, neg_neg]
  rw [e1, e2, sub_nonneg] at hnn
  calc M.highestCdf x y = rateKernel M.hazard y x *
        (M.highestCdf x y * Real.exp (∫ t in y..x, M.hazard t)) := by
        rw [rateKernel, mul_left_comm, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hnn (rateKernel_pos _ _ _).le

theorem ae_lowerLaw {x : ℝ} (hx : x ∈ M.types) :
    ∀ᵐ y ∂(M.lowerLaw x), y ∈ closedSupport M.ω ∧ y < x ∧ (x, y) ∈ M.pairs := by
  have h1 : ∀ᵐ y ∂(M.lowerLaw x), y ∈ closedSupport M.ω ∧ (x, y) ∈ M.pairs :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (M.ae_highestLaw hx)
  have h2 : ∀ᵐ y ∂(M.lowerLaw x), y ∈ Set.Iic x := by
    rw [lowerLaw, ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iic) _
  have h3 : ∀ᵐ y ∂(M.lowerLaw x), y ≠ x := measure_eq_zero_iff_ae_notMem.1
    ((ProbabilityTheory.cond_absolutelyContinuous.trans (M.highestLaw_absolutelyContinuous x))
      (measure_singleton x))
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  exact ⟨h1.1, lt_of_le_of_ne h2 h3, h1.2⟩

/-- **The first inequality on p. 100** (Krishna), also the proof of Proposition 6.5: the winning bid
of a bidder with signal `x` in the first-price auction is at most his expected payment on winning in
the second-price auction,
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x) ≤ ∫₀ˣ v(y, y) dK(y | x) = E[β^II(Y₁) | X₁ = x, Y₁ < x]`. -/
theorem firstPriceBid_le_lower (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) (hx0 : 0 < x) :
    M.firstPriceBid v x ≤ ∫ y, v y y ∂(M.lowerLaw x) := by
  have hxc := M.types_subset hx
  obtain ⟨p1, h1, h2, -⟩ := lossCdf_isDistribution hR hx0 (mem_bidDomain_of_types hR hx)
  obtain ⟨p2, h3, h4, -⟩ := equation_6_9 hx (highestCdf_pos_of_types hR hx hx0)
  -- `v(y, y)` continued as a constant below `0` and above `x`
  set W : ℝ → ℝ := fun y => v (max 0 (min y x)) (max 0 (min y x))
  have hcl : ∀ y, max 0 (min y x) ∈ closedSupport M.ω := fun y =>
    mem_closed_of_le (le_max_left _ _) (max_le hx0.le (min_le_right _ _)) hxc
  have hW : Monotone W := fun a b hab =>
    hv.monotoneOn_diag (hcl a) (hcl b) (max_le_max le_rfl (min_le_min hab le_rfl))
  have hW0 : ∀ y, 0 ≤ W y := fun y => hv.nonneg (hcl y) (hcl y)
  have hWe : ∀ y, 0 ≤ y → y ≤ x → W y = v y y := fun y h h' => by
    simp only [W, min_eq_left h', max_eq_right h]
  have hi : Integrable W (M.lowerLaw x) := by
    refine Integrable.of_bound (C := v x x) hW.measurable.aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hW0 y)]
    exact hv.monotoneOn_diag (hcl y) hxc (max_le hx0.le (min_le_right _ _))
  have hac : M.lossLaw x ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have key := (integral_le_of_cdf_le hac h4 (fun y => by
    rw [h2, h3]; exact lowerCdf_le_lossCdf hR hx hx0 y) hW hW0 hi).2
  have e1 : M.firstPriceBid v x = ∫ y, W y ∂(M.lossLaw x) :=
    (firstPriceBid_eq (mem_bidDomain_of_types hR hx)).trans <|
    integral_congr_ae (h1.mono fun y hy => (hWe y hy.1.le hy.2).symm)
  have e2 : ∫ y, v y y ∂(M.lowerLaw x) = ∫ y, W y ∂(M.lowerLaw x) :=
    integral_congr_ae ((ae_lowerLaw hx).mono fun y hy => (hWe y hy.1.1 hy.2.1.le).symm)
  rw [e1, e2]
  exact key

/-- The payment rule of the first-price auction in equilibrium. -/
noncomputable def firstPay (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (t _s : ℝ) : ℝ :=
  (closedSupport M.ω).indicator (M.firstPriceBid v) t

theorem measurable_firstPay (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    Measurable fun a : ℝ × ℝ => M.firstPay v a.1 a.2 :=
  measurable_payRule (p := fun b _ => b) measurable_fst (firstPriceBid_properties hv hR).2.2.1

theorem firstPay_nonneg (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) (t s : ℝ) :
    0 ≤ M.firstPay v t s :=
  Set.indicator_nonneg (fun t ht => ((firstPriceBid_properties hv hR).2.1 t ht).1) t

/-- The mean payment of a bidder with signal `t` in the first-price auction, which is
`β^I(t) G(t | t)`, is at most that in the second-price auction. -/
theorem firstPay_interim_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {t : ℝ}
    (ht : t ∈ M.types) :
    ∫ w, payIf (M.firstPay v) (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
        M.firstPriceBid v t * M.highestCdf t t ∧
      M.firstPriceBid v t * M.highestCdf t t ≤ ∫ s in Set.Iio t, v s s ∂(M.highestLaw t) := by
  have htc := M.types_subset ht
  constructor
  · rw [integral_payIf (measurable_firstPay hv hR)]
    simp only [firstPay, Set.indicator_of_mem htc, setIntegral_const, smul_eq_mul]
    rw [mul_comm, highestCdf, measureReal_congr (Iio_ae_eq_Iic'
      (M.highestLaw_absolutelyContinuous t (measure_singleton t)))]
  · rcases htc.1.eq_or_lt with h | h0
    · rw [← h, (firstPriceBid_properties hv hR).1, zero_mul]
      refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Iio).2 ?_)
      filter_upwards [M.ae_highestLaw (h ▸ ht)] with s hs _ using hv.nonneg hs.1 hs.1
    · have hG := highestCdf_pos_of_types hR ht h0
      have := firstPriceBid_le_lower hv hR ht h0
      rw [(equation_6_9 ht hG).2.2.2 fun y => v y y] at this
      exact (le_div_iff₀ hG).1 this

theorem firstPay_le_secondPay (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    Integrable (payIf (M.firstPay v)) M.law ∧
      ∫ y, payIf (M.firstPay v) y ∂M.law ≤ ∫ y, payIf (M.secondPay v) y ∂M.law := by
  refine integral_mono_of_interim (measurable_payIf (measurable_firstPay hv hR))
    (payIf_nonneg (firstPay_nonneg hv hR)) (secondPay_le_englishPay hv hR.hasPosDiag).1
    (fun t ht => ?_) fun t ht => ?_
  · refine integrable_payIf (measurable_firstPay hv hR) ht (C := M.firstPay v t t)
      (fun s _ => ?_) (firstPay_nonneg hv hR t t)
    rw [abs_of_nonneg (firstPay_nonneg hv hR t s)]
    exact le_rfl
  · obtain ⟨h1, h2⟩ := firstPay_interim_le hv hR ht
    rw [h1, secondPay_interim hv ht]
    exact h2

theorem firstPriceRevenue_eq (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.firstPriceRevenue v = (k + 2) * ∫ y, payIf (M.firstPay v) y ∂M.law :=
  expRevenue_eq (firstPrice_paysByHighest 0) measurable_fst
    ((firstPriceBid_properties hv hR).2.2.2 hs).1
    (fun _ hx => ((firstPriceBid_properties hv hR).2.1 _ hx).1) (firstPay_le_secondPay hv hR).1

/-- **Proposition 6.5** (Krishna, pp. 98-99): the expected revenue from the second-price auction is
at least the expected revenue from the first-price auction, in the equilibria of Propositions 6.1
and 6.3. -/
theorem proposition_6_5 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.firstPriceRevenue v ≤ M.secondPriceRevenue v := by
  rw [secondPriceRevenue_eq hv hR.hasPosDiag hs, firstPriceRevenue_eq hv hR hs]
  exact mul_le_mul_of_nonneg_left (firstPay_le_secondPay hv hR).2 (by positivity)

/-- **Proposition 6.6** (Krishna, p. 100): in the symmetric model with interdependent values and
affiliated signals `E[R^Eng] ≥ E[R^II] ≥ E[R^I]`. -/
theorem proposition_6_6 (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) :
    M.firstPriceRevenue v ≤ M.secondPriceRevenue v ∧ M.secondPriceRevenue v ≤ M.englishRevenue :=
  ⟨proposition_6_5 hv hR (hv.strictMonoOn_diag hu hR.hasPosDiag),
    proposition_6_4 hu hR.hasPosDiag hv⟩

/-! ### Equilibrium bidding and the winner's curse -/

/-- **`E[V₁ | X₁ = x, Y₁ < x]`**, the expected value of a bidder with signal `x` conditional on
winning, as an average over the others' signals. -/
noncomputable def valueOnWinning (M : SymmetricModel k) (x : ℝ) : ℝ :=
  (∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < x}, M.u (Fin.cons x w) ∂(M.belief x)) /
    (M.belief x).real {w : Fin (k + 1) → ℝ | orderStat 1 w < x}

/-- `E[V₁ | X₁ = x, Y₁ < x] = ∫₀ˣ v(x, y) dK(y | x)` (Krishna, p. 101). -/
theorem valueOnWinning_eq (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) :
    Integrable (v x) (M.lowerLaw x) ∧ M.valueOnWinning x = ∫ y, v x y ∂(M.lowerLaw x) := by
  have hP := M.isProbabilityMeasure_highestLaw hx
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < x} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  have hφ : Measurable ((Set.Iio x).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iio
  have h1 := (M.integral_mul_highest hx M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief hx) hφ.aestronglyMeasurable).1
  have e1 : ∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < x}, M.u (Fin.cons x w) ∂(M.belief x) =
      ∫ w, (Set.Iio x).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * M.u (Fin.cons x w)
        ∂(M.belief x) := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Set.indicator, Set.mem_Iio, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have e2 : ∫ s, (Set.Iio x).indicator (fun _ => (1 : ℝ)) s * M.condVal M.u x s
      ∂(M.highestLaw x) = ∫ s in Set.Iio x, v x s ∂(M.highestLaw x) := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae ((M.ae_highestLaw hx).mono fun s hs => ?_)
    simp only [Set.indicator, hv.eq_condVal x s hs.2]
    split_ifs <;> simp
  have e3 : (M.belief x).real {w : Fin (k + 1) → ℝ | orderStat 1 w < x} = M.highestCdf x x := by
    rw [highestCdf, ← measureReal_congr (Iio_ae_eq_Iic'
      (M.highestLaw_absolutelyContinuous x (measure_singleton x))), highestLaw,
      map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
    rfl
  refine ⟨?_, ?_⟩
  · rw [lowerLaw, ProbabilityTheory.cond]
    refine (integrable_v hv hx).1.integrableOn.smul_measure (ENNReal.inv_ne_top.2 fun h => ?_)
    rw [highestCdf, measureReal_def, h] at hG
    simp at hG
  · rw [valueOnWinning, e1, h1, e2, e3, (equation_6_9 hx hG).2.2.2]

/-- **No winner's curse in the second-price auction** (Krishna, p. 101): the expected price on
winning, `E[β^II(Y₁) | X₁ = x, Y₁ < x]`, is below `E[V₁ | X₁ = x, Y₁ < x]`. -/
theorem claim_6_winners_curse_secondPrice (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x) :
    ∫ y, v y y ∂(M.lowerLaw x) < M.valueOnWinning x := by
  have hxc := M.types_subset hx
  have hG := highestCdf_pos_of_types hR hx hx0
  obtain ⟨p2, -, h4, -⟩ := equation_6_9 hx hG
  obtain ⟨i1, e1⟩ := valueOnWinning_eq hv hx hG
  have hae : ∀ᵐ y ∂(M.lowerLaw x), 0 ≤ v y y ∧ v y y < v x y := by
    filter_upwards [ae_lowerLaw hx, measure_eq_zero_iff_ae_notMem.1 (h4 (measure_singleton 0))]
      with y hy h0
    have hyo := mem_open_of_lt (lt_of_le_of_ne hy.1.1 fun h => h0 h.symm) hy.2.1 hxc
    exact ⟨hv.nonneg hy.1 hy.1, hv.diag_lt hu (hR.hasPosDiag y hyo) hy.2.2 hy.2.1⟩
  have hWm : AEStronglyMeasurable (fun y => v y y) (M.lowerLaw x) := by
    have := (aestronglyMeasurable_highestLaw (hv.monotoneOn_diag) hx)
    exact this.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have i2 : Integrable (fun y => v y y) (M.lowerLaw x) :=
    i1.mono hWm (hae.mono fun y hy => by
      rw [Real.norm_of_nonneg hy.1, Real.norm_of_nonneg (hy.1.trans hy.2.le)]; exact hy.2.le)
  rw [e1, ← sub_pos, ← integral_sub i1 i2]
  refine (integral_pos_iff_support_of_nonneg_ae (hae.mono fun y hy => sub_nonneg.2 hy.2.le)
    (i1.sub i2)).2 ?_
  have : Function.support (fun y => v x y - v y y) =ᵐ[M.lowerLaw x] Set.univ :=
    hae.mono fun y hy => propext ⟨fun _ => trivial, fun _ => (sub_pos.2 hy.2).ne'⟩
  change 0 < (M.lowerLaw x) (Function.support fun y => v x y - v y y)
  rw [measure_congr this, measure_univ]
  exact one_pos

/-- **No winner's curse in the first-price auction** (Krishna, pp. 100-101): the equilibrium bid of
a bidder with signal `x > 0` is below his expected value conditional on winning,
`β^I(x) < E[V₁ | X₁ = x, Y₁ < x]`. -/
theorem claim_6_winners_curse_firstPrice (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x) :
    M.firstPriceBid v x < M.valueOnWinning x :=
  (firstPriceBid_le_lower hv hR hx hx0).trans_lt
    (claim_6_winners_curse_secondPrice hu hR hv hx hx0)

end SymmetricModel

end Krishna.InterdependentValues
