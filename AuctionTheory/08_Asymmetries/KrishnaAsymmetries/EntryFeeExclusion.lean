/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.EntryFeeEquilibria
import KrishnaAsymmetries.ExclusionPrinciple
import KrishnaAsymmetries.InformedBidder
import KrishnaFoundations.FourFunctions

/-!
# Entry fees and the exclusion principle

Krishna, *Auction Theory*, p. 124: an entry fee excludes buyers as well as a reserve price does, "so
a similar conclusion holds", namely that with sufficiently strong affiliation excluding buyers does
not pay.

* `claim_8_4_entry_fee`: this holds if two bidders have the same value. Without fee and reserve
  price the seller obtains the whole surplus, and no equilibrium for any fee and any reserve price
  gives more. In the equilibrium of `claim_8_4_entry_fee_equilibrium` a fee lowers the revenue.
* `claim_8_4_small_fee`: it does not hold in Example 8.5, where a reserve price never pays. There a
  small entry fee raises the revenue. The loss from excluded bidders is of the second order, since
  only bidders with values below `9 e` can stay out (`small_fee_entry`); all others pay the fee.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Bidders with the same value -/

theorem measurable_diagonal : Measurable fun (v : ℝ) (_ : Fin 2) => v :=
  measurable_pi_iff.2 fun _ => measurable_id

/-- Both bidders know the common value, which has the law `μ`. -/
noncomputable def sameValue (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    SignalStructure fun _ : Fin 2 => ℝ where
  prior := μ.map fun v _ => v
  prior_prob := inferInstance
  post _ := ProbabilityTheory.Kernel.deterministic (fun v _ => v) measurable_diagonal
  post_spec i := {
    markov := inferInstance
    own := fun t => by
      rw [ProbabilityTheory.Kernel.deterministic_apply,
        ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
    average := by
      rw [Measure.map_map (measurable_pi_apply i) measurable_diagonal,
        Measure.deterministic_comp_eq_map]
      exact congrArg _ (Measure.map_id) }

/-- The second-price auction with the reserve price `r` and the entry fee `e`. -/
noncomputable def sameValueAuction (μ : Measure ℝ) [IsProbabilityMeasure μ] (r e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame ((secondPrice (Fin 2) r).withEntryFee e) (sameValue μ) fun i x => x i

theorem sameValueAuction_interim (μ : Measure ℝ) [IsProbabilityMeasure μ] (r e : ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) (t b : ℝ) :
    (sameValueAuction μ r e).interim β i t b = ((secondPrice (Fin 2) r).withEntryFee e).payoff
      (Function.update (fun j => β j t) i b) i t := by
  have e1 : (sameValueAuction μ r e).interim β i t b =
      ∫ x, (sameValueAuction μ r e).devPayoff β i b x ∂(ProbabilityTheory.Kernel.deterministic
        (fun (v : ℝ) (_ : Fin 2) => v) measurable_diagonal t) := rfl
  rw [e1, ProbabilityTheory.Kernel.deterministic_apply, integral_dirac]
  rfl

theorem withEntryFee_payoff (r e v : ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
    ((secondPrice (Fin 2) r).withEntryFee e).payoff b i v =
      winShare (b i - r) (b i.rev - r) * (v - max r (b i.rev)) - entryCost e (b i) := by
  rw [Format.payoff_eq, withEntryFee_payment, secondPrice_two_payment]
  change winProb r b i * v - _ = _
  rw [winProb_eq_winShare]
  ring

/-- **Bidders with the same value**: revenue is at most the value if no bidder makes a loss. -/
theorem sameValue_revenue_le {r e t : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (ht : 0 ≤ t) {b : Fin 2 → ℝ}
    (h : ∀ i, 0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).payoff b i t) :
    0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).revenueAt b ∧
      ((secondPrice (Fin 2) r).withEntryFee e).revenueAt b ≤ t := by
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [withEntryFee_payment, secondPrice_payment]
    refine add_nonneg (mul_nonneg (winProb_nonneg _ _ _) (hr.trans (le_max_left _ _))) ?_
    unfold entryCost; split_ifs <;> linarith
  · have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
    simp only [Format.payoff_eq] at h1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    have h2 : ∑ i, winProb ((secondPrice (Fin 2) r).withEntryFee e).reserve b i ≤ 1 := by
      by_cases hb : ∃ i, ((secondPrice (Fin 2) r).withEntryFee e).reserve ≤ b i
      · exact (sum_winProb hb).le
      · push Not at hb
        rw [Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt hb i]
        exact zero_le_one
    have h3 := mul_le_mul_of_nonneg_right h2 ht
    unfold Format.revenueAt
    linarith

theorem ae_sameValue {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∀ᵐ v ∂μ, 0 ≤ v) :
    ∀ᵐ y ∂(sameValue μ).prior, 0 ≤ y 0 ∧ y = fun _ => y 0 := by
  have h : ∀ᵐ y ∂(sameValue μ).prior, 0 ≤ y 0 ∧ y 1 = y 0 := by
    refine (ae_map_iff measurable_diagonal.aemeasurable ?_).2 (h0.mono fun v hv => ⟨hv, rfl⟩)
    exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0))
  filter_upwards [h] with y hy
  refine ⟨hy.1, funext fun i => ?_⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rfl
  · exact hy.2

/-- **Excluding buyers does not pay under sufficiently strong affiliation** (Krishna, p. 124). Two
bidders have the same value `V ≥ 0`, so that their values are affiliated. Without a reserve price
and an entry fee it is an equilibrium to bid the value, and the expected revenue is `E[V]`. In every
equilibrium for every reserve price and entry fee the expected revenue is at most `E[V]`. -/
theorem claim_8_4_entry_fee {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∀ᵐ v ∂μ, 0 ≤ v)
    (hi : Integrable (fun v => v) μ) :
    AffiliatedLaw (sameValue μ).prior ∧
      (sameValueAuction μ 0 0).IsBNE (fun _ x => x) ∧
      ∫ y, ((secondPrice (Fin 2) 0).withEntryFee 0).revenueAt y ∂(sameValue μ).prior = ∫ v, v ∂μ ∧
      ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → ∀ β : Fin 2 → ℝ → ℝ,
        (sameValueAuction μ r e).IsBNEOn (fun _ => Set.Ici 0) β →
          ∫ y, ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y)
            ∂(sameValue μ).prior ≤ ∫ v, v ∂μ := by
  have hprior : ∫ y, y 0 ∂(sameValue μ).prior = ∫ v, v ∂μ :=
    integral_map measurable_diagonal.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable
  have hint : Integrable (fun y : Fin 2 → ℝ => y 0) (sameValue μ).prior :=
    (integrable_map_measure (measurable_pi_apply 0).aestronglyMeasurable
      measurable_diagonal.aemeasurable).2 hi
  have hz : ∀ b, entryCost 0 b = 0 := fun b => by unfold entryCost; split_ifs <;> rfl
  refine ⟨AffLE.map (affiliatedLaw_of_linearOrder μ) measurable_diagonal (fun _ _ => rfl)
    fun _ _ => rfl, fun i t b => ?_, ?_, fun r e hr he β hβ => ?_⟩
  · rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
      withEntryFee_payoff, hz, hz]
    have h := secondPrice_payoff_le_self 0 (fun _ : Fin 2 => t) i t b
    rw [secondPrice_payoff, secondPrice_payoff, winProb_eq_winShare, winProb_eq_winShare,
      highestRival_fin_two, highestRival_fin_two] at h
    rw [sub_zero (winShare _ _ * _), sub_zero (winShare _ _ * _)]
    exact h
  · rw [← hprior]
    refine integral_congr_ae ((ae_sameValue h0).mono fun y hy => ?_)
    simp only
    rw [hy.2]
    simp only [Format.revenueAt, withEntryFee_payment, hz, add_zero, secondPrice_two_payment,
      sub_zero, winShare_self hy.1, max_eq_right hy.1, Fin.sum_univ_two]
    ring
  · rw [← hprior]
    have key : ∀ᵐ y ∂(sameValue μ).prior,
        0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y) ∧
          ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y) ≤ y 0 := by
      refine (ae_sameValue h0).mono fun y hy => ?_
      refine sameValue_revenue_le hr he hy.1 fun i => ?_
      have h1 := hβ i (y 0) hy.1 (-1)
      rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
        Function.update_self, winShare_of_neg (by linarith)] at h1
      have h2 : entryCost e (-1) = 0 := by norm_num [entryCost]
      have h3 : Function.update (fun j => β j (y 0)) i (β i (y 0)) = playAt β y := by
        rw [Function.update_eq_self, hy.2]; rfl
      rw [h2, h3, zero_mul, sub_zero] at h1
      exact h1
    exact integral_mono_of_nonneg (key.mono fun y h => h.1) hint (key.mono fun y h => h.2)

/-- Only bidder 1 enters, if his value is at least `e`. -/
noncomputable def loneEntry (e : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ e ≤ x then x else -1

/-- **An equilibrium with an entry fee `e > 0`** when both bidders have the same value: one bidder
enters if the value is at least `e`, and the other one stays out. The expected revenue is
`e Prob[V ≥ e]`. If the law of `V` has no atoms, this is less than the revenue `E[V]` without a
fee. -/
theorem claim_8_4_entry_fee_equilibrium {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ v ∂μ, 0 ≤ v) (hi : Integrable (fun v => v) μ) {e : ℝ} (he : 0 < e) :
    (sameValueAuction μ 0 e).IsBNEOn (fun _ => Set.Ici 0) (loneEntry e) ∧
      ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt (loneEntry e) y)
        ∂(sameValue μ).prior = e * μ.real (Set.Ici e) ∧
      (NullSingletonClass μ → e * μ.real (Set.Ici e) < ∫ v, v ∂μ) := by
  have hcost : ∀ b, 0 ≤ entryCost e b := fun b => by
    unfold entryCost; split_ifs; exacts [le_rfl, he.le]
  have hin : ∀ b, 0 ≤ b → entryCost e b = e := fun b hb => by
    rw [entryCost, ite_eq_right (not_lt.2 hb)]
  have hout : entryCost e (-1) = 0 := by norm_num [entryCost]
  have hind : ∫ v, (Set.Ici e).indicator (fun _ => e) v ∂μ = e * μ.real (Set.Ici e) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨fun i t ht b => ?_, ?_, fun hna => ?_⟩
  · have ht0 : 0 ≤ t := ht
    rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
      withEntryFee_payoff]
    simp only [sub_zero, Function.update_self]
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · -- the rival stays out
      have hr : ∀ b, Function.update (fun j => loneEntry e j t) 0 b (Fin.rev 0) = -1 := fun b => by
        rw [Function.update_of_ne (by decide)]
        exact ite_eq_right fun h => absurd h.1 (by decide)
      rw [hr, hr, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), sub_zero]
      have hdev : winShare b (-1) * t - entryCost e b ≤ max (t - e) 0 := by
        rcases lt_or_ge b 0 with hb | hb
        · rw [winShare_of_neg hb, zero_mul]
          exact (sub_nonpos.2 (hcost b)).trans (le_max_right _ _)
        · rw [winShare_of_lt hb (by linarith), one_mul, hin b hb]
          exact le_max_left _ _
      refine hdev.trans ?_
      by_cases hte : e ≤ t
      · have e1 : loneEntry e 0 t = t := ite_eq_left ⟨rfl, hte⟩
        rw [e1, winShare_of_lt ht0 (by linarith), hin t ht0, one_mul]
        exact max_le le_rfl (sub_nonneg.2 hte)
      · have e1 : loneEntry e 0 t = -1 := ite_eq_right fun h => hte h.2
        rw [e1, winShare_of_neg (by norm_num), hout, zero_mul, sub_zero]
        exact max_le (by linarith) le_rfl
    · have e1 : loneEntry e 1 t = -1 := ite_eq_right fun h => absurd h.1 (by decide)
      have hr : ∀ b, Function.update (fun j => loneEntry e j t) 1 b (Fin.rev 1) =
          loneEntry e 0 t := fun b => by
        rw [Function.update_of_ne (by decide)]; rfl
      rw [hr, hr, e1, winShare_of_neg (by norm_num : (-1 : ℝ) < 0), hout, zero_mul, sub_zero]
      rcases lt_or_ge b 0 with hb | hb
      · rw [winShare_of_neg hb, zero_mul]; exact sub_nonpos.2 (hcost b)
      · obtain ⟨w0, w1⟩ := winShare_mem b (loneEntry e 0 t)
        rw [hin b hb]
        by_cases hte : e ≤ t
        · have e2 : loneEntry e 0 t = t := ite_eq_left ⟨rfl, hte⟩
          rw [e2, max_eq_right ht0, sub_self, mul_zero]
          linarith
        · have h1 : t - max 0 (loneEntry e 0 t) ≤ e := by
            linarith [le_max_left 0 (loneEntry e 0 t)]
          nlinarith
  · rw [← hind]
    have hm : Measurable fun v => (Set.Ici e).indicator (fun _ => e) v :=
      measurable_const.indicator measurableSet_Ici
    rw [← integral_map (φ := fun (v : ℝ) (_ : Fin 2) => v)
      (f := fun y : Fin 2 → ℝ => (Set.Ici e).indicator (fun _ => e) (y 0))
      measurable_diagonal.aemeasurable (hm.comp (measurable_pi_apply 0)).aestronglyMeasurable]
    refine integral_congr_ae ((ae_sameValue h0).mono fun y hy => ?_)
    simp only [Format.revenueAt, withEntryFee_payment, secondPrice_two_payment, Fin.sum_univ_two,
      sub_zero, playAt]
    rw [hy.2]
    change winShare (loneEntry e 0 (y 0)) (loneEntry e 1 (y 0)) *
        max 0 (loneEntry e 1 (y 0)) + entryCost e (loneEntry e 0 (y 0)) +
      (winShare (loneEntry e 1 (y 0)) (loneEntry e 0 (y 0)) *
        max 0 (loneEntry e 0 (y 0)) + entryCost e (loneEntry e 1 (y 0))) = _
    have e1 : loneEntry e 1 (y 0) = -1 := ite_eq_right fun h => absurd h.1 (by decide)
    rw [e1, hout, winShare_of_neg (by norm_num : (-1 : ℝ) < 0),
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
    by_cases hte : e ≤ y 0
    · have e2 : loneEntry e 0 (y 0) = y 0 := ite_eq_left ⟨rfl, hte⟩
      rw [e2, hin _ hy.1, Set.indicator_of_mem (show y 0 ∈ Set.Ici e from hte)]
      ring
    · have e2 : loneEntry e 0 (y 0) = -1 := ite_eq_right fun h => hte h.2
      rw [e2, hout, Set.indicator_of_notMem (show y 0 ∉ Set.Ici e from hte)]
      ring
  · rw [← hind, ← sub_pos, ← integral_sub hi ((integrable_const e).indicator measurableSet_Ici)]
    refine integral_pos_of_ae_pos (hi.sub ((integrable_const e).indicator measurableSet_Ici)) ?_
    filter_upwards [h0, compl_mem_ae_iff.2 (measure_singleton (μ := μ) 0),
      compl_mem_ae_iff.2 (measure_singleton (μ := μ) e)] with v hv hv0 hve
    have h1 : 0 < v := lt_of_le_of_ne hv fun h => hv0 h.symm
    by_cases h : e ≤ v
    · rw [Set.indicator_of_mem (show v ∈ Set.Ici e from h)]
      exact sub_pos.2 (lt_of_le_of_ne h fun h => hve h.symm)
    · rw [Set.indicator_of_notMem (show v ∉ Set.Ici e from h), sub_zero]
      exact h1

/-! ### Example 8.5 with an entry fee -/

/-- The second-price auction of Example 8.5 with the entry fee `e`. -/
noncomputable def exclusionFeeAuction (e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction ((secondPrice (Fin 2) 0).withEntryFee e) exclusionPair fun p => p.1

/-- **Who enters**: if the rival bids his value whenever he enters, then a bidder with a value
`x ≥ 9 e` in Example 8.5 gains by entering, whoever else enters. -/
theorem small_fee_entry {e x : ℝ} (he : 0 < e) (hx : 9 * e ≤ x) (hx1 : x < 1)
    {β : Fin 2 → ℝ → ℝ} (hm : ∀ i, Measurable (β i)) (hβ : ∀ i s, β i s = s ∨ β i s < 0)
    (i : Fin 2) : 0 < (exclusionFeeAuction e).interim β i x x := by
  have hx0 : 0 < x := by linarith
  have ht : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
  have h1x : 0 < 1 - x := by linarith
  have hmarg := example_8_5_marginal ht
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  have e1 : (exclusionFeeAuction e).interim β i x x =
      ∫ s, (grossProfit x x (β i.rev s) - e) * (exclusionDens (x, s) / (2 * (1 - x))) := by
    rw [← hmarg]
    refine (pairAuction_post _ exclusionPair _ i (by rw [hmarg]; linarith) _).trans
      (integral_congr_ae (.of_forall fun s => ?_))
    simp only
    congr 1
    change ((secondPrice (Fin 2) 0).withEntryFee e).payoff _ i _ = _
    rw [withEntryFee_payoff]
    simp only [Function.update_self, Function.update_of_ne hne, playAt, sub_zero, grossProfit,
      entryCost, not_lt.2 hx0.le, ↓reduceIte]
  have hd := integrable_exclusion_slice x
  have hI : ∀ g : ℝ → ℝ, Measurable g → (∀ s, |g s| ≤ 2 * x) →
      Integrable fun s => g s * exclusionDens (x, s) := fun g hg hb =>
    hd.bdd_mul hg.aestronglyMeasurable (.of_forall hb)
  have hgb : ∀ c, |grossProfit x x c| ≤ 2 * x := fun c => by
    refine (abs_grossProfit_le x x c).trans ?_
    rw [abs_of_pos hx0]; linarith
  have i1 := hI (fun s => grossProfit x x (β i.rev s))
    ((measurable_grossProfit x x).comp (hm _)) fun s => hgb _
  have i2 := hI (fun s => grossProfit x x s) (measurable_grossProfit x x) hgb
  have e2 : ∫ s, grossProfit x x s * exclusionDens (x, s) = 2 / 9 * x * (1 - x ^ 3) := by
    rw [integral_exclusion_slice x fun s => grossProfit x x s,
      integral_two_quartics hx0.le hx1.le 0 (x * lowFactor x) (-lowFactor x) 0 0 0 0 0 0 0
        (fun s h0 hs => ?_) fun s hs _ => ?_]
    · unfold lowFactor; field_simp; ring
    · rw [exclusionDens_low ht h0 hs, grossProfit, winShare_of_lt hx0.le hs, max_eq_right h0.le]
      ring
    · rw [grossProfit, winShare_of_gt hs]; ring
  have h3 : ∫ s, grossProfit x x s * exclusionDens (x, s) ≤
      ∫ s, grossProfit x x (β i.rev s) * exclusionDens (x, s) := by
    refine integral_mono i2 i1 fun s => ?_
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (exclusionDens_nonneg _)
      rcases hβ i.rev s with h | h
      · rw [h]
      · refine (grossProfit_bounds hx0.le x s).2.trans (le_of_eq ?_)
        rw [grossProfit, winShare_of_lt hx0.le (by linarith), max_eq_left h.le]; ring
    · simp only [exclusionDens_eq_zero (Or.inr hs), mul_zero, le_refl]
  have e3 : ∫ s, (grossProfit x x (β i.rev s) - e) * (exclusionDens (x, s) / (2 * (1 - x))) =
      ((∫ s, grossProfit x x (β i.rev s) * exclusionDens (x, s)) - e * (2 * (1 - x))) /
        (2 * (1 - x)) := by
    rw [← hmarg, ← integral_const_mul, ← integral_sub i1 (hd.const_mul e), ← integral_div]
    refine integral_congr_ae (.of_forall fun s => ?_)
    ring
  rw [e1, e3]
  refine div_pos ?_ (by linarith)
  rw [e2] at h3
  have h4 : e * (2 * (1 - x)) < 2 / 9 * x * (1 - x ^ 3) := by
    have h5 : e * (2 * (1 - x)) ≤ x / 9 * (2 * (1 - x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : 2 / 9 * x * (1 - x ^ 3) = x / 9 * (2 * (1 - x)) * (1 + x + x ^ 2) := by ring
    have h7 : 0 < x / 9 * (2 * (1 - x)) := by positivity
    rw [h6]
    nlinarith
  linarith

/-- The probability that a value is below `t` is at most `2 t`. -/
theorem exclusion_low_probability {t : ℝ} (ht : 0 ≤ t) :
    ∫ p : ℝ × ℝ, (if p.1 < t then 1 else 0) * exclusionDens p ≤ 2 * t ∧
      ∫ p : ℝ × ℝ, (if p.2 < t then 1 else 0) * exclusionDens p ≤ 2 * t := by
  have hm : Measurable fun p : ℝ × ℝ => if p.1 < t then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      measurable_const
  have hi : Integrable fun p : ℝ × ℝ => (if p.1 < t then (1 : ℝ) else 0) * exclusionDens p :=
    integrable_exclusionDens.bdd_mul (c := 1) hm.aestronglyMeasurable (.of_forall fun p => by
      split_ifs <;> norm_num)
  have h1 : ∫ p : ℝ × ℝ, (if p.1 < t then 1 else 0) * exclusionDens p ≤ 2 * t := by
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e0 : ∀ x : ℝ, ∫ y, (if x < t then (1 : ℝ) else 0) * exclusionDens (x, y) =
        (if x < t then (1 : ℝ) else 0) *
          (Set.Ioc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) x := fun x => by
      rw [integral_const_mul, exclusion_marginal_eq]
    refine (integral_congr_ae (.of_forall e0)).trans_le ?_
    have e : ∀ x : ℝ, (if x < t then (1 : ℝ) else 0) *
        (Set.Ioc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) x ≤
          (Set.Ioc 0 t).indicator (fun _ => 2) x := fun x => by
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        split_ifs with h
        · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 t from ⟨hx.1, h.le⟩)]; linarith [hx.1]
        · rw [zero_mul]; exact Set.indicator_nonneg (fun _ _ => zero_le_two) _
      · rw [Set.indicator_of_notMem hx, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_two) _
    refine (integral_mono_of_nonneg (.of_forall fun x => ?_)
      ((integrable_indicator_iff measurableSet_Ioc).2
        (integrableOn_const (μ := volume) measure_Ioc_lt_top.ne))
      (.of_forall e)).trans (le_of_eq ?_)
    · refine mul_nonneg (by split_ifs <;> norm_num) (Set.indicator_nonneg (fun x hx => ?_) _)
      linarith [hx.2]
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
      simp [ht, mul_comm]
  refine ⟨h1, le_trans (le_of_eq ?_) h1⟩
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change _ * exclusionDens (p.2, p.1) = _ * exclusionDens (p.1, p.2)
  rw [exclusionPair.symm p.2 p.1]
  rfl

/-- Two nonnegative bids give the smaller one as revenue. -/
theorem secondPrice_revenue_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    winShare a b * max 0 b + winShare b a * max 0 a = min a b := by
  rw [max_eq_right ha, max_eq_right hb]
  rcases lt_trichotomy a b with h | h | h
  · rw [winShare_of_gt h, winShare_of_lt hb h, min_eq_left h.le]; ring
  · rw [h, winShare_self hb, min_self]; ring
  · rw [winShare_of_lt ha h, winShare_of_gt h, min_eq_right h.le]; ring

/-- **A small entry fee raises the revenue in Example 8.5**, in contrast to the text (Krishna,
p. 124: "a similar conclusion holds"). Let `0 < e < 1/198`. Suppose that the bidders bid their
values when they enter, and that those with values of at least `9 e` enter, which they do in every
equilibrium by `small_fee_entry`. Whoever else enters, the expected revenue exceeds the revenue
`4/15` without an entry fee, which is the highest revenue for any reserve price (`example_8_5`). -/
theorem claim_8_4_small_fee {e : ℝ} (he : 0 < e) (he1 : e < 1 / 198) {β : Fin 2 → ℝ → ℝ}
    (hm : ∀ i, Measurable (β i)) (hβ : ∀ i s, β i s = s ∨ β i s < 0)
    (hin : ∀ i, ∀ s ∈ Set.Ico (9 * e) 1, β i s = s) :
    4 / 15 < ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt β y)
      ∂(exclusionFeeAuction e).prior := by
  -- the revenue as a function of the values
  set R : ℝ × ℝ → ℝ := fun p => winShare (β 0 p.1) (β 1 p.2) * max 0 (β 1 p.2) +
    entryCost e (β 0 p.1) + (winShare (β 1 p.2) (β 0 p.1) * max 0 (β 0 p.1) +
      entryCost e (β 1 p.2)) with hR
  set R₀ : ℝ × ℝ → ℝ := fun p => winShare p.1 p.2 * max 0 p.2 + winShare p.2 p.1 * max 0 p.1
    with hR₀
  have e1 : ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt β y)
      ∂(exclusionFeeAuction e).prior = ∫ p, R p * exclusionDens p := by
    rw [← pairAuction_prior ((secondPrice (Fin 2) 0).withEntryFee e) exclusionPair
      (fun p => p.1) R]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Format.revenueAt, withEntryFee_payment, secondPrice_two_payment,
      Fin.sum_univ_two, sub_zero, playAt]
    rfl
  have e2 : ∫ p, R₀ p * exclusionDens p = 4 / 15 := by
    rw [← example_8_5.2.1, ← pairAuction_prior (secondPrice (Fin 2) 0) exclusionPair
      (fun p => p.1) R₀]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Format.revenueAt, secondPrice_two_payment, Fin.sum_univ_two, sub_zero]
    rfl
  have i0 : Integrable fun p => R₀ p * exclusionDens p := by
    by_contra hc
    rw [integral_undef hc] at e2
    norm_num at e2
  have hwm : Measurable fun q : ℝ × ℝ => winShare q.1 q.2 := by
    unfold winShare
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
          measurable_const))
  have b0 : Measurable fun p : ℝ × ℝ => β 0 p.1 := (hm 0).comp measurable_fst
  have b1 : Measurable fun p : ℝ × ℝ => β 1 p.2 := (hm 1).comp measurable_snd
  have hRm : Measurable R :=
    (((hwm.comp (b0.prodMk b1)).mul (measurable_const.max b1)).add
      ((measurable_entryCost e).comp b0)).add
      (((hwm.comp (b1.prodMk b0)).mul (measurable_const.max b0)).add
        ((measurable_entryCost e).comp b1))
  have hcost : ∀ b, 0 ≤ entryCost e b ∧ entryCost e b ≤ e := fun b => by
    unfold entryCost; split_ifs <;> constructor <;> linarith
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    have h1 := (hcost (β 0 p.1)).1
    have h2 := (hcost (β 1 p.2)).1
    have h3 := mul_nonneg (winShare_mem (β 0 p.1) (β 1 p.2)).1 (le_max_left 0 (β 1 p.2))
    have h4 := mul_nonneg (winShare_mem (β 1 p.2) (β 0 p.1)).1 (le_max_left 0 (β 0 p.1))
    simp only [hR]
    linarith
  have hmax : ∀ i, ∀ s ∈ Set.Ioc (0 : ℝ) 1, max 0 (β i s) ≤ 1 := fun i s hs => by
    rcases hβ i s with h | h
    · rw [h]; exact max_le zero_le_one hs.2
    · rw [max_eq_left h.le]; exact zero_le_one
  have i1 : Integrable fun p => R p * exclusionDens p := by
    refine (integrable_exclusionDens.const_mul (2 + 2 * e)).mono'
      (hRm.mul measurable_exclusionDens).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hR0 p) (exclusionDens_nonneg p))]
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (exclusionDens_nonneg p)
      have h1 := (hcost (β 0 p.1)).2
      have h2 := (hcost (β 1 p.2)).2
      have h3 := mul_le_mul (winShare_mem (β 0 p.1) (β 1 p.2)).2 (hmax 1 p.2 hp.2)
        (le_max_left _ _) zero_le_one
      have h4 := mul_le_mul (winShare_mem (β 1 p.2) (β 0 p.1)).2 (hmax 0 p.1 hp.1)
        (le_max_left _ _) zero_le_one
      simp only [hR]
      linarith
    · have h0 : exclusionDens p = 0 := exclusionDens_eq_zero (a := p.1) (b := p.2)
        (not_and_or.1 hp)
      rw [h0, mul_zero, mul_zero]
  -- the comparison for given values
  have hlow : ∀ q : ℝ × ℝ → Prop, ∀ hq : DecidablePred q, MeasurableSet {p | q p} →
      Integrable fun p : ℝ × ℝ => (if q p then (1 : ℝ) else 0) * exclusionDens p :=
    fun q hq hqm => integrable_exclusionDens.bdd_mul (c := 1)
      (Measurable.ite hqm measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun p => by split_ifs <;> norm_num)
  have j1 := hlow (fun p => p.1 < 9 * e) inferInstance
    (measurableSet_lt measurable_fst measurable_const)
  have j2 := hlow (fun p => p.2 < 9 * e) inferInstance
    (measurableSet_lt measurable_snd measurable_const)
  have hpt : ∀ p : ℝ × ℝ, R₀ p * exclusionDens p + 2 * e * exclusionDens p -
      (11 * e * ((if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p)) ≤ R p * exclusionDens p := by
    intro p
    have hd := exclusionDens_nonneg p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1
    · have hmin : R₀ p = min p.1 p.2 := secondPrice_revenue_pair hp.1.1.le hp.2.1.le
      by_cases h1 : p.1 < 9 * e
      · have h3 : R₀ p + 2 * e - (11 * e + 11 * e * (if p.2 < 9 * e then 1 else 0)) ≤ R p := by
          have h4 := min_le_left p.1 p.2
          have h5 := hR0 p
          have h6 : 0 ≤ 11 * e * (if p.2 < 9 * e then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num [he.le]
          rw [hmin]; linarith
        have := mul_le_mul_of_nonneg_right h3 hd
        simp only [h1, ↓reduceIte]
        linarith
      · by_cases h2 : p.2 < 9 * e
        · have h3 : R₀ p + 2 * e - 11 * e ≤ R p := by
            have h4 := min_le_right p.1 p.2
            have h5 := hR0 p
            rw [hmin]; linarith
          have := mul_le_mul_of_nonneg_right h3 hd
          simp only [h1, h2, ↓reduceIte]
          linarith
        · by_cases hone : p.1 = 1 ∨ p.2 = 1
          · have h0 : exclusionDens p = 0 := by
              have h3 : max p.1 p.2 = 1 := by
                rcases hone with h | h
                · rw [h]; exact max_eq_left hp.2.2
                · rw [h]; exact max_eq_right hp.1.2
              rw [exclusionDens, Set.indicator_of_mem (show p ∈ halfOpenSquare from hp), h3]
              norm_num
            simp only [h0, mul_zero, add_zero, sub_zero, le_refl]
          · push Not at hone
            have h3 := hin 0 p.1 ⟨not_lt.1 h1, lt_of_le_of_ne hp.1.2 hone.1⟩
            have h4 := hin 1 p.2 ⟨not_lt.1 h2, lt_of_le_of_ne hp.2.2 hone.2⟩
            have h5 : R p = R₀ p + 2 * e := by
              simp only [hR, hR₀, h3, h4, entryCost, not_lt.2 hp.1.1.le, not_lt.2 hp.2.1.le,
                ↓reduceIte]
              ring
            simp only [h1, h2, ↓reduceIte, h5]
            linarith
    · have h0 : exclusionDens p = 0 := exclusionDens_eq_zero (a := p.1) (b := p.2)
        (not_and_or.1 hp)
      simp only [h0, mul_zero, add_zero, sub_zero, le_refl]
  have hle := integral_mono ((i0.add (integrable_exclusionDens.const_mul (2 * e))).sub
    ((j1.const_mul (11 * e)).add (j2.const_mul (11 * e)))) i1 hpt
  have h1 : ∫ p, exclusionDens p = 1 := exclusionPair.one
  obtain ⟨l1, l2⟩ := exclusion_low_probability (t := 9 * e) (by linarith)
  have hsplit : ∫ p : ℝ × ℝ, (R₀ p * exclusionDens p + 2 * e * exclusionDens p -
      (11 * e * ((if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p))) =
      4 / 15 + 2 * e - (11 * e * (∫ p : ℝ × ℝ, (if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ∫ p : ℝ × ℝ, (if p.2 < 9 * e then 1 else 0) * exclusionDens p) := by
    have k1 : Integrable fun p => R₀ p * exclusionDens p + 2 * e * exclusionDens p :=
      i0.add (integrable_exclusionDens.const_mul (2 * e))
    have k2 : Integrable fun p : ℝ × ℝ => 11 * e * ((if p.1 < 9 * e then 1 else 0) *
        exclusionDens p) + 11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p) :=
      (j1.const_mul (11 * e)).add (j2.const_mul (11 * e))
    rw [integral_sub k1 k2,
      integral_add i0 (integrable_exclusionDens.const_mul (2 * e)),
      integral_add (j1.const_mul (11 * e)) (j2.const_mul (11 * e)), integral_const_mul,
      integral_const_mul, integral_const_mul, e2, h1, mul_one]
  rw [e1]
  refine lt_of_lt_of_le ?_ hle
  refine lt_of_lt_of_eq ?_ hsplit.symm
  have m1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 11 * e)
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith : 0 ≤ 11 * e)
  nlinarith

end Krishna.Asymmetries
