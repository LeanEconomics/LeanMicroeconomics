/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.FirstPriceKnockout

/-!
# The equilibrium of the first-price knockout

Krishna, *Auction Theory*, §11.2 (pp. 167-168).

* `proposition_11_3_reserve`: with a reserve price `r ∈ [0, ω)` at the main auction, the bid
  `β(x)` is a best reply for a member with value `x` among all bids, if the others follow `β`.
* `proposition_11_3`: the case `r = 0`, as a Bayesian-Nash equilibrium of the knockout.
* `claim_11_pakt_derivative`: the formulas for the expected profit on pp. 167-168.
* `claim_11_pakt_payoff`: every member gets what he gets in the first-price auction without
  collusion plus the same positive constant.
* `claim_11_pakt_efficient`: the winner has the highest value.

The text only compares the bids `β(z)`. The theorems also cover negative bids and bids that are
higher than any bid of the others. Finite means are assumed, so that the expected receipts exist.
With `r > 0` there are ties at the bid zero.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}

/-! ### The payoff at given bids -/

/-- The payoff of a member in the knockout when the highest bid of the others is `M ≥ 0`. -/
theorem pakt_cases [Nontrivial ι] {b : ι → ℝ} {i : ι} (hM : 0 ≤ highestRival b i) (v : ℝ) :
    (b i < 0 → (firstPricePakt ι).payoff b i v = highestRival b i) ∧
      (0 ≤ b i → highestRival b i < b i →
        (firstPricePakt ι).payoff b i v = v - (Fintype.card ι - 1) * b i) ∧
      (b i < highestRival b i → (firstPricePakt ι).payoff b i v = highestRival b i) := by
  rw [firstPricePakt_payoff, max_eq_right hM]
  refine ⟨fun h => ?_, fun h0 h => ?_, fun h => ?_⟩
  · rw [winProb_of_lt_reserve h]; ring
  · rw [winProb_of_forall_lt h0 ((highestRival_lt_iff b i _).1 h)]; ring
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (hj ▸ h)]; ring

/-- The bids `β(z)` for `z ∈ [r, ω]`, and the bids above all of them, are all the nonnegative
bids. -/
theorem knockoutBid_cover (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hrω : (r : EReal) < D.ω) {b : ℝ} (hb : 0 ≤ b) :
    (∃ z ∈ closedSupport D.ω, r ≤ z ∧ knockoutBid D N r z = b) ∨
      ∀ y ∈ openSupport D.ω, knockoutBid D N r y < b := by
  by_cases h : ∀ y ∈ openSupport D.ω, knockoutBid D N r y < b
  · exact Or.inr h
  · push Not at h
    obtain ⟨y, hy, hle⟩ := h
    left
    by_cases hyr : r ≤ y
    · obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hyr
        ((knockoutBid_continuousOn D hN hr).mono fun t ht => hr.trans ht.1)
        (show b ∈ Set.Icc (knockoutBid D N r r) (knockoutBid D N r y) from
          ⟨by rwa [knockoutBid_of_le D hN le_rfl], hle⟩)
      exact ⟨z, ⟨hr.trans hz.1, (EReal.coe_le_coe_iff.2 hz.2).trans hy.2.le⟩, hz.1, hzb⟩
    · refine ⟨r, ⟨hr, hrω.le⟩, le_rfl, ?_⟩
      rw [knockoutBid_of_le D hN (not_le.1 hyr).le] at hle
      rw [knockoutBid_of_le D hN le_rfl]
      exact le_antisymm hb hle

/-! ### Expected payoffs -/

/-- `B = E[β(Y_1^{(N-1)})]`, the expected receipts of a member who never wins the knockout. -/
noncomputable def knockoutReceipt (D : ValueDist) (N : ℕ) (r : ℝ) : ℝ :=
  ∫ y, knockoutBid D N r y ∂(orderStatLaw D.law (N - 1) 1)

/-- The expected payoff in the knockout of a member with the gain `v` from the object who bids as if
his value were `z`: `B + G(z) v - ∫_0^z max {y - r, 0} g(y) dy`, where `G = F^{N-1}` and `g = G'`.
-/
noncomputable def knockoutValue (D : ValueDist) (N : ℕ) (r z v : ℝ) : ℝ :=
  knockoutReceipt D N r + D.F z ^ (N - 1) * v -
    ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y

theorem knockoutBid_integrable {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (hr : 0 ≤ r) :
    Integrable (knockoutBid D N r) (highestDist D (N - 1) (by omega)).law := by
  have hm : 1 ≤ N - 1 := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine Integrable.mono' (highestDist_integrable D hD hm)
    (aemeasurable_of_monotoneOn (D := highestDist D (N - 1) hm)
      (knockoutBid_monotoneOn D (by omega) hr)).aestronglyMeasurable ?_
  filter_upwards [(highestDist D (N - 1) hm).ae_mem_openSupport] with y hy
  have hy0 : 0 < y := hy.1
  have h1 := knockoutBid_mem D (by omega : 1 ≤ N) r hy0.le
  rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
  have h2 : max (y - r) 0 ≤ y := max_le (by linarith) hy0.le
  nlinarith [h1.1, h1.2, mul_nonneg (sub_nonneg.2 hN1) h1.1]

/-- The expected payoff written with the bid: `G(z) (v - (N-1) β(z)) + ∫_{y ≥ z} β(y) dG(y)`
(Krishna, p. 167). -/
theorem knockoutValue_eq {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (hr : 0 ≤ r) {z : ℝ} (hz : z ∈ closedSupport D.ω) (v : ℝ) :
    knockoutValue D N r z v = D.F z ^ (N - 1) * (v - (N - 1) * knockoutBid D N r z) +
        ∫ y in Set.Ici z, knockoutBid D N r y ∂(highestDist D (N - 1) (by omega)).law ∧
      knockoutValue D N r z v =
        ∫ y, (if y < z then v - (N - 1) * knockoutBid D N r z else knockoutBid D N r y)
          ∂(highestDist D (N - 1) (by omega)).law ∧
      Integrable (fun y => if y < z then v - (N - 1) * knockoutBid D N r z else
        knockoutBid D N r y) (highestDist D (N - 1) (by omega)).law := by
  have hm : 1 ≤ N - 1 := by omega
  set E := highestDist D (N - 1) hm with hE
  have := E.isProbabilityMeasure_law
  have hβ : Integrable (knockoutBid D N r) E.law := knockoutBid_integrable hD hN hr
  have h1 := knockoutBid_identity D hN hr hz
  have h2 : ∫ y in Set.Iio z, knockoutBid D N r y ∂E.law =
      ∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y :=
    E.setIntegral_law_Iio _ hz.1
  have h3 := integral_add_compl (measurableSet_Iio (a := z)) hβ
  rw [Set.compl_Iio, h2] at h3
  have h4 : knockoutReceipt D N r = ∫ y, knockoutBid D N r y ∂E.law := by
    rw [knockoutReceipt, hE, highestDist_law]
  have hfst : knockoutValue D N r z v = D.F z ^ (N - 1) * (v - (N - 1) * knockoutBid D N r z) +
      ∫ y in Set.Ici z, knockoutBid D N r y ∂E.law := by
    rw [knockoutValue, h4, ← h3, ← h1]; ring
  have h5 : (fun y => if y < z then v - (N - 1) * knockoutBid D N r z else
      knockoutBid D N r y) = fun y =>
        (Set.Iio z).indicator (fun _ => v - (N - 1) * knockoutBid D N r z) y +
          (Set.Ici z).indicator (knockoutBid D N r) y := by
    funext y
    by_cases hy : y < z
    · simp [hy]
    · simp [hy, not_lt.1 hy]
  have i1 : Integrable ((Set.Iio z).indicator fun _ => v - (N - 1) * knockoutBid D N r z) E.law :=
    (integrable_const _).indicator measurableSet_Iio
  have i2 : Integrable ((Set.Ici z).indicator (knockoutBid D N r)) E.law :=
    hβ.indicator measurableSet_Ici
  refine ⟨hfst, ?_, ?_⟩
  · rw [hfst, h5, integral_add i1 i2, integral_indicator measurableSet_Iio,
      integral_indicator measurableSet_Ici, setIntegral_const, E.law_real_Iio, hE, highestDist_F,
      smul_eq_mul]
  · rw [h5]; exact i1.add i2

/-- The others' highest bid is `β(Y)`, where `Y` is their highest value. -/
theorem knockout_rival [Nontrivial ι] (D : ValueDist) (hr : 0 ≤ r) (i : ι) (b : ℝ) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), highestRival y i ∈ openSupport D.ω ∧
      highestRival (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i =
        knockoutBid D (Fintype.card ι) r (highestRival y i) := by
  have := D.isProbabilityMeasure_law
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ : ι => D.law) (j := j) D.ae_mem_openSupport
  filter_upwards [hall] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
  refine ⟨hj ▸ hy j, ?_⟩
  rw [highestRival_update]
  exact highestRival_comp (knockoutBid_monotoneOn D Fintype.card_pos hr)
    (fun j => openSupport_subset_closedSupport _ (hy j)) i

theorem measurePreserving_rival [Nontrivial ι] (D : ValueDist) (i : ι) :
    MeasurePreserving (fun y : ι → ℝ => highestRival y i) (Measure.pi fun _ : ι => D.law)
      (highestDist D (Fintype.card ι - 1)
        (by have := Fintype.one_lt_card (α := ι); omega)).law :=
  ⟨measurable_highestRival i, by rw [map_highestRival, highestDist_law]⟩

/-- Expected payoffs in the knockout exist. -/
theorem knockout_payoff_integrable [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (hr : 0 ≤ r) (i : ι) (v b : ℝ) :
    Integrable (fun y => (firstPricePakt ι).payoff (Function.update (fun j =>
      knockoutBid D (Fintype.card ι) r (y j)) i b) i v) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβm : AEMeasurable (knockoutBid D (Fintype.card ι) r) D.law :=
    aemeasurable_of_monotoneOn (knockoutBid_monotoneOn D (by omega) hr)
  have h1 := (measurePreserving_rival (ι := ι) D i).integrable_comp_of_integrable
    (knockoutBid_integrable hD hN hr)
  refine Integrable.mono' ((integrable_const |v - (Fintype.card ι - 1) * b|).add h1)
    ((firstPricePakt_isMeasurable.payoff i).comp_aemeasurable
      ((aemeasurable_bids (μ := fun _ : ι => D.law) (fun _ => hβm) i b).prodMk
        aemeasurable_const)).aestronglyMeasurable ?_
  filter_upwards [knockout_rival (ι := ι) D hr i b] with y hy
  have h2 := knockoutBid_nonneg D (Fintype.card ι) r (highestRival y i)
  rw [firstPricePakt_payoff, hy.2, max_eq_right h2, Function.update_self]
  set p := winProb 0 (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i
  have hp0 : 0 ≤ p := winProb_nonneg _ _ _
  have hp1 : p ≤ 1 := winProb_le_one _ _ _
  change |_| ≤ |_| + knockoutBid D (Fintype.card ι) r (highestRival y i)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_of_le_one_left (abs_nonneg _) hp1
  · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hp1) h2)]
    exact mul_le_of_le_one_left h2 (by linarith)

/-- The expected payoff from the bid `β(z)`, `z ∈ [r, ω]`, of a member with the gain `v ≥ 0`. It is
`knockoutValue D N r z v` for `z > r`, and at most that for `z = r`, when the bid is zero and may be
tied. -/
theorem knockout_interim [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hr : 0 ≤ r) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω) (hrz : r ≤ z) {v : ℝ} (hv : 0 ≤ v) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r z) ≤
          knockoutValue D (Fintype.card ι) r z v ∧
      (r < z ∨ v = 0 → (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r z) =
          knockoutValue D (Fintype.card ι) r z v) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN1 : 1 ≤ Fintype.card ι := by omega
  set β := knockoutBid D (Fintype.card ι) r with hβ
  obtain ⟨-, h1, h2⟩ := knockoutValue_eq hD hN hr hz v
  have hmp := measurePreserving_rival (ι := ι) D i
  have h3 := hmp.integrable_comp_of_integrable h2
  have h4 := integral_map (μ := Measure.pi fun _ : ι => D.law) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact h2.aestronglyMeasurable)
  rw [hmp.map_eq] at h4
  have hne : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), highestRival y i ≠ z := by
    have h5 := (highestDist D (Fintype.card ι - 1) (by omega)).noAtoms_law
    exact hmp.quasiMeasurePreserving.ae
      (Measure.ae_ne _ z)
  have key : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (firstPricePakt ι).payoff (Function.update (fun j => β (y j)) i (β z)) i v ≤
          (if highestRival y i < z then v - (Fintype.card ι - 1) * β z else
            β (highestRival y i)) ∧
        (r < z ∨ v = 0 → (firstPricePakt ι).payoff
          (Function.update (fun j => β (y j)) i (β z)) i v =
            if highestRival y i < z then v - (Fintype.card ι - 1) * β z else
              β (highestRival y i)) := by
    filter_upwards [knockout_rival (ι := ι) D hr i (β z), hne] with y hy hyz
    have h0 : 0 ≤ β (highestRival y i) := knockoutBid_nonneg D _ r _
    have hz0 : 0 ≤ β z := knockoutBid_nonneg D _ r _
    have hc := pakt_cases (b := Function.update (fun j => β (y j)) i (β z)) (i := i)
      (by rw [hy.2]; exact h0) v
    rw [hy.2, Function.update_self] at hc
    rcases lt_or_gt_of_ne hyz with h | h
    · simp only [h, ↓reduceIte]
      rcases hrz.eq_or_lt with e | hrz'
      · -- a bid of zero: there may be ties
        have hz' : β z = 0 := by rw [hβ, ← e]; exact knockoutBid_of_le D hN1 le_rfl
        have hY : knockoutBid D (Fintype.card ι) r (highestRival y i) = 0 :=
          knockoutBid_of_le D hN1 (by linarith)
        rw [firstPricePakt_payoff, hy.2, hY, Function.update_self, hz']
        simp only [mul_zero, sub_zero, max_self, add_zero]
        refine ⟨mul_le_of_le_one_left hv (winProb_le_one _ _ _), fun h' => ?_⟩
        rcases h' with h' | h'
        · exact absurd h' (by linarith)
        · rw [h', mul_zero]
      · have h5 := hc.2.1 hz0 (knockoutBid_strict D hN1 hr hz hrz' h)
        exact ⟨h5.le, fun _ => h5⟩
    · simp only [not_lt.2 h.le, ↓reduceIte]
      have h5 := hc.2.2 (knockoutBid_strict D hN1 hr (openSupport_subset_closedSupport _ hy.1)
        (hrz.trans_lt h) h)
      exact ⟨h5.le, fun _ => h5⟩
  rw [h1, h4]
  exact ⟨integral_mono_ae (knockout_payoff_integrable hD hr i v _) h3 (key.mono fun y hy => hy.1),
    fun h => integral_congr_ae (key.mono fun y hy => hy.2 h)⟩

/-- Among the reports `z ∈ [r, ω]` the honest one is best: the profit from the report `z` falls
short of the maximum by `∫_z^x (x - y) g(y) dy ≥ 0`. -/
theorem knockoutValue_le (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (r x z : ℝ) :
    knockoutValue D N r z (max (x - r) 0) ≤ knockoutValue D N r (max x r) (max (x - r) 0) := by
  have hm : 1 ≤ N - 1 := by omega
  have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (continuous_gain r).continuousOn
  have hg : ∀ a b, IntervalIntegrable (fun y => max (x - r) 0 * highestPDF D (N - 1) y) volume
    a b := fun a b => knockout_intervalIntegrable D hm continuousOn_const
  set a := max x r with ha
  have h1 : knockoutValue D N r a (max (x - r) 0) - knockoutValue D N r z (max (x - r) 0) =
      ∫ y in z..a, (max (x - r) 0 - max (y - r) 0) * highestPDF D (N - 1) y := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (hg z a) (hw z a), intervalIntegral.integral_const_mul,
      integral_highestPDF D hm, knockoutValue, knockoutValue,
      ← intervalIntegral.integral_add_adjacent_intervals (hw 0 z) (hw z a)]
    ring
  have h2 : 0 ≤ ∫ y in z..a, (max (x - r) 0 - max (y - r) 0) * highestPDF D (N - 1) y := by
    rcases le_total z a with h | h
    · refine intervalIntegral.integral_nonneg h fun y hy =>
        mul_nonneg (sub_nonneg.2 (max_le ?_ (le_max_right _ _))) (highestPDF_nonneg D _ y)
      rcases le_max_iff.1 hy.2 with h3 | h3
      · exact (by linarith : y - r ≤ x - r).trans (le_max_left _ _)
      · exact (by linarith : y - r ≤ 0).trans (le_max_right _ _)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg h fun y hy => ?_
      rw [← neg_mul]
      refine mul_nonneg ?_ (highestPDF_nonneg D _ y)
      have h3 : max (x - r) 0 ≤ max (y - r) 0 :=
        max_le_max (by linarith [(le_max_left x r).trans hy.1]) le_rfl
      linarith
  linarith

/-! ### Proposition 11.3 -/

/-- **Proposition 11.3** (Krishna, p. 167), extended to a reserve price `r ∈ [0, ω)` at the main
auction, as the text suggests. All `N ≥ 2` bidders are in the cartel, and the winner of the knockout
can buy the object at the price `r`, so that winning is worth `max {x - r, 0}` to him. If the others
follow `β(x) = (1/N) E[max {Y_1^{(N)} - r, 0} | Y_1^{(N)} < x]`, the bid `β(x)` maximizes the
expected payoff of a member with value `x` over all bids `b`. -/
theorem proposition_11_3_reserve [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (hr : 0 ≤ r) (hrω : (r : EReal) < D.ω) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (b : ℝ) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0) b ≤
      (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0)
          (knockoutBid D (Fintype.card ι) r x) ∧
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0)
          (knockoutBid D (Fintype.card ι) r x) =
      knockoutValue D (Fintype.card ι) r (max x r) (max (x - r) 0) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN1 : 1 ≤ Fintype.card ι := by omega
  have hrS : r ∈ closedSupport D.ω := ⟨hr, hrω.le⟩
  set v := max (x - r) 0 with hv
  have hv0 : 0 ≤ v := le_max_right _ _
  have heq : (firstPricePakt ι).interimPayoff (fun _ => D.law)
      (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r x) =
        knockoutValue D (Fintype.card ι) r (max x r) v := by
    rcases le_or_gt x r with h | h
    · rw [max_eq_right h, knockoutBid_of_le D hN1 h, ← knockoutBid_of_le D hN1 (le_refl r)]
      exact (knockout_interim hD hr i hrS le_rfl hv0).2
        (Or.inr (by rw [hv]; exact max_eq_right (by linarith)))
    · rw [max_eq_left h.le]
      exact (knockout_interim hD hr i hx h.le hv0).2 (Or.inl h)
  refine ⟨?_, heq⟩
  rw [heq]
  have hle : ∀ z, r ≤ z → knockoutValue D (Fintype.card ι) r z v ≤
      knockoutValue D (Fintype.card ι) r (max x r) v := fun z _ => knockoutValue_le D hN r x z
  rcases lt_or_ge b 0 with hb | hb
  · -- a negative bid never wins
    refine le_trans (le_of_eq ?_) ((knockout_interim hD hr i hrS le_rfl le_rfl).1.trans
      (le_trans ?_ (hle r le_rfl)))
    · refine integral_congr_ae ?_
      filter_upwards [knockout_rival (ι := ι) D hr i b, knockout_rival (ι := ι) D hr i
        (knockoutBid D (Fintype.card ι) r r)] with y hy hy'
      have h0 := knockoutBid_nonneg D (Fintype.card ι) r (highestRival y i)
      have h1 := (pakt_cases (b := Function.update (fun j =>
        knockoutBid D (Fintype.card ι) r (y j)) i b) (i := i) (by rw [hy.2]; exact h0) v).1
          (by rw [Function.update_self]; exact hb)
      have h2 := pakt_cases (b := Function.update (fun j =>
        knockoutBid D (Fintype.card ι) r (y j)) i (knockoutBid D (Fintype.card ι) r r))
          (i := i) (by rw [hy'.2]; exact h0) 0
      change (firstPricePakt ι).payoff _ i v = (firstPricePakt ι).payoff _ i 0
      rw [h1, hy.2]
      rw [hy'.2, Function.update_self, knockoutBid_of_le D hN1 (le_refl r)] at h2
      rcases h0.eq_or_lt with h3 | h3
      · rw [firstPricePakt_payoff, hy'.2, Function.update_self,
          knockoutBid_of_le D hN1 (le_refl r), ← h3]
        simp
      · rw [knockoutBid_of_le D hN1 (le_refl r)]
        exact (h2.2.2 h3).symm
    · simp only [knockoutValue, mul_zero, add_zero]
      linarith [mul_nonneg (pow_nonneg (D.F_nonneg r) (Fintype.card ι - 1)) hv0]
  rcases knockoutBid_cover D hN1 hr hrω hb with ⟨z, hz, hrz, rfl⟩ | habove
  · exact (knockout_interim hD hr i hz hrz hv0).1.trans (hle z hrz)
  · -- `b` is higher than all bids of the others
    have h1 : (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v b = v - (Fintype.card ι - 1) * b := by
      have h2 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), (firstPricePakt ι).payoff
          (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i v =
            v - (Fintype.card ι - 1) * b := by
        filter_upwards [knockout_rival (ι := ι) D hr i b] with y hy
        have h3 := (pakt_cases (b := Function.update (fun j =>
          knockoutBid D (Fintype.card ι) r (y j)) i b) (i := i)
            (by rw [hy.2]; exact knockoutBid_nonneg D _ r _) v).2.1
        rw [hy.2, Function.update_self] at h3
        exact h3 hb (habove _ hy.1)
      refine (integral_congr_ae h2).trans ?_
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    have hne := upperEnd_neBot D.ω_pos
    have hlim : Filter.Tendsto (fun z => D.F z ^ (Fintype.card ι - 1) *
        (v - (Fintype.card ι - 1) * b)) (upperEnd D.ω) (nhds (v - (Fintype.card ι - 1) * b)) := by
      simpa using (D.F_tendsto_upperEnd.pow (Fintype.card ι - 1)).mul_const
        (v - (Fintype.card ι - 1) * b)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_upperEnd hrω] with z hz
    have hzS : z ∈ openSupport D.ω := ⟨hr.trans_lt hz.1, hz.2⟩
    refine le_trans ?_ (hle z hz.1.le)
    rw [(knockoutValue_eq hD hN hr (openSupport_subset_closedSupport _ hzS) v).1]
    have h2 : 0 ≤ ∫ y in Set.Ici z, knockoutBid D (Fintype.card ι) r y
        ∂(highestDist D (Fintype.card ι - 1) (by omega)).law :=
      integral_nonneg fun y => knockoutBid_nonneg D _ r y
    have h3 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN1
    have h4 := mul_le_mul_of_nonneg_left (habove z hzS).le (sub_nonneg.2 h3)
    have h5 := mul_le_mul_of_nonneg_left
      (by linarith : v - (Fintype.card ι - 1) * b ≤
        v - (Fintype.card ι - 1) * knockoutBid D (Fintype.card ι) r z)
      (pow_nonneg (D.F_nonneg z) (Fintype.card ι - 1))
    linarith

/-- **Proposition 11.3** (Krishna, p. 167). Suppose that all `N ≥ 2` bidders, with values drawn
independently from the same distribution `F` with a finite mean, are in the cartel, and that the
reserve price is zero. The strategy

`β(x) = (1/N) E[Y_1^{(N)} | Y_1^{(N)} < x]`

is a symmetric equilibrium of the first-price knockout: `β(x)` is optimal among all bids. -/
theorem proposition_11_3 [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    (firstPricePakt ι).IsSymmetricEq D fun x => 1 / (Fintype.card ι : ℝ) *
      ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (Fintype.card ι) 1) (Set.Iio x)) := by
  have hN1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h : (fun x => 1 / (Fintype.card ι : ℝ) * ∫ y, y ∂(ProbabilityTheory.cond
      (orderStatLaw D.law (Fintype.card ι) 1) (Set.Iio x))) = knockoutBid D (Fintype.card ι) 0 :=
    funext fun x => (knockoutBid_zero D hN1 x).symm
  rw [h, Format.isSymmetricEq_iff firstPricePakt_isMeasurable
    (aemeasurable_of_monotoneOn (knockoutBid_monotoneOn D hN1 le_rfl))]
  intro i x hx b
  have h1 := (proposition_11_3_reserve (ι := ι) hD le_rfl (by simpa using D.ω_pos) i hx b).1
  rwa [sub_zero, max_eq_left hx.1] at h1

/-! ### The formulas in the proof, and the payoffs -/

/-- `∫_0^x max {y - r, 0} g(y) dy = (x - r) G(x) - ∫_r^x G(y) dy` for `x ≥ r`. -/
theorem integral_gain_highestPDF (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (hr : 0 ≤ r) {x : ℝ}
    (hx : r ≤ x) :
    ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D m y =
      (x - r) * D.F x ^ m - ∫ y in r..x, D.F y ^ m := by
  have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (continuous_gain r).continuousOn
  have hi := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (g := fun y => y) continuousOn_id
  have hc := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (g := fun _ => r) continuousOn_const
  have hF : ∀ a b, IntervalIntegrable (fun y => D.F y ^ m) volume a b := fun a b =>
    (D.F_continuous.pow m).intervalIntegrable a b
  have h1 : ∫ y in (0 : ℝ)..r, max (y - r) 0 * highestPDF D m y = 0 := by
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hr] at hy
    change max (y - r) 0 * highestPDF D m y = 0
    rw [max_eq_right (by linarith [hy.2]), zero_mul]
  have h2 : ∫ y in r..x, max (y - r) 0 * highestPDF D m y =
      ∫ y in r..x, (y * highestPDF D m y - r * highestPDF D m y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx] at hy
    rw [max_eq_left (by linarith [hy.1])]; ring
  have h3 : ∀ z, 0 ≤ z → ∫ y in (0 : ℝ)..z, y * highestPDF D m y =
      z * D.F z ^ m - ∫ y in (0 : ℝ)..z, D.F y ^ m := fun z hz => by
    have h := (highestDist D m hm).integral_id_mul_f hz
    simp only [highestDist_F] at h
    exact h
  have h4 := h3 x (hr.trans hx)
  have h5 := h3 r hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x), h5,
    ← intervalIntegral.integral_add_adjacent_intervals (hF 0 r) (hF r x)] at h4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw 0 r) (hw r x), h1, h2,
    intervalIntegral.integral_sub (hi r x) (hc r x), intervalIntegral.integral_const_mul,
    integral_highestPDF D hm]
  linarith

/-- Every member of the cartel is better off than without collusion, by the same amount
`E[β(Y_1^{(N-1)})] > 0`, at every value `x` (`r = 0`). So the first-price knockout is individually
rational for the members, in addition to being efficient and balanced. -/
theorem claim_11_pakt_payoff [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 x) =
      (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) +
        knockoutReceipt D (Fintype.card ι) 0 ∧ 0 < knockoutReceipt D (Fintype.card ι) 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : 1 ≤ Fintype.card ι - 1 := by omega
  constructor
  · have h1 := (proposition_11_3_reserve (ι := ι) hD le_rfl (by simpa using D.ω_pos) i hx 0).2
    rw [sub_zero, max_eq_left hx.1] at h1
    rw [h1, proposition_2_2_profit D i hx, knockoutValue, integral_gain_highestPDF D hm le_rfl hx.1]
    ring
  · set E := highestDist D (Fintype.card ι - 1) hm with hE
    have := E.isProbabilityMeasure_law
    have h1 : knockoutReceipt D (Fintype.card ι) 0 =
        ∫ y, knockoutBid D (Fintype.card ι) 0 y ∂E.law := by
      rw [knockoutReceipt, hE, highestDist_law]
    have h0 : 0 ≤ᵐ[E.law] knockoutBid D (Fintype.card ι) 0 :=
      Filter.Eventually.of_forall fun y => knockoutBid_nonneg D _ 0 y
    have hint : Integrable (knockoutBid D (Fintype.card ι) 0) E.law :=
      knockoutBid_integrable hD hN le_rfl
    rw [h1]
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => ?_
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1 h.symm
    have h3 : ∀ᵐ y ∂E.law, False := by
      filter_upwards [h2, E.ae_mem_openSupport] with y hy hyS
      have hy0 : 0 < y := hyS.1
      have h4 := knockoutBid_strict D (by omega : 1 ≤ Fintype.card ι) le_rfl
        (openSupport_subset_closedSupport _ hyS) hy0 hy0
      rw [knockoutBid_of_nonpos D (by omega) 0 le_rfl, hy] at h4
      exact lt_irrefl _ h4
    exact IsProbabilityMeasure.ne_zero E.law (by simpa using h3)

/-- **pp. 167-168** (Krishna), with `r = 0`: the expected profit of a member with value `x` who bids
`β(z)` is `Π(z, x) = G(z) (x - (N-1) β(z)) + ∫_z^ω β(y) g(y) dy`, and
`∂Π/∂z = (N-1) F(z)^{N-2} f(z) (x - z)`. The upper limit of the integral is printed as `1`. -/
theorem claim_11_pakt_derivative [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (i : ι) {x : ℝ} (hx : 0 ≤ x) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z) =
      D.F z ^ (Fintype.card ι - 1) *
          (x - (Fintype.card ι - 1) * knockoutBid D (Fintype.card ι) 0 z) +
        ∫ y in Set.Ici z, knockoutBid D (Fintype.card ι) 0 y *
          highestPDF D (Fintype.card ι - 1) y ∧
      HasDerivAt (fun z => (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z))
          ((Fintype.card ι - 1 : ℕ) * D.F z ^ (Fintype.card ι - 2) * D.f z * (x - z)) z := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : 1 ≤ Fintype.card ι - 1 := by omega
  have h1 : ∀ z ∈ openSupport D.ω, (firstPricePakt ι).interimPayoff (fun _ => D.law)
      (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z) =
        knockoutValue D (Fintype.card ι) 0 z x := fun z hz =>
    (knockout_interim hD le_rfl i (openSupport_subset_closedSupport _ hz) (le_of_lt hz.1) hx).2
      (Or.inl hz.1)
  constructor
  · rw [h1 z hz, (knockoutValue_eq hD hN le_rfl (openSupport_subset_closedSupport _ hz) x).1,
      (highestDist D (Fintype.card ι - 1) hm).setIntegral_law _ measurableSet_Ici]
    rfl
  · have hev : (fun z => (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z))
          =ᶠ[nhds z] fun z => knockoutValue D (Fintype.card ι) 0 z x := by
      filter_upwards [(isOpen_openSupport D.ω).mem_nhds hz] with y hy using h1 y hy
    have hc : ContinuousOn (fun y => max (y - 0) 0 * highestPDF D (Fintype.card ι - 1) y)
        (openSupport D.ω) :=
      (continuous_gain 0).continuousOn.mul (highestDist D (Fintype.card ι - 1) hm).f_cont
    have h2 := intervalIntegral.integral_hasDerivAt_right
      (knockout_intervalIntegrable (a := 0) (b := z) D hm (continuous_gain 0).continuousOn)
      (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
      (hc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
    have h3 := (((D.hasDerivAt_F hz).fun_pow (Fintype.card ι - 1)).mul_const x).const_add
      (knockoutReceipt D (Fintype.card ι) 0) |>.sub h2
    refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [sub_zero, max_eq_left (le_of_lt hz.1), highestPDF,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring

/-- **p. 168** (Krishna): the first-price knockout is an effective mechanism for eliciting the
private information: almost surely the member with the highest value wins it (`r = 0`). -/
theorem claim_11_pakt_efficient [Nontrivial ι] (D : ValueDist) :
    (firstPricePakt ι).IsEfficient (fun _ => D.law)
      fun _ => knockoutBid D (Fintype.card ι) 0 :=
  Format.isEfficient_of_strictMonoOn (fun _ hx _ hy h => knockoutBid_strict D Fintype.card_pos
    le_rfl hy (lt_of_le_of_lt hx.1 h) h) fun x _ => knockoutBid_nonneg D _ 0 x

end Krishna.BiddingRings
