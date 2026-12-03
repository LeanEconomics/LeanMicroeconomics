/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.QuantityContinuity

/-!
# Regional normal and inferior consumer-surplus bounds

Kreps I, Proposition 12.15 and Figure 12.3, pp. 302–303. Singleton quantities are
required only for the good under discussion and only on the relevant price/income/
utility region. The proof derives Marshallian integrability from projected demand
continuity. It handles a price rise, price fall, equal prices and income zero.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- Antitone utility and normal target dependence bracket the signed Marshallian integral
between the two endpoint-utility integrals, for either direction of the price change. -/
theorem integral_target_comparison (V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (d : ℝ → ℝ)
    (a b : ℝ) (hV : AntitoneOn V (Set.uIcc a b))
    (hH : ∀ t ∈ Set.uIcc a b, MonotoneOn (H t) (Set.uIcc (V a) (V b)))
    (hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t))
    (hid : IntervalIntegrable d volume b a)
    (hio : IntervalIntegrable (fun t => H t (V a)) volume b a)
    (hin : IntervalIntegrable (fun t => H t (V b)) volume b a) :
    (∫ t in b..a, d t) ≤ (∫ t in b..a, H t (V b)) ∧
      (∫ t in b..a, H t (V a)) ≤ (∫ t in b..a, d t) := by
  rcases le_total b a with hba | hab
  · have hs : Set.Icc b a = Set.uIcc a b := (Set.uIcc_of_ge hba).symm
    constructor
    · apply intervalIntegral.integral_mono_on hba hid hin
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' (hV.mapsTo_uIcc ht') Set.right_mem_uIcc
        (hV Set.right_mem_uIcc ht' ht.1)
    · apply intervalIntegral.integral_mono_on hba hio hid
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' Set.left_mem_uIcc (hV.mapsTo_uIcc ht')
        (hV ht' Set.left_mem_uIcc ht.2)
  · have hs : Set.Icc a b = Set.uIcc a b := (Set.uIcc_of_le hab).symm
    have hnd : (∫ t in a..b, H t (V b)) ≤ ∫ t in a..b, d t := by
      apply intervalIntegral.integral_mono_on hab hin.symm hid.symm
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' Set.right_mem_uIcc (hV.mapsTo_uIcc ht')
        (hV ht' Set.right_mem_uIcc ht.2)
    have hdo : (∫ t in a..b, d t) ≤ ∫ t in a..b, H t (V a) := by
      apply intervalIntegral.integral_mono_on hab hid.symm hio.symm
      intro t ht
      have ht' := hs ▸ ht
      rw [hd t ht']
      exact hH t ht' (hV.mapsTo_uIcc ht') Set.left_mem_uIcc
        (hV Set.left_mem_uIcc ht' ht.1)
    rw [intervalIntegral.integral_symm a b (f := d),
      intervalIntegral.integral_symm a b (f := fun t => H t (V b)),
      intervalIntegral.integral_symm a b (f := fun t => H t (V a))]
    exact ⟨neg_le_neg hnd, neg_le_neg hdo⟩

/-- Inferior target dependence reverses both signed integral inequalities. -/
theorem integral_target_comparison_inferior (V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (d : ℝ → ℝ)
    (a b : ℝ) (hV : AntitoneOn V (Set.uIcc a b))
    (hH : ∀ t ∈ Set.uIcc a b, AntitoneOn (H t) (Set.uIcc (V a) (V b)))
    (hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t))
    (hid : IntervalIntegrable d volume b a)
    (hio : IntervalIntegrable (fun t => H t (V a)) volume b a)
    (hin : IntervalIntegrable (fun t => H t (V b)) volume b a) :
    (∫ t in b..a, H t (V b)) ≤ (∫ t in b..a, d t) ∧
      (∫ t in b..a, d t) ≤ (∫ t in b..a, H t (V a)) := by
  have hm : ∀ t ∈ Set.uIcc a b, MonotoneOn (fun v => -H t v) (Set.uIcc (V a) (V b)) :=
    fun t ht _ hv _ hw hvw => neg_le_neg (hH t ht hv hw hvw)
  have he := integral_target_comparison V (fun t v => -H t v) (fun t => -d t) a b hV hm
    (fun t ht => congrArg Neg.neg (hd t ht)) hid.neg hio.neg hin.neg
  simpa only [intervalIntegral.integral_neg, neg_le_neg_iff] using he

/-- **Figure 12.3:** when price rises, normal demand lies between compensated demand
at new and old utility. The same regional singleton convention as Proposition 12.15 applies. -/
theorem figure_12_3_integrand_order {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : 0 ≤ y)
    (d : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, MarshallianGood u i (PriceLine p i t) y = {d t})
    (hh : ∀ t ∈ Set.Icc a b, ∀ v ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y) (indirectUtility u (PriceLine p i b) y),
      HicksianGood u p i v t = {H t v})
    (hm : ∀ t ∈ Set.Icc a b, MonotoneOn (H t)
      (Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y))) :
    ∀ t ∈ Set.Icc a b,
      H t (indirectUtility u (PriceLine p i b) y) ≤ d t ∧
        d t ≤ H t (indirectUtility u (PriceLine p i a) y) := by
  let V := fun t => indirectUtility u (PriceLine p i t) y
  have hV := indirectUtility_priceLine_antitone hu hp i hy
  intro t ht
  have hta : 0 < t := ha.trans_le ht.1
  have hb : 0 < b := ha.trans_le hab
  have hba : V b ≤ V a := hV ha hb hab
  have hbt : V b ≤ V t := hV hta hb ht.2
  have hta' : V t ≤ V a := hV ha hta ht.1
  have hvt : V t ∈ Set.uIcc (V a) (V b) := by
    rw [Set.uIcc_of_ge hba]
    exact ⟨hbt, hta'⟩
  have he : d t = H t (V t) := by
    have hmem : d t ∈ MarshallianGood u i (PriceLine p i t) y := by rw [hd t ht]; rfl
    rw [marshallianGood_eq_hicksianQuantity hu hl i (priceLine_positive hp i hta) hy] at hmem
    change d t ∈ HicksianGood u p i (V t) t at hmem
    rw [hh t ht _ hvt] at hmem
    exact hmem
  rw [he]
  exact ⟨hm t ht Set.right_mem_uIcc hvt hbt, hm t ht hvt Set.left_mem_uIcc hta'⟩

/-- **Proposition 12.15:** regional normality gives `EV ≥ ΔCS ≥ CV`; regional inferiority
gives `EV ≤ ΔCS ≤ CV`. All integrability is derived from primitive consumer hypotheses and
the book's projected-singleton convention; no full-bundle uniqueness is required. -/
theorem proposition_12_15 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (d : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hds : ∀ t ∈ Set.uIcc a b, MarshallianGood u i (PriceLine p i t) y = {d t})
    (hhs : ∀ t ∈ Set.uIcc a b, ∀ v ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y) (indirectUtility u (PriceLine p i b) y),
      HicksianGood u p i v t = {H t v}) :
    (HicksNormalGoodOn u i (PriceLine p i '' Set.uIcc a b)
        (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
          (indirectUtility u (PriceLine p i b) y)) →
      ConsumerSurplusChange d a b ≤
          EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y ≤
          ConsumerSurplusChange d a b) ∧
    (HicksInferiorGoodOn u i (PriceLine p i '' Set.uIcc a b)
        (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
          (indirectUtility u (PriceLine p i b) y)) →
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ≤
          ConsumerSurplusChange d a b ∧
        ConsumerSurplusChange d a b ≤
          CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y) := by
  let V := fun t => indirectUtility u (PriceLine p i t) y
  have htpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun _ ht => (lt_min ha hb).trans_le ht.1
  have hV : AntitoneOn V (Set.uIcc a b) :=
    (indirectUtility_priceLine_antitone hu hp i hy).mono (fun t ht => htpos t ht)
  have hHmem : ∀ t ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc (V a) (V b),
      H t v ∈ HicksianGood u p i v t := by
    intro t ht v hv
    rw [hhs t ht v hv]
    rfl
  have hd : ∀ t ∈ Set.uIcc a b, d t = H t (V t) := by
    intro t ht
    have hdmem : d t ∈ MarshallianGood u i (PriceLine p i t) y := by rw [hds t ht]; rfl
    rw [marshallianGood_eq_hicksianQuantity hu hl i (priceLine_positive hp i (htpos t ht)) hy]
      at hdmem
    change d t ∈ HicksianGood u p i (V t) t at hdmem
    rw [hhs t ht _ (hV.mapsTo_uIcc ht)] at hdmem
    exact hdmem
  have hn : ∀ t ∈ Set.uIcc b a, H t (V b) ∈ HicksianGood u p i (V b) t := by
    intro t ht
    exact hHmem t (by rwa [Set.uIcc_comm]) _ Set.right_mem_uIcc
  have ho : ∀ t ∈ Set.uIcc b a, H t (V a) ∈ HicksianGood u p i (V a) t := by
    intro t ht
    exact hHmem t (by rwa [Set.uIcc_comm]) _ Set.left_mem_uIcc
  have hid : IntervalIntegrable d volume b a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_comm]
    exact marshallian_quantity_continuousOn hu hp i ha hb hy d hds
  have hio := (hicksian_integral_on_interval u hp i _ _ hb ha ho).1
  have hin := (hicksian_integral_on_interval u hp i _ _ hb ha hn).1
  obtain ⟨he, hc⟩ := corollary_12_11 hu hl hp i ha hb hy _ _ hn ho
  rw [he, hc]
  constructor
  · intro hm
    have hm' : ∀ t ∈ Set.uIcc a b, MonotoneOn (H t) (Set.uIcc (V a) (V b)) := by
      intro t ht v hv w hw hvw
      rcases hvw.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm _ ⟨t, ht, rfl⟩ v hv w hw hlt _ (hHmem t ht v hv) _ (hHmem t ht w hw)
    exact integral_target_comparison V H d a b hV hm' hd hid hio hin
  · intro hm
    have hm' : ∀ t ∈ Set.uIcc a b, AntitoneOn (H t) (Set.uIcc (V a) (V b)) := by
      intro t ht v hv w hw hvw
      rcases hvw.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm _ ⟨t, ht, rfl⟩ v hv w hw hlt _ (hHmem t ht v hv) _ (hHmem t ht w hw)
    exact integral_target_comparison_inferior V H d a b hV hm' hd hid hio hin

end Kreps.ProducerConsumerSurplus
