/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.RegionalNormality
import ProducerConsumerSurplus.HicksianIntegrals

/-!
# No income effects and equality of the three welfare measures

Kreps I, pp. 301–302 and Problem 12.5, p. 305. No income effects means that the
projected Hicksian quantity correspondence is constant in the utility target over
the relevant region. Under the book's singleton convention this is precisely
constancy of Hicksian demand for the good. The proof also covers the explicitly
stated correspondence version, arbitrary price-change direction and zero income.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- **Problem 12.5:** projected Hicksian demand is independent of utility on the region. -/
def NoIncomeEffectsOn (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    (P : Set (Fin k → ℝ)) (V : (Fin k → ℝ) → Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ v ∈ V p, ∀ v' ∈ V p,
    HicksianQuantity u i p v = HicksianQuantity u i p v'

/-- Under no income effects, Marshallian demand equals Hicksian demand at every target
in the region containing the achieved utility. This includes income zero. -/
theorem noIncomeEffects_marshallian_eq {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {P : Set (Fin k → ℝ)} {V : (Fin k → ℝ) → Set ℝ} (hn : NoIncomeEffectsOn u i P V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (hpP : p ∈ P) {y v : ℝ} (hy : 0 ≤ y)
    (hv : v ∈ V p) (hyV : indirectUtility u p y ∈ V p) :
    MarshallianGood u i p y = HicksianQuantity u i p v :=
  (marshallianGood_eq_hicksianQuantity hu hl i hp hy).trans (hn p hpP _ hyV v hv)

/-- Increasing the own-price coordinate increases the full vector in product order. -/
theorem priceLine_mono (p : Fin k → ℝ) (i : Fin k) : Monotone (PriceLine p i) := by
  intro a b hab j
  by_cases hj : j = i
  · simpa [PriceLine, hj] using hab
  · simp [PriceLine, hj]

/-- At fixed nonnegative income, indirect utility is antitone in a positive own-price. -/
theorem indirectUtility_priceLine_antitone {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y : ℝ} (hy : 0 ≤ y) :
    AntitoneOn (fun t => indirectUtility u (PriceLine p i t) y) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact proposition_3_D_3_ii_prices hu (priceLine_positive hp i ha)
    (priceLine_positive hp i hb) (priceLine_mono p i hab) hy

/-- Intermediate own-prices give utility between the old and new levels, regardless
of the direction of the price change. -/
theorem indirectUtility_between_endpoint_utilities {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y a b t : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.uIcc a b) :
    indirectUtility u (PriceLine p i t) y ∈
      Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) :=
    fun _ h => (lt_min ha hb).trans_le h.1
  exact ((indirectUtility_priceLine_antitone hu hp i hy).mono hsub).mapsTo_uIcc ht

/-- **Problem 12.5:** on precisely the traversed price and utility region, no income
effects imply `ΔCS = EV = CV`. Integrability is derived, not assumed. The demand
selection may be arbitrary; single-valued demand is a special case. -/
theorem problem_12_5 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (hn : NoIncomeEffectsOn u i (PriceLine p i '' Set.uIcc a b)
      (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y)))
    (d : ℝ → ℝ) (hd : ∀ t ∈ Set.uIcc a b, d t ∈ MarshallianGood u i (PriceLine p i t) y) :
    IntervalIntegrable d volume b a ∧
      ConsumerSurplusChange d a b =
        EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y =
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y := by
  have hmatch : ∀ v ∈ Set.uIcc (indirectUtility u (PriceLine p i a) y)
      (indirectUtility u (PriceLine p i b) y), ∀ t ∈ Set.uIcc b a,
      d t ∈ HicksianGood u p i v t := by
    intro v hv t ht
    have ht' : t ∈ Set.uIcc a b := by rwa [Set.uIcc_comm]
    have ht0 : 0 < t := (lt_min ha hb).trans_le ht'.1
    have he := noIncomeEffects_marshallian_eq hu hl i hn
      (priceLine_positive hp i ht0) ⟨t, ht', rfl⟩ hy hv
      (indirectUtility_between_endpoint_utilities hu hp i hy ha hb ht')
    change d t ∈ HicksianQuantity u i (PriceLine p i t) v
    rw [← he]
    exact hd t ht'
  have hn' := hmatch _ Set.right_mem_uIcc
  have ho' := hmatch _ Set.left_mem_uIcc
  obtain ⟨he, hc⟩ := corollary_12_11 hu hl hp i ha hb hy d d hn' ho'
  exact ⟨(hicksian_integral_on_interval u hp i _ d hb ha ho').1, he.symm, he.trans hc.symm⟩

/-- Continuous utility supplies an actual Marshallian quantity selection at every positive
own-price, including income zero; no singleton hypothesis is required for existence. -/
theorem exists_marshallianGood_selection {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {y : ℝ} (hy : 0 ≤ y) :
    ∃ d : ℝ → ℝ, ∀ t, 0 < t → d t ∈ MarshallianGood u i (PriceLine p i t) y := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ MarshallianGood u i (PriceLine p i t) y := by
    intro t ht
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu (priceLine_positive hp i ht) hy
    exact ⟨x i, x, hx, rfl⟩
  let d : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  refine ⟨d, ?_⟩
  intro t ht
  simpa [d, ht] using (he t ht).choose_spec

/-- **Problem 12.5, primitive-assumption existence:** a demand selection and all three
coincident welfare measures exist under the regional no-income-effect condition. -/
theorem problem_12_5_exists {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (i : Fin k) {a b y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (hn : NoIncomeEffectsOn u i (PriceLine p i '' Set.uIcc a b)
      (fun _ => Set.uIcc (indirectUtility u (PriceLine p i a) y)
        (indirectUtility u (PriceLine p i b) y))) :
    ∃ d : ℝ → ℝ, (∀ t, 0 < t → d t ∈ MarshallianGood u i (PriceLine p i t) y) ∧
      IntervalIntegrable d volume b a ∧
      ConsumerSurplusChange d a b =
        EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y ∧
      EquivalentVariation u (PriceLine p i a) (PriceLine p i b) y =
        CompensatingVariation u (PriceLine p i a) (PriceLine p i b) y := by
  obtain ⟨d, hd⟩ := exists_marshallianGood_selection hu hp i hy
  exact ⟨d, hd, problem_12_5 hu hl hp i ha hb hy hn d
    (fun t ht => hd t ((lt_min ha hb).trans_le ht.1))⟩

/-- A singleton quantity function is constant exactly when it is both monotone and
antitone on the region, as described immediately after Definition 12.13. -/
theorem normal_and_inferior_iff_constant (d : ℝ → ℝ) (W : Set ℝ) :
    MonotoneOn d W ∧ AntitoneOn d W ↔ ∀ x ∈ W, ∀ y ∈ W, d x = d y := by
  constructor
  · rintro ⟨hm, ha⟩ x hx y hy
    rcases le_total x y with h | h
    · exact le_antisymm (hm hx hy h) (ha hx hy h)
    · exact le_antisymm (ha hy hx h) (hm hy hx h)
  · intro hc
    constructor
    · intro x hx y hy _
      exact (hc x hx y hy).le
    · intro x hx y hy _
      exact (hc y hy x hx).le

end Kreps.ProducerConsumerSurplus
