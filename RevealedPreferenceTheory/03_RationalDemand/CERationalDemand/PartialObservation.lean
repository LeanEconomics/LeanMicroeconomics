/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.SmoothUtility

/-!
# Partially observed prices and consumption

Chambers and Echenique, *Revealed Preference Theory*, §3.2.3, pp. 51-53: Theorem 3.15 (some prices
are not observed) and Theorem 3.16 (some consumption is not observed), both due to Varian.

The `n` goods with observed prices or consumption are indexed by `ι`, the other `m` goods by `ι'`,
and a bundle of all goods is a function on `ι ⊕ ι'`. The consumption space is the nonnegative
orthant.

Theorem 3.15 as printed looks only at groups of observations whose unobserved-price consumption is
strictly positive in every good. Consumption may be zero, so the printed condition is too weak
(`theorem_3_15_printed_false`); the theorem holds with all nonnegative vectors (`theorem_3_15`).
Its proof takes the missing prices proportional to the gradient of a strictly concave function,
which makes the book's choice of a vector in general position unnecessary.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology
open Relation (ReflTransGen)

/-! ### GARP and locally nonsatiated preferences -/

variable {κ ι ι' : Type*}

/-- The dataset has a locally nonsatiated weak rationalization. -/
def Dataset.LNSRationalizable [Fintype ι] {X : Set (ι → ℝ)} (D : Dataset κ X) : Prop :=
  ∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R

/-- Data with a locally nonsatiated weak rationalization satisfy GARP. -/
theorem Dataset.LNSRationalizable.garp [Fintype ι] {X : Set (ι → ℝ)} {D : Dataset κ X}
    (h : D.LNSRationalizable) : D.GARP := by
  obtain ⟨R, hR, hL, h⟩ := h
  rintro x y hxy ⟨k, rfl, hk⟩
  obtain ⟨hx, hxk⟩ := strong_chain hR h hxy (D.mem k)
  have hc : Continuous fun v : ι → ℝ => D.p k ⬝ᵥ v :=
    Continuous.dotProduct continuous_const continuous_id
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) x hk
  obtain ⟨z, hz, hzx⟩ := hL ⟨x, hx⟩ ε hε
  have h1 : D.p k ⬝ᵥ (z : ι → ℝ) < D.p k ⬝ᵥ D.x k := hb (by rwa [Metric.mem_ball, dist_comm])
  exact hzx.2 (hR.trans _ _ _ hxk (h k z h1.le))

/-- On a consumption space with at least one good, GARP characterises the data with a locally
nonsatiated weak rationalization. -/
theorem partial_lns_iff_garp [Fintype ι] [Nonempty ι] {X : Set (ι → ℝ)}
    (hX : IsConsumptionSpace X) (D : Dataset κ X) : D.LNSRationalizable ↔ D.GARP := by
  refine ⟨fun h => h.garp, fun h => ?_⟩
  obtain ⟨B, hB, hm, hw, -⟩ :=
    strong_exists_preference D.garp_isOrderPair (garp_dominance_acyclic D h) X
  exact ⟨B, hB, strong_locallyNonsatiated hX hm, fun k y hy => hw _ _ ⟨k, rfl, hy⟩⟩

theorem partial_dot_sum [Fintype ι] [Fintype ι'] (p : ι → ℝ) (q : ι' → ℝ) (y : ι ⊕ ι' → ℝ) :
    Sum.elim p q ⬝ᵥ y = p ⬝ᵥ (fun i => y (Sum.inl i)) + q ⬝ᵥ fun i => y (Sum.inr i) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Partially observed prices -/

/-- A **consumption dataset with partially observed prices** (Chambers-Echenique, p. 51). -/
structure PartialPriceData (κ ι ι' : Type*) where
  /-- consumption of all goods -/
  x : κ → ι ⊕ ι' → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-- The dataset completed by the prices `q` of the other goods. -/
def PartialPriceData.complete (D : PartialPriceData κ ι ι') (q : κ → ι' → ℝ)
    (hq : ∀ k i, 0 < q k i) : Dataset κ (Set.Ici (0 : ι ⊕ ι' → ℝ)) where
  x := D.x
  p k := Sum.elim (D.p k) (q k)
  mem := D.nonneg
  price_pos k i := by
    cases i
    · exact D.price_pos k _
    · exact hq k _

/-- The observed goods, for the observations in `K_z`: those with consumption `z` of the goods with
unobserved prices, p. 51. -/
def PartialPriceData.slice (D : PartialPriceData κ ι ι') (z : ι' → ℝ) :
    Dataset {k // (fun i => D.x k (Sum.inr i)) = z} (Set.Ici (0 : ι → ℝ)) where
  x k i := D.x k (Sum.inl i)
  p k := D.p k
  mem k := Set.mem_Ici.2 fun i => D.nonneg k (Sum.inl i)
  price_pos k := D.price_pos k

/-- Necessity in Theorem 3.15. -/
theorem partial_slice_garp [Fintype ι] [Fintype ι'] {D : PartialPriceData κ ι ι'}
    {q : κ → ι' → ℝ} {hq : ∀ k i, 0 < q k i} (h : (D.complete q hq).GARP) (z : ι' → ℝ) :
    (D.slice z).GARP := by
  have hx : ∀ k : {k // (fun i => D.x k (Sum.inr i)) = z},
      Sum.elim ((D.slice z).x k) z = D.x k := by
    intro k
    ext i
    cases i
    · rfl
    · exact (congrFun k.2 _).symm
  have hR : ∀ a b, (D.slice z).Revealed a b →
      (D.complete q hq).Revealed (Sum.elim a z) (Sum.elim b z) := by
    rintro a b ⟨k, rfl, hk⟩
    refine ⟨k, hx k, ?_⟩
    rw [show (D.complete q hq).x k = Sum.elim ((D.slice z).x k) z from (hx k).symm]
    simp only [PartialPriceData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hk le_rfl
  rintro a b hab ⟨k, rfl, hk⟩
  refine h _ _ (ReflTransGen.lift (fun y => Sum.elim y z) hR _ _ hab) ⟨k, hx k, ?_⟩
  rw [show (D.complete q hq).x k = Sum.elim ((D.slice z).x k) z from (hx k).symm]
  simp only [PartialPriceData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
  exact add_lt_add_of_lt_of_le hk le_rfl

/-- Sufficiency in Theorem 3.15: if the data of each group `K_z` satisfy GARP, the missing prices
can be chosen so that all the data do. -/
theorem partial_prices_exist [Fintype ι] [Fintype ι'] [Finite κ] (D : PartialPriceData κ ι ι')
    (h : ∀ z : ι' → ℝ, 0 ≤ z → (D.slice z).GARP) :
    ∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).GARP := by
  let xm : κ → ι' → ℝ := fun k i => D.x k (Sum.inr i)
  let xn : κ → ι → ℝ := fun k i => D.x k (Sum.inl i)
  let f : (ι' → ℝ) → ℝ := smoothExample fun _ => 2
  let g : κ → ι' → ℝ := fun k => (fun _ => 2) - strongGrad (xm k)
  have hg : ∀ k i, 0 < g k i := by
    intro k i
    have := (abs_lt.1 (strongGrad_abs_lt (xm k) i)).2
    simp only [g, Pi.sub_apply]
    linarith
  have hmu : ∀ k, ∃ μ : ℝ, 0 < μ ∧ ∀ l, xm l ≠ xm k → f (xm k) ≤ f (xm l) →
      D.p k ⬝ᵥ (xn k - xn l) < μ * (g k ⬝ᵥ (xm l - xm k)) := by
    intro k
    have h1 : ∀ᶠ μ in atTop, ∀ l, xm l ≠ xm k → f (xm k) ≤ f (xm l) →
        D.p k ⬝ᵥ (xn k - xn l) < μ * (g k ⬝ᵥ (xm l - xm k)) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : xm l ≠ xm k ∧ f (xm k) ≤ f (xm l)
      · have h2 : 0 < g k ⬝ᵥ (xm l - xm k) := by
          have := smoothExample_tangent (fun _ => 2) hl.1
          have h3 := hl.2
          simp only [f] at h3
          simp only [g]
          linarith
        filter_upwards [(tendsto_id.atTop_mul_const h2).eventually_gt_atTop
          (D.p k ⬝ᵥ (xn k - xn l))] with μ hμ _ _ using hμ
      · exact Eventually.of_forall fun μ h3 h4 => absurd ⟨h3, h4⟩ hl
    obtain ⟨μ, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨μ, h3, h2⟩
  choose μ hμ0 hμ using hmu
  refine ⟨fun k => μ k • g k, fun k i => mul_pos (hμ0 k) (hg k i), ?_⟩
  set E := D.complete (fun k => μ k • g k) fun k i => mul_pos (hμ0 k) (hg k i) with hE
  have hcost : ∀ k l, E.p k ⬝ᵥ D.x l = D.p k ⬝ᵥ xn l + μ k * (g k ⬝ᵥ xm l) := by
    intro k l
    have h1 := partial_dot_sum (D.p k) (μ k • g k) (D.x l)
    rw [smul_dotProduct, smul_eq_mul] at h1
    exact h1
  have hstep : ∀ k l, E.p k ⬝ᵥ D.x l ≤ E.p k ⬝ᵥ D.x k → xm l = xm k ∨ f (xm l) < f (xm k) := by
    intro k l hkl
    by_contra hn
    rw [not_or, not_lt] at hn
    have h1 := hμ k l hn.1 hn.2
    rw [hcost, hcost] at hkl
    rw [dotProduct_sub, dotProduct_sub] at h1
    linarith
  rintro x y hxy ⟨k, rfl, hk⟩
  have key : ∃ j, x = D.x j ∧ f (xm k) ≤ f (xm j) ∧ (f (xm j) ≤ f (xm k) →
      xm j = xm k ∧ ReflTransGen (D.slice (xm k)).Revealed (xn j) (xn k)) := by
    clear hk
    induction hxy using ReflTransGen.head_induction_on with
    | refl => exact ⟨k, rfl, le_rfl, fun _ => ⟨rfl, ReflTransGen.refl⟩⟩
    | head hac _ ih =>
      obtain ⟨i, rfl, hi⟩ := hac
      obtain ⟨j, rfl, h1, h2⟩ : ∃ j, _ = D.x j ∧ f (xm k) ≤ f (xm j) ∧ (f (xm j) ≤ f (xm k) →
        xm j = xm k ∧ ReflTransGen (D.slice (xm k)).Revealed (xn j) (xn k)) := ih
      refine ⟨i, rfl, ?_, fun hle => ?_⟩
      · rcases hstep i j hi with h3 | h3
        · rwa [← h3]
        · exact h1.trans h3.le
      · rcases hstep i j hi with h3 | h3
        · obtain ⟨h4, h5⟩ := h2 (h3 ▸ hle)
          refine ⟨h3.symm.trans h4, ReflTransGen.head ⟨⟨i, h3.symm.trans h4⟩, rfl, ?_⟩ h5⟩
          have hi' : E.p i ⬝ᵥ D.x j ≤ E.p i ⬝ᵥ D.x i := hi
          rw [hcost, hcost, h3] at hi'
          exact le_of_add_le_add_right hi'
        · exact absurd (h1.trans_lt h3) (not_lt.2 hle)
  obtain ⟨j, rfl, h1, h2⟩ := key
  have hk1 : E.p k ⬝ᵥ D.x j < E.p k ⬝ᵥ D.x k := hk
  rcases hstep k j hk1.le with h3 | h3
  · obtain ⟨-, h5⟩ := h2 (by rw [h3])
    refine h (xm k) (fun i => D.nonneg k (Sum.inr i)) (xn j) (xn k) h5 ⟨⟨k, rfl⟩, rfl, ?_⟩
    rw [hcost, hcost, h3] at hk1
    exact lt_of_add_lt_add_right hk1
  · exact absurd h1 (not_le.2 h3)

/-- **Theorem 3.15** (Varian; Chambers-Echenique, p. 51), corrected: a dataset with partially
observed prices can be completed to a dataset with a locally nonsatiated weak rationalization iff,
for every nonnegative vector `z`, the observations in `K_z` have a locally nonsatiated weak
rationalization in the space of the goods with observed prices. -/
theorem theorem_3_15 [Fintype ι] [Fintype ι'] [Nonempty ι] [Finite κ]
    (D : PartialPriceData κ ι ι') :
    (∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).LNSRationalizable) ↔
      ∀ z : ι' → ℝ, 0 ≤ z → (D.slice z).LNSRationalizable := by
  simp only [partial_lns_iff_garp (strong_orthant _)]
  exact ⟨fun ⟨_, _, h⟩ z _ => partial_slice_garp h z, partial_prices_exist D⟩

/-- When the consumption of the goods with unobserved prices differs between any two observations,
preference maximization has no implications, p. 52. -/
theorem claim_3_2_3_distinct [Fintype ι] [Fintype ι'] [Nonempty ι] [Finite κ]
    (D : PartialPriceData κ ι ι')
    (hD : ∀ k l, (fun i => D.x k (Sum.inr i)) = (fun i => D.x l (Sum.inr i)) → k = l) :
    ∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).LNSRationalizable := by
  simp only [partial_lns_iff_garp (strong_orthant _)]
  refine partial_prices_exist D fun z _ => ?_
  rintro x y hxy ⟨k, rfl, hk⟩
  rcases ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
  · exact hk.false
  · obtain rfl : j = k := Subtype.ext (hD j k (j.2.trans k.2.symm))
    exact hk.false

/-- Two observations of three goods, with `(1, 2)` and `(2, 1)` of the first two bought at the
prices `(1, 2)` and `(2, 1)`; the third good has consumption `c k` and an unobserved price. -/
def partialExample (c : Fin 2 → ℝ) (hc : ∀ k, 0 ≤ c k) :
    PartialPriceData (Fin 2) (Fin 2) (Fin 1) where
  x k := Sum.elim (if k = 0 then ![1, 2] else ![2, 1]) fun _ => c k
  p k := if k = 0 then ![1, 2] else ![2, 1]
  nonneg k i := by
    rcases i with i | i
    · fin_cases k <;> fin_cases i <;> norm_num
    · exact hc k
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- **Theorem 3.15 is false as printed.** If the third good is never consumed, the printed
condition, about strictly positive vectors `z`, is empty, but the data violate GARP at all
prices. -/
theorem theorem_3_15_printed_false :
    ∃ D : PartialPriceData (Fin 2) (Fin 2) (Fin 1),
      (∀ z : Fin 1 → ℝ, (∀ i, 0 < z i) → (D.slice z).LNSRationalizable) ∧
      ¬ ∃ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        (D.complete q hq).LNSRationalizable := by
  refine ⟨partialExample (fun _ => 0) fun _ => le_rfl, fun z hz => ?_, ?_⟩
  · refine (partial_lns_iff_garp (strong_orthant _) _).2 ?_
    rintro x y - ⟨⟨k, hk⟩, -⟩
    exact absurd (congrFun hk 0) (hz 0).ne
  · rw [theorem_3_15]
    intro h
    have hg := (h 0 le_rfl).garp
    let k₀ : {k // (fun i => (partialExample (fun _ => 0) fun _ => le_rfl).x k (Sum.inr i)) =
      (0 : Fin 1 → ℝ)} := ⟨0, rfl⟩
    let k₁ : {k // (fun i => (partialExample (fun _ => 0) fun _ => le_rfl).x k (Sum.inr i)) =
      (0 : Fin 1 → ℝ)} := ⟨1, rfl⟩
    refine hg _ _ (ReflTransGen.single ⟨k₀, rfl, ?_⟩) ⟨k₁, rfl, ?_⟩
    · change _ ⬝ᵥ (((partialExample (fun _ => 0) fun _ => le_rfl).slice 0).x k₁) ≤ _
      norm_num [PartialPriceData.slice, partialExample, k₀, k₁, dotProduct, Fin.sum_univ_two]
    · norm_num [PartialPriceData.slice, partialExample, k₀, k₁, dotProduct, Fin.sum_univ_two]

/-- With observed wealth the claim on p. 52 breaks down, p. 53: the consumption of the third good
differs between the two observations, and some prices are compatible with the observed wealth, but
at all such prices the data violate GARP. -/
theorem claim_3_2_3_wealth_prices :
    ∃ (D : PartialPriceData (Fin 2) (Fin 2) (Fin 1)) (w : Fin 2 → ℝ),
      (∀ k l, (fun i => D.x k (Sum.inr i)) = (fun i => D.x l (Sum.inr i)) → k = l) ∧
      (∃ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        ∀ k, (D.complete q hq).p k ⬝ᵥ (D.complete q hq).x k = w k) ∧
      ∀ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        (∀ k, (D.complete q hq).p k ⬝ᵥ (D.complete q hq).x k = w k) →
          ¬ (D.complete q hq).LNSRationalizable := by
  refine ⟨partialExample ![1, 2] fun k => by fin_cases k <;> norm_num, ![11 / 2, 6],
    fun k l hkl => ?_, ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun k => ?_⟩, ?_⟩
  · have := congrFun hkl 0
    fin_cases k <;> fin_cases l <;> first | rfl | norm_num [partialExample] at this
  · fin_cases k <;> norm_num [PartialPriceData.complete, partialExample, partial_dot_sum,
      dotProduct, Fin.sum_univ_two]
  · intro q hq hw h
    have h0 := hw 0
    have h1 := hw 1
    norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
      Fin.sum_univ_two] at h0 h1
    refine h.garp _ _ (ReflTransGen.single ⟨0, rfl, ?_⟩) ⟨1, rfl, ?_⟩
    · norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
        Fin.sum_univ_two]
      linarith
    · norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
        Fin.sum_univ_two]
      linarith

/-! ### Partially observed consumption -/

/-- A **consumption dataset with partially observed consumption** (Chambers-Echenique, p. 52): all
prices are observed, but only the consumption of the goods `ι`. -/
structure PartialConsumptionData (κ ι ι' : Type*) where
  /-- the observed consumption -/
  x : κ → ι → ℝ
  /-- the prices of all goods -/
  p : κ → ι ⊕ ι' → ℝ
  nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-- The dataset completed by the consumption `y` of the other goods. -/
def PartialConsumptionData.complete (D : PartialConsumptionData κ ι ι') (y : κ → ι' → ℝ)
    (hy : ∀ k, 0 ≤ y k) : Dataset κ (Set.Ici (0 : ι ⊕ ι' → ℝ)) where
  x k := Sum.elim (D.x k) (y k)
  p := D.p
  mem k := Set.mem_Ici.2 fun i => by
    cases i
    · exact D.nonneg k _
    · exact hy k _
  price_pos := D.price_pos

/-- The construction in the proof of Theorem 3.16, p. 53, for any enumeration `e` of the
observations: the unobserved consumption can be chosen so that the `k`-th expenditure exceeds the
cost of the `l`-th bundle at the `k`-th prices iff `l` comes before `k`, and later bundles are too
expensive. Only one unobserved good is consumed. -/
theorem claim_3_2_3_nested [Fintype ι] [Fintype ι'] [Nonempty ι'] [Finite κ]
    (D : PartialConsumptionData κ ι ι') {e : κ → ℕ} (he : Function.Injective e) :
    ∃ (y : κ → ι' → ℝ) (hy : ∀ k, 0 ≤ y k), ∀ k l,
      (e l < e k ↔ (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l <
        (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k) ∧
      (e k < e l → (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k <
        (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l) := by
  classical
  obtain ⟨g⟩ := ‹Nonempty ι'›
  let pn : κ → ι → ℝ := fun k i => D.p k (Sum.inl i)
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℝ, (∀ k l, |pn k ⬝ᵥ (D.x l - D.x k)| < T * D.p k (Sum.inr g)) ∧
      0 < T := by
    have h : ∀ᶠ T in atTop, ∀ k l, |pn k ⬝ᵥ (D.x l - D.x k)| < T * D.p k (Sum.inr g) :=
      eventually_all.2 fun k => eventually_all.2 fun l =>
        (tendsto_id.atTop_mul_const (D.price_pos k (Sum.inr g))).eventually_gt_atTop _
    exact (h.and (eventually_gt_atTop 0)).exists
  have hy : ∀ k, 0 ≤ (Pi.single g (T * e k) : ι' → ℝ) := fun k =>
    Pi.single_nonneg.2 (mul_nonneg hT0.le (Nat.cast_nonneg _))
  refine ⟨fun k => Pi.single g (T * e k), hy, fun k l => ?_⟩
  have hcost : ∀ k l, (D.complete _ hy).p k ⬝ᵥ (D.complete _ hy).x l =
      pn k ⬝ᵥ D.x l + D.p k (Sum.inr g) * (T * e l) := by
    intro k l
    have h1 : D.p k = Sum.elim (pn k) fun i => D.p k (Sum.inr i) := by
      ext i
      cases i <;> rfl
    simp only [PartialConsumptionData.complete]
    rw [h1, partial_dot_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, dotProduct_single]
  rw [hcost, hcost]
  have hb := abs_lt.1 (hT k l)
  rw [dotProduct_sub] at hb
  have hP := mul_pos hT0 (D.price_pos k (Sum.inr g))
  have hup : e k < e l → pn k ⬝ᵥ D.x k + D.p k (Sum.inr g) * (T * e k) <
      pn k ⬝ᵥ D.x l + D.p k (Sum.inr g) * (T * e l) := by
    intro hlt
    have h1 : (e k : ℝ) + 1 ≤ e l := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, hup⟩
  · have h1 : (e l : ℝ) + 1 ≤ e k := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  · by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h1 | h1
    · obtain rfl := he h1
      exact hlt.false
    · exact absurd hlt (not_lt.2 (hup h1).le)

/-- **Theorem 3.16** (Varian; Chambers-Echenique, p. 52): if the consumption of at least one good is
not observed, every finite dataset can be completed to a dataset with a locally nonsatiated weak
rationalization. -/
theorem theorem_3_16 [Fintype ι] [Fintype ι'] [Nonempty ι'] [Finite κ]
    (D : PartialConsumptionData κ ι ι') :
    ∃ (y : κ → ι' → ℝ) (hy : ∀ k, 0 ≤ y k), (D.complete y hy).LNSRationalizable := by
  obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin κ
  let e : κ → ℕ := fun k => eq k
  have he : Function.Injective e := fun k l h => eq.injective (Fin.ext h)
  obtain ⟨y, hy, h⟩ := claim_3_2_3_nested D he
  refine ⟨y, hy, (partial_lns_iff_garp (strong_orthant _) _).2 ?_⟩
  set E := D.complete y hy
  rintro a b hab ⟨k, rfl, hk⟩
  have key : ∃ j, a = E.x j ∧ e k ≤ e j := by
    clear hk
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact ⟨k, rfl, le_rfl⟩
    | head hac _ ih =>
      obtain ⟨i, rfl, hi⟩ := hac
      obtain ⟨j, rfl, hj⟩ : ∃ j, _ = E.x j ∧ e k ≤ e j := ih
      refine ⟨i, rfl, hj.trans (not_lt.1 fun hlt => ?_)⟩
      exact absurd hi (not_le.2 ((h i j).2 hlt))
  obtain ⟨j, rfl, hj⟩ := key
  exact absurd ((h k j).1.2 hk) (not_lt.2 hj)

/-- With observed wealth Theorem 3.16 breaks down, p. 53: some unobserved consumption is compatible
with the observed wealth, but for all such consumption the data violate GARP. -/
theorem claim_3_2_3_wealth_consumption :
    ∃ (D : PartialConsumptionData (Fin 2) (Fin 2) (Fin 1)) (w : Fin 2 → ℝ),
      (∃ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k),
        ∀ k, (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k = w k) ∧
      ∀ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k),
        (∀ k, (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k = w k) →
          ¬ (D.complete y hy).LNSRationalizable := by
  let D : PartialConsumptionData (Fin 2) (Fin 2) (Fin 1) :=
    { x := fun k => if k = 0 then ![1, 2] else ![2, 1]
      p := fun k => Sum.elim (if k = 0 then ![1, 2] else ![2, 1]) fun _ => 1
      nonneg := fun k i => by fin_cases k <;> fin_cases i <;> norm_num
      price_pos := fun k i => by
        rcases i with i | i
        · fin_cases k <;> fin_cases i <;> norm_num
        · norm_num }
  have hcost : ∀ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k) (k l : Fin 2),
      (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l = (if k = l then 5 else 4) + y l 0 := by
    intro y hy k l
    simp only [D, PartialConsumptionData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
    fin_cases k <;> fin_cases l <;> norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨D, fun _ => 5, ⟨fun _ _ => 0, fun _ => le_rfl, fun k => ?_⟩, fun y hy hw h => ?_⟩
  · rw [hcost]
    norm_num
  · have h0 := hw 0
    have h1 := hw 1
    rw [hcost] at h0 h1
    norm_num at h0 h1
    refine h.garp _ _ (ReflTransGen.single ⟨0, rfl, ?_⟩) ⟨1, rfl, ?_⟩
    · rw [hcost, hcost]
      norm_num [h0, h1]
    · rw [hcost, hcost]
      norm_num [h0, h1]

end CE.RationalDemand
