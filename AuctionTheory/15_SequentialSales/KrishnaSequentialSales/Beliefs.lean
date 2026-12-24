/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.EquilibriumPath

/-!
# The beliefs are the conditional distributions

Krishna, *Auction Theory*, pp. 214-215, 217-218, 221-222. The sequential optimality of the
strategies is stated for the beliefs `belief` (first-price format) and `topBelief` (second-price
format). Here these beliefs are derived by Bayes' rule on the path of play.

* `claim_15_posterior`: if it is known that the values of the bidders in `S` are below a number `c`
  that is a function of the other bidders' values, then, given the other values, those in `S` are
  independent draws conditional on being below `c`. This is (15.2) for the joint distribution.
* `claim_15_revealed`: on the path of play the prices of the first-price format reveal the values of
  the winners, and the active bidders are known to have values below the last one.
* `claim_15_belief_first`: after each sale of the first-price format, `belief` is the conditional
  distribution of the active rivals' values.
* `claim_15_belief_second`: the same for `topBelief` in the second-price format, where `j` is the
  active rival with the highest value.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

omit [Fintype ι] in
/-- The profile with the values `u` in `S` and the values `w` outside `S`. -/
def merge (S : Finset ι) (u w : ι → ℝ) : ι → ℝ := fun l => if l ∈ S then u l else w l

omit [Fintype ι] in
theorem merge_mem {S : Finset ι} {l : ι} (h : l ∈ S) (u w : ι → ℝ) : merge S u w l = u l := by
  simp [merge, h]

omit [Fintype ι] in
theorem merge_notMem {S : Finset ι} {l : ι} (h : l ∉ S) (u w : ι → ℝ) : merge S u w l = w l := by
  simp [merge, h]

omit [Fintype ι] in
@[simp] theorem merge_merge (S : Finset ι) (u u' w : ι → ℝ) :
    merge S u (merge S u' w) = merge S u w := by
  funext l; by_cases h : l ∈ S <;> simp [merge, h]

omit [Fintype ι] in
@[simp] theorem merge_self (S : Finset ι) (w : ι → ℝ) : merge S w w = w := by
  funext l; simp [merge]

omit [Fintype ι] in
theorem measurable_merge (S : Finset ι) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1 := by
  refine measurable_pi_iff.2 fun l => ?_
  by_cases h : l ∈ S
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply l).comp measurable_snd
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply l).comp measurable_fst

/-- Independent draws remain independent draws if those in `S` are replaced by new ones. -/
theorem measurePreserving_merge (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Finset ι) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))
      (Measure.pi fun _ : ι => μ) := by
  refine ⟨measurable_merge S, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_merge S) (MeasurableSet.univ_pi hs)]
  have : (fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun l => if l ∈ S then Set.univ else s l) ×ˢ
        (Set.univ.pi fun l => if l ∈ S then s l else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun l => ?_
    by_cases h : l ∈ S <;> simp [merge, h]
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l ∈ S <;> simp [h]

omit [Fintype ι] in
/-- The event that `C` occurs and that the values in `S` are below `c`. -/
def KnownBelow (S : Finset ι) (C : Set (ι → ℝ)) (c : (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {v | v ∈ C ∧ ∀ l ∈ S, v l < c v}

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_knownBelow (S : Finset ι) {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    {c : (ι → ℝ) → ℝ} (hc : Measurable c) : MeasurableSet (KnownBelow S C c) := by
  have : KnownBelow S C c = C ∩ ⋂ l ∈ S, {v : ι → ℝ | v l < c v} := by ext; simp [KnownBelow]
  rw [this]
  exact hC.inter (Finset.measurableSet_biInter S fun l _ =>
    measurableSet_lt (measurable_pi_apply l) hc)

/-- **p. 215** (Krishna), (15.2) for the joint distribution. Let `C` be an event and `c` a number
that depend only on the values outside `S`. On the event that `C` occurs and all values in `S` are
below `c`, the conditional distribution of the values in `S`, given all others, is that of
independent draws conditional on being below `c`: the average of `G` is the average of its
conditional expectation computed from this distribution. Since `C` may be any event about the values
outside `S`, this is the definition of a conditional expectation. -/
theorem claim_15_posterior (D : ValueDist) (S : Finset ι) {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    (hCS : ∀ u w, merge S u w ∈ C ↔ w ∈ C) {c : (ι → ℝ) → ℝ} (hc : Measurable c)
    (hcS : ∀ u w, c (merge S u w) = c w) {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow S C c, G v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow S C c, (∫ u, G (merge S u v) ∂(ProbabilityTheory.cond
        (Measure.pi fun _ : ι => D.law) (Below S (Set.Iio (c v)))))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  set P : Measure (ι → ℝ) := Measure.pi fun _ : ι => D.law with hP
  set E := KnownBelow S C c with hE
  have hEm : MeasurableSet E := measurableSet_knownBelow S hC hc
  have hmem : ∀ u w, merge S u w ∈ E ↔ w ∈ C ∧ u ∈ Below S (Set.Iio (c w)) := fun u w => by
    simp only [hE, KnownBelow, Set.mem_ofPred_eq, hCS, hcS, mem_below, Set.mem_Iio]
    refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
    rw [merge_mem hl]
  have hmp := measurePreserving_merge D.law S
  -- integration over the values in `S` and outside `S`
  have hfub : ∀ {H : (ι → ℝ) → ℝ}, Integrable (E.indicator H) P →
      ∫ v in E, H v ∂P = ∫ w, C.indicator (fun w =>
        ∫ u in Below S (Set.Iio (c w)), H (merge S u w) ∂P) w ∂P := by
    intro H hH
    have h1 : Integrable (fun q : (ι → ℝ) × (ι → ℝ) => E.indicator H (merge S q.2 q.1))
        (P.prod P) := (hmp.integrable_comp hH.aestronglyMeasurable).2 hH
    have h2 := integral_map (μ := P.prod P) hmp.measurable.aemeasurable (f := E.indicator H)
      (by rw [hmp.map_eq]; exact hH.aestronglyMeasurable)
    rw [hmp.map_eq] at h2
    rw [← integral_indicator hEm, h2, integral_prod _ h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    by_cases hw : w ∈ C
    · rw [Set.indicator_of_mem hw, ← integral_indicator (measurableSet_below S measurableSet_Iio)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Below S (Set.Iio (c w))
      · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u w).2 ⟨hw, hu⟩)]
      · simp only [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem fun h => hu ((hmem u w).1 h).2]
    · rw [Set.indicator_of_notMem hw]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
      exact Set.indicator_of_notMem (fun h => hw ((hmem u w).1 h).1) _
  set J : (ι → ℝ) → ℝ := fun v => ∫ u, G (merge S u v) ∂(ProbabilityTheory.cond P
    (Below S (Set.Iio (c v)))) with hJ
  have hJe : ∀ v, J v = (P (Below S (Set.Iio (c v))))⁻¹.toReal *
      ∫ u in Below S (Set.Iio (c v)), G (merge S u v) ∂P := fun v => by
    simp only [hJ]
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hJS : ∀ u w, J (merge S u w) = J w := fun u w => by
    simp only [hJ, hcS, merge_merge]
  have hJb : ∀ v, |J v| ≤ M := fun v => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
    by_cases h0 : P (Below S (Set.Iio (c v))) = 0
    · rw [hJe, Measure.restrict_eq_zero.2 h0, integral_zero_measure, mul_zero, abs_zero]
      exact hM0
    · have := ProbabilityTheory.cond_isProbabilityMeasure h0
      have h := norm_integral_le_of_norm_le_const (μ := ProbabilityTheory.cond P
        (Below S (Set.Iio (c v)))) (f := fun u => G (merge S u v)) (C := M)
        (Filter.Eventually.of_forall fun u => hM (merge S u v))
      simpa using h
  have hB : MeasurableSet {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))} := by
    have : {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))} =
        ⋂ l ∈ S, {q | q.2 l < c q.1} := by ext; simp [Below]
    rw [this]
    exact Finset.measurableSet_biInter S fun l _ => measurableSet_lt
      ((measurable_pi_apply l).comp measurable_snd) (hc.comp measurable_fst)
  have hJm : Measurable J := by
    have h1 : Measurable fun v => (P (Below S (Set.Iio (c v))))⁻¹.toReal :=
      ((measurable_measure_prodMk_left hB).inv).ennreal_toReal
    have h2 : StronglyMeasurable fun v => ∫ u,
        {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))}.indicator
          (fun q => G (merge S q.2 q.1)) (v, u) ∂P :=
      ((hG.comp (measurable_merge S)).indicator hB).stronglyMeasurable.integral_prod_right'
    have h3 : J = fun v => (P (Below S (Set.Iio (c v))))⁻¹.toReal * ∫ u,
        {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))}.indicator
          (fun q => G (merge S q.2 q.1)) (v, u) ∂P := by
      funext v
      rw [hJe, ← integral_indicator (measurableSet_below S measurableSet_Iio)]
      rfl
    rw [h3]
    exact h1.mul h2.measurable
  have hint : ∀ {H : (ι → ℝ) → ℝ}, Measurable H → (∀ v, |H v| ≤ M) →
      Integrable (E.indicator H) P := fun {H} hH hHM =>
    (Integrable.of_bound hH.aestronglyMeasurable M (Filter.Eventually.of_forall hHM)).indicator hEm
  rw [hfub (hint hG hM), hfub (hint hJm hJb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ C
  · simp only [Set.indicator_of_mem hw, hJS]
    rw [setIntegral_const, smul_eq_mul, hJe, ← mul_assoc]
    by_cases h0 : P (Below S (Set.Iio (c w))) = 0
    · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, mul_zero]
    · rw [measureReal_def, ENNReal.toReal_inv, mul_inv_cancel₀, one_mul]
      exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩
  · simp only [Set.indicator_of_notMem hw]

/-! ### The first-price format -/

omit [Fintype ι] [DecidableEq ι] in
/-- **pp. 214, 217** (Krishna). After the prices `β_1(y_1), ..., β_{k+1}(y_{k+1})` with
`y_1 > ... > y_{k+1}`, the winners' values are known, and what is known of the active bidders is
that their values are at most `y_{k+1}`. -/
theorem claim_15_revealed {β : ℕ → ℝ → ℝ} {ω : EReal}
    (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω)) {v : ι → ℝ} (hv : ∀ l, v l ∈ closedSupport ω)
    {w : ℕ → ι} {k : ℕ} (hdec : ∀ l ≤ k, v (w k) ≤ v (w l)) :
    revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1))) =
        {t | ∃ l ≤ k, t = v (w l)} ∧
      lowerBounds (revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1)))) =
        Set.Iic (v (w k)) := by
  have h1 : revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1))) =
      {t | ∃ l ≤ k, t = v (w l)} := by
    ext t
    simp only [revealed, announced, saleRecord, List.map_map, Set.mem_ofPred_eq,
      List.getElem?_map, Option.map_eq_some_iff, Function.comp]
    constructor
    · rintro ⟨ht, l, l', hl', hll⟩
      obtain ⟨hlk, rfl⟩ := List.getElem?_eq_some_iff.1 hl'
      simp only [List.length_range] at hlk
      simp only [List.getElem_range] at hll
      exact ⟨l, by omega, ((hβ l).injOn (hv _) ht hll).symm⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hv _, l, l, by simp [List.getElem?_range (show l < k + 1 by omega)], rfl⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  ext z
  constructor
  · exact fun hz => hz ⟨k, le_rfl, rfl⟩
  · rintro hz t ⟨l, hl, rfl⟩
    exact le_trans hz (hdec l hl)

/-- **pp. 214-215, 217-218** (Krishna). The first-price format after `k + 1` sales on the path of
play: `w 0, ..., w k` have won in this order, and bidder `i` is still active. Whatever `i` knows in
addition about the values other than those of his active rivals (the event `C`; for example the
winners' values and his own), `belief` is the conditional distribution of the active rivals' values
at the record of the sales. -/
theorem claim_15_belief_first (D : ValueDist) {K : ℕ} (hK : K < Fintype.card ι) {w : ℕ → ι} {k : ℕ}
    {i : ι} (S : Finset ι) (hS : ∀ p, (active (saleRecord w p (k + 1))).erase i = S)
    {C : Set (ι → ℝ)} (hC : MeasurableSet C) (hCS : ∀ u v, merge S u v ∈ C ↔ v ∈ C)
    (hCdec : ∀ v ∈ C, ∀ l ≤ k, v (w k) ≤ v (w l)) {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow S C (fun v => v (w k)), G v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow S C (fun v => v (w k)), (∫ u, G (merge S u v) ∂(belief D
          (saleRecord w (fun l => firstBid D (Fintype.card ι) K l (v (w l))) (k + 1)) i
          (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced (saleRecord w
            (fun l => firstBid D (Fintype.card ι) K l (v (w l))) (k + 1)))))))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hwk : w k ∉ S := by
    rw [← hS fun _ => 0]
    intro h
    exact mem_active_saleRecord.1 (Finset.mem_of_mem_erase h) k (Nat.lt_succ_self k) rfl
  rw [claim_15_posterior D S hC hCS (measurable_pi_apply (w k)) (fun u v => merge_notMem hwk u v)
    hG hM]
  refine setIntegral_congr_ae (measurableSet_knownBelow S hC (measurable_pi_apply _)) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv hvE
  have hrev := (claim_15_revealed (fun l => (isBidFunction_firstBid D hK l).strict)
    (fun l => openSupport_subset_closedSupport _ (hv l)) (hCdec v hvE.1)).2
  rw [belief, hrev, hS]
  congr 1
  have hae := below_congr_ae D.law S (Iio_ae_eq_Iic (μ := D.law) (a := v (w k)))
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae,
    Measure.restrict_congr_set hae]

/-! ### The second-price format -/

/-- **pp. 221-222, 224** (Krishna). The second-price format after the record `r`: whatever bidder
`i` knows about the values of the winners, his own value and the value of the active rival `j` with
the highest value (the event `C`), `topBelief` at the value of `j` is the conditional distribution
of the active rivals' values. On the path of play the last price reveals the value of `j`. -/
theorem claim_15_belief_second (D : ValueDist) {r : List (ι × ℝ)} {i j : ι}
    {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    (hCS : ∀ u v, merge (((active r).erase i).erase j) u v ∈ C ↔ v ∈ C) {G : (ι → ℝ) → ℝ}
    (hG : Measurable G) {M : ℝ} (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow (((active r).erase i).erase j) C (fun v => v j), G v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow (((active r).erase i).erase j) C (fun v => v j),
        (∫ u, G (merge ((active r).erase i) u (Function.update v j (u j)))
          ∂(topBelief D r i j (v j))) ∂(Measure.pi fun _ : ι => D.law) := by
  set S := ((active r).erase i).erase j with hS
  have hj : j ∉ S := by simp [hS]
  rw [claim_15_posterior D S hC hCS (measurable_pi_apply j) (fun u v => merge_notMem hj u v) hG hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hup : Measurable fun u : ι → ℝ => Function.update u j (v j) := measurable_update_left
  have hm : Measurable fun u : ι → ℝ =>
      merge ((active r).erase i) u (Function.update v j (u j)) := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases hl : l ∈ (active r).erase i
    · simpa only [merge, hl, ↓reduceIte] using measurable_pi_apply l
    · simp only [merge, hl, ↓reduceIte]
      by_cases hlj : l = j
      · subst hlj; simpa using measurable_pi_apply l
      · simp only [Function.update_of_ne hlj]; exact measurable_const
  simp only
  rw [topBelief, integral_map (f := fun u : ι → ℝ =>
    G (merge ((active r).erase i) u (Function.update v j (u j)))) hup.aemeasurable
    (hG.comp hm).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  funext l
  by_cases hlj : l = j
  · subst hlj
    simp [merge, hj]
  · by_cases hl : l ∈ (active r).erase i <;> simp [merge, hS, hl, hlj, Function.update_of_ne]

end Krishna.SequentialSales
