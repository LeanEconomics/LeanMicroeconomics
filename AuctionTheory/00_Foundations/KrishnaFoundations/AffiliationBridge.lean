/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationExamples
import KrishnaFoundations.AffiliationExpectation
import KrishnaFoundations.AffiliationOrderStatistics
import KrishnaFoundations.IncompleteInformation
import KrishnaFoundations.JointDistributions
import KrishnaFoundations.OrderStatisticsLaws
import KrishnaFoundations.StochasticOrders

/-!
# Affiliated signals: order statistics, stochastic orders, and beliefs

Krishna, *Auction Theory*, Appendix D, pp. 285-288, joined to Appendices A, B, C and F, in the form
used in Chapters 6-8.

* **Order statistics.** `orderStats` is a decreasing sort, so the joint laws of one bidder's
  signal and the order statistics of the others' signals have the densities of
  `AffiliationOrderStatistics`. The bidder is `i : ι`, the others are `{j // j ≠ i}`, and the joint
  density `f` on `ι → ℝ` is symmetric. `reindexDensity e f` is `f` with the bidders numbered by `e`;
  any numbering gives the same result.
* **Stochastic orders.** `condValueDist` is the conditional distribution of `Y` given `X = x` as a
  `ValueDist`, and `condValueDist_likelihoodRatioDominates` the order of Appendix B. The conditional
  objects of `JointDist` agree with those of Appendix D.
* **Beliefs.** `densitySignals f` is the `SignalStructure` with joint density `f`. For every signal
  `t` with positive marginal density, expectations given `X i = t` are integrals against the
  conditional density (`integral_densitySignals_post`), the highest signal of the others has the
  density `g(· | t)` (`map_orderStat_one_densitySignals_post`), and with affiliated signals
  interim expectations of nondecreasing functions are nondecreasing in `t`.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

/-! ### Order statistics of all the variables but one -/

/-- The vector of order statistics lists the coordinates in decreasing order. -/
theorem isDecreasingSort_orderStats (m : ℕ) :
    IsDecreasingSort (orderStats m : (Fin m → ℝ) → Fin m → ℝ) := by
  intro y
  obtain ⟨h, e, he⟩ := exists_orderStat_rearrangement (Fintype.card_fin m) y
  exact ⟨h, e, funext he⟩

/-- A joint density that does not depend on the order of its arguments (Krishna, pp. 88 and
286). -/
def SymmetricDensity {ι : Type*} (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) x, f (fun j => x (σ j)) = f x

/-- The joint density with the variables numbered by `e`. -/
def reindexDensity {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (f : (ι → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  f fun j => z (e.symm j)

/-- Renumbering preserves affiliation. -/
theorem Affiliated.reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (e : Fin n ≃ ι) : Affiliated (reindexDensity e f) :=
  hf.comp (φ := fun (z : Fin n → ℝ) j => z (e.symm j)) (fun _ _ => rfl) fun _ _ => rfl

/-- Renumbering preserves measurability. -/
theorem measurable_reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (e : Fin n ≃ ι) : Measurable (reindexDensity e f) :=
  hf.comp (measurable_pi_iff.2 fun j => measurable_pi_apply (e.symm j))

/-- A renumbered symmetric density is symmetric. -/
theorem SymmetricDensity.reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : SymmetricDensity f) (e : Fin n ≃ ι) : SymmetricDensity (reindexDensity e f) := by
  intro σ z
  have := hf ((e.symm.trans σ).trans e) fun j => z (e.symm j)
  simpa [Krishna.Foundations.reindexDensity] using this

/-- A symmetric density of `m + 1` variables is symmetric in the last `m`. -/
theorem SymmetricDensity.fin_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : SymmetricDensity f)
    (σ : Equiv.Perm (Fin m)) (x : ℝ) (y : Fin m → ℝ) :
    f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y) := by
  rw [← hf (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons x y)]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp

/-- The profile in which bidder `i` has the signal `p.1` and the others the signals `p.2`. -/
def joinSignal {ι : Type*} [DecidableEq ι] (i : ι) (p : ℝ × ({j // j ≠ i} → ℝ)) (j : ι) : ℝ :=
  if h : j = i then p.1 else p.2 ⟨j, h⟩

/-- Bidder `i`'s own signal in the joined profile. -/
@[simp] theorem joinSignal_self {ι : Type*} [DecidableEq ι] (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) : joinSignal i p i = p.1 := by
  simp [joinSignal]

/-- The others' signals in the joined profile. -/
@[simp] theorem joinSignal_others {ι : Type*} [DecidableEq ι] (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) (j : {j // j ≠ i}) : joinSignal i p j = p.2 j := by
  simp [joinSignal, j.2]

/-- Splitting a profile and joining it again changes nothing. -/
theorem joinSignal_split {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    joinSignal i (x i, fun j : {j // j ≠ i} => x j) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [joinSignal, h]

/-- Joining signals is measurable. -/
theorem measurable_joinSignal {ι : Type*} [DecidableEq ι] (i : ι) :
    Measurable (joinSignal i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · simp only [joinSignal, h, ↓reduceDIte]
    exact measurable_fst
  · simp only [joinSignal, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The joint density as a function of bidder `i`'s signal and the vector of the others'
signals. -/
def ownOthersDensity {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) : ℝ :=
  f (joinSignal i p)

/-- Splitting off one variable preserves affiliation. -/
theorem Affiliated.ownOthersDensity {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) (i : ι) : Affiliated (ownOthersDensity f i) := by
  refine hf.comp (φ := joinSignal i) (fun x y => ?_) fun x y => ?_
  all_goals
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]

/-- Splitting off one variable preserves measurability. -/
theorem measurable_ownOthersDensity {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : Measurable (ownOthersDensity f i) :=
  hf.comp (measurable_joinSignal i)

/-- For a symmetric density all numberings of the bidders agree: bidder `i` can be put first, and
the others numbered by any `d`. -/
theorem SymmetricDensity.reindexDensity_cons {ι : Type*} [DecidableEq ι] {m : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : SymmetricDensity f) (e : Fin (m + 1) ≃ ι) (i : ι)
    (d : Fin m ≃ {j // j ≠ i}) (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    Krishna.Foundations.reindexDensity e f (Fin.cons t fun k => y (d k)) =
      ownOthersDensity f i (t, y) := by
  have hbij : Function.Bijective (Fin.cons i fun k => (d k : ι) : Fin (m + 1) → ι) := by
    constructor
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simp
      · intro h
        exact absurd h.symm (by simpa using (d b).2)
      · intro h
        exact absurd h (by simpa using (d a).2)
      · intro h
        have h' : d a = d b := Subtype.ext (by simpa using h)
        rw [d.injective h']
    · intro j
      by_cases h : j = i
      · exact ⟨0, by simp [h]⟩
      · exact ⟨(d.symm ⟨j, h⟩).succ, by simp⟩
  let e' := Equiv.ofBijective _ hbij
  have h0 : e' 0 = i := rfl
  have hs : ∀ k, e' (Fin.succ k) = d k := fun _ => rfl
  rw [Krishna.Foundations.reindexDensity, ownOthersDensity,
    ← hf (e.symm.trans e') (joinSignal i (t, y))]
  congr 1
  funext j
  simp only [Equiv.trans_apply]
  refine Fin.cases ?_ (fun k => ?_) (e.symm j)
  · rw [h0]
    simp
  · rw [hs]
    simp

/-- The law with density `g ∘ T`, for a measure preserving `T`, is carried by `T` to the law with
density `g`. -/
theorem map_withDensity_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity fun x => g (T x)).map T = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, hT.setLIntegral_comp_preimage hs hg]

/-- The joint law of one bidder's signal and the vector of the others' signals. -/
theorem map_ownOthers_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x : ι → ℝ => (x i, fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p => ENNReal.ofReal (ownOthersDensity f i p) := by
  have h := map_withDensity_of_measurePreserving
    (measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i)
    (measurable_ownOthersDensity hf i).ennreal_ofReal
  simp only [ownOthersDensity, joinSignal_split] at h
  exact h

/-- **The density of `X₁, Y₁, ..., Yₙ₋₁`** (Krishna, p. 286), with the order statistics of
Appendix C. -/
theorem map_orderStats_tail_withDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Measurable f)
    (hs : SymmetricDensity f) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x 0, orderStats m (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (orderStatDensity f p) :=
  map_orderStat_withDensity hf hs.fin_cons (isDecreasingSort_orderStats m)

/-- Numbering the others preserves Lebesgue measure. -/
theorem measurePreserving_renumber {κ : Type*} [Fintype κ] {m : ℕ} (d : Fin m ≃ κ) :
    MeasurePreserving (fun (y : κ → ℝ) k => y (d k)) volume volume :=
  volume_preserving_arrowCongr' d.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)

/-- **The joint density of bidder `i`'s signal and the order statistics of the others' signals**
(Krishna, pp. 88 and 286), for a symmetric joint density of `m + 1` signals. The result does not
depend on `i` or on the numbering `e`. -/
theorem map_orderStats_others_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hs : SymmetricDensity f) (e : Fin (m + 1) ≃ ι) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x i, orderStats m fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p =>
        ENNReal.ofReal (orderStatDensity (reindexDensity e f) p) := by
  have hcard : Fintype.card {j // j ≠ i} = m := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  let d : Fin m ≃ {j // j ≠ i} := (Fintype.equivFinOfCardEq hcard).symm
  set g := reindexDensity e f with hg
  have hgm : Measurable g := measurable_reindexDensity hf e
  -- number the others
  have hT : MeasurePreserving (fun x : ι → ℝ =>
      (Fin.cons (x i) fun k => x (d k) : Fin (m + 1) → ℝ)) volume volume := by
    have h1 := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_renumber d)
    have h3 : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) =>
        (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) (volume.prod volume) volume := by
      have := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      convert this using 1
      funext p
      exact (Fin.insertNth_zero' p.1 p.2).symm
    exact h3.comp (h2.comp h1)
  have hfg : ∀ x : ι → ℝ, f x = g (Fin.cons (x i) fun k => x (d k)) := by
    intro x
    rw [hg, hs.reindexDensity_cons e i d (x i) fun j => x j, ownOthersDensity, joinSignal_split]
  have h4 := map_withDensity_of_measurePreserving hT hgm.ennreal_ofReal
  simp only [← hfg] at h4
  have hso := (isDecreasingSort_orderStats m).measurable
  have hS : Measurable fun x : Fin (m + 1) → ℝ => (x 0, orderStats m (Fin.tail x)) :=
    (measurable_pi_apply 0).prodMk (hso.comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ))
  rw [← map_orderStats_tail_withDensity hgm (hs.reindexDensity e), ← h4,
    Measure.map_map hS hT.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, Fin.cons_zero, Fin.tail_cons]
  refine Prod.ext rfl (funext fun k => ?_)
  exact (orderStat_comp_equiv d (k + 1) fun j : {j // j ≠ i} => x j).symm

/-- **The signal of bidder `i` and the order statistics of the others are affiliated**
(Krishna, pp. 88 and 286): the density in `map_orderStats_others_withDensity` satisfies (D.1). -/
theorem affiliated_orderStats_others {ι : Type*} {m : ℕ} {f : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (hf0 : ∀ x, 0 ≤ f x) (e : Fin (m + 1) ≃ ι) :
    Affiliated (orderStatDensity (reindexDensity e f)) :=
  affiliated_orderStatDensity (hf.reindexDensity e) fun _ => hf0 _

/-! ### The highest signal of the others, for one given signal -/

/-- The density of `(X₁, Y₁)` is nonnegative. -/
theorem firstOrderStatDensity_nonneg {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ × ℝ) : 0 ≤ firstOrderStatDensity f p :=
  integral_nonneg fun _ => orderStatDensity_nonneg hf0 _

/-- The density of `(X₁, Y₁)` is measurable. -/
theorem measurable_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Measurable f) : Measurable (firstOrderStatDensity f) :=
  ((measurable_orderStatDensity_blocks hf).stronglyMeasurable.integral_prod_right').measurable

/-- Folding for one given value `x` of the first variable: integrals of functions of the highest
of the others are integrals against `firstOrderStatDensity f (x, ·)`. -/
theorem lintegral_orderStat_one_slice {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f) {x : ℝ}
    (hi : Integrable fun y : Fin (k + 1) → ℝ => f (Fin.cons x y)) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (f (Fin.cons x y)) * h (orderStat 1 y) =
      ∫⁻ t, ENNReal.ofReal (firstOrderStatDensity f (x, t)) * h t := by
  have hso := isDecreasingSort_orderStats (k + 1)
  have h1 : ∀ y : Fin (k + 1) → ℝ, orderStat 1 y = orderStats (k + 1) y 0 := fun y => by
    simp [orderStats]
  have hfx : Measurable fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (f (Fin.cons x y)) :=
    (hf.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)).ennreal_ofReal
  have hG : Measurable fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (orderStatDensity f (x, y)) :=
    ((measurable_orderStatDensity hf).comp measurable_prodMk_left).ennreal_ofReal
  have hm : Measurable fun y : Fin (k + 1) → ℝ =>
      ENNReal.ofReal (f (Fin.cons x y)) * h (orderStats (k + 1) y 0) :=
    hfx.mul (hh.comp ((measurable_pi_apply 0).comp hso.measurable))
  have hA := measurableSet_antitone (k + 1)
  -- fold a function of the sorted vector
  have fold : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (f (Fin.cons x y)) * φ (orderStats (k + 1) y 0) =
        ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (orderStatDensity f (x, y)) * φ (y 0) := by
    intro φ hφ
    have hm : Measurable fun y : Fin (k + 1) → ℝ =>
        ENNReal.ofReal (f (Fin.cons x y)) * φ (orderStats (k + 1) y 0) :=
      hfx.mul (hφ.comp ((measurable_pi_apply 0).comp hso.measurable))
    rw [lintegral_eq_factorial_mul hm fun σ y => by rw [hs.fin_cons, hso.comp_perm],
      ← lintegral_indicator hA, ← lintegral_const_mul _ (hm.indicator hA)]
    refine lintegral_congr fun y => ?_
    by_cases hy : Antitone y
    · simp only [Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte, orderStatDensity,
        hso.eq_self hy]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    · simp [Set.indicator, hy, orderStatDensity]
  -- split off the highest
  have split : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (orderStatDensity f (x, y)) * φ (y 0) =
        ∫⁻ t, (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z))) * φ t := by
    intro φ hφ
    have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hq : Measurable fun q : ℝ × (Fin k → ℝ) =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) :=
      hG.comp (measurable_fin_cons k)
    have hqφ : Measurable fun q : ℝ × (Fin k → ℝ) =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) * φ q.1 :=
      hq.mul (hφ.comp measurable_fst)
    have e2 := mp.lintegral_comp hqφ
    simp only [Fin.cons_self_tail] at e2
    rw [e2, Measure.volume_eq_prod, lintegral_prod _ hqφ.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hqt : Measurable fun z : Fin k → ℝ =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z)) := hq.comp measurable_prodMk_left
    exact lintegral_mul_const (φ t) hqt
  simp only [h1]
  rw [fold hh, split hh]
  -- the inner integral is finite for almost every `t`
  have hfin : ∫⁻ t, ∫⁻ z : Fin k → ℝ,
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z)) ≠ ∞ := by
    have a := fold (φ := fun _ => 1) measurable_const
    have b := split (φ := fun _ => 1) measurable_const
    simp only [mul_one] at a b
    rw [← b, ← a]
    exact hi.lintegral_lt_top.ne
  have hmeas : Measurable fun q : ℝ × (Fin k → ℝ) => orderStatDensity f (x, Fin.cons q.1 q.2) :=
    (measurable_orderStatDensity hf).comp (measurable_const.prodMk (measurable_fin_cons k))
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hmeas.ennreal_ofReal.lintegral_prod_right' hfin] with t ht
  have hit : Integrable fun z : Fin k → ℝ => orderStatDensity f (x, Fin.cons t z) :=
    ⟨(hmeas.comp measurable_prodMk_left).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]⟩
  rw [firstOrderStatDensity, ofReal_integral_eq_lintegral_ofReal hit
    (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]

/-- The same for bidder `i` and the others `{j // j ≠ i}`. -/
theorem lintegral_orderStat_one_others {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) (i : ι) {t : ℝ}
    (hi : Integrable fun y => ownOthersDensity f i (t, y)) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : {j // j ≠ i} → ℝ, ENNReal.ofReal (ownOthersDensity f i (t, y)) * h (orderStat 1 y) =
      ∫⁻ s, ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) (t, s)) * h s := by
  have hcard : Fintype.card {j // j ≠ i} = k + 1 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  let d : Fin (k + 1) ≃ {j // j ≠ i} := (Fintype.equivFinOfCardEq hcard).symm
  have hd := measurePreserving_renumber d
  have key := hs.reindexDensity_cons e i d t
  have hgm := measurable_reindexDensity hf e
  have hgx : Measurable fun y : Fin (k + 1) → ℝ => reindexDensity e f (Fin.cons t y) :=
    hgm.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hi' : Integrable fun y : Fin (k + 1) → ℝ => reindexDensity e f (Fin.cons t y) := by
    rw [← hd.integrable_comp hgx.aestronglyMeasurable]
    exact hi.congr (.of_forall fun y => (key y).symm)
  have hso : Measurable fun y : Fin (k + 1) → ℝ => orderStat 1 y := by
    have := (measurable_pi_apply 0).comp (isDecreasingSort_orderStats (k + 1)).measurable
    simpa [orderStats, Function.comp_def] using this
  have hm : Measurable fun y : Fin (k + 1) → ℝ =>
      ENNReal.ofReal (reindexDensity e f (Fin.cons t y)) * h (orderStat 1 y) :=
    hgx.ennreal_ofReal.mul (hh.comp hso)
  rw [← lintegral_orderStat_one_slice hgm (fun _ => hf0 _) (hs.reindexDensity e) hi' hh,
    ← hd.lintegral_comp hm]
  refine lintegral_congr fun y => ?_
  rw [key y, orderStat_comp_equiv d 1 y]

/-- The marginal density of bidder `i`'s signal is the marginal of the density of `(Xᵢ, Y₁)`. -/
theorem condMass_firstOrderStatDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) (i : ι) {t : ℝ}
    (hi : Integrable fun y => ownOthersDensity f i (t, y)) :
    condMass (firstOrderStatDensity (reindexDensity e f)) t =
      condMass (ownOthersDensity f i) t := by
  have h := lintegral_orderStat_one_others hf hf0 hs e i hi (h := fun _ => 1) measurable_const
  simp only [mul_one] at h
  have m1 := (measurable_firstOrderStatDensity (measurable_reindexDensity hf e)).comp
    (measurable_prodMk_left (x := t))
  have h0 : ∀ s, 0 ≤ firstOrderStatDensity (reindexDensity e f) (t, s) := fun _ =>
    firstOrderStatDensity_nonneg (fun _ => hf0 _) _
  have h0' : ∀ y, 0 ≤ ownOthersDensity f i (t, y) := fun _ => hf0 _
  rw [condMass, condMass, integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
      m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0') hi.aestronglyMeasurable, h]

/-- The highest of the others' signals is a measurable function of the profile. -/
theorem measurable_orderStat_one_others {κ : Type*} [Fintype κ] [Nonempty κ] :
    Measurable fun y : κ → ℝ => orderStat 1 y := by
  simp only [orderStat_one_eq_sup']
  have h : Measurable (Finset.univ.sup' Finset.univ_nonempty fun (i : κ) (y : κ → ℝ) => y i) :=
    Finset.measurable_sup' _ fun i _ => measurable_pi_apply i
  convert h using 1
  funext y
  rw [Finset.sup'_apply]

/-- **The joint density of bidder `i`'s signal and the highest signal `Y₁` of the others**
(Krishna, pp. 88 and 286), for a symmetric joint density of `k + 2` signals. -/
theorem map_orderStat_one_others_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hs : SymmetricDensity f) (e : Fin (k + 2) ≃ ι) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x i, orderStat 1 fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p =>
        ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) p) := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hgm := measurable_ownOthersDensity hf i
  have hF := measurable_firstOrderStatDensity (measurable_reindexDensity hf e)
  have hT := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
  have hS : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2) :=
    measurable_fst.prodMk (measurable_orderStat_one_others.comp measurable_snd)
  have hgi : Integrable (ownOthersDensity f i) (volume.prod volume) := by
    have := (hT.integrable_comp hgm.aestronglyMeasurable).1
      (hfi.congr (.of_forall fun x => by simp [ownOthersDensity, joinSignal_split]))
    exact this
  have e0 : (fun x : ι → ℝ => (x i, orderStat 1 fun j : {j // j ≠ i} => x j)) =
      (fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2)) ∘
        fun x : ι → ℝ => (x i, fun j : {j // j ≠ i} => x j) := rfl
  rw [e0, ← Measure.map_map hS hT.measurable, map_ownOthers_withDensity hf i]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hhS : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => h (p.1, orderStat 1 p.2) := hh.comp hS
  rw [lintegral_map hh hS, lintegral_withDensity_eq_lintegral_mul _ hgm.ennreal_ofReal hhS,
    lintegral_withDensity_eq_lintegral_mul _ hF.ennreal_ofReal hh, Measure.volume_eq_prod,
    lintegral_prod _ (hgm.ennreal_ofReal.mul hhS).aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ (hF.ennreal_ofReal.mul hh).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hgi.prod_right_ae] with t ht
  exact lintegral_orderStat_one_others hf hf0 hs e i ht (h := fun s => h (t, s))
    (hh.comp measurable_prodMk_left)

/-- **Bidder `i`'s signal and the highest signal of the others are affiliated** (Krishna, pp. 88
and 286), when their joint density is finite. -/
theorem affiliated_orderStat_one_others {ι : Type*} {k : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (e : Fin (k + 2) ≃ ι)
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      reindexDensity e f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ))) :
    Affiliated (firstOrderStatDensity (reindexDensity e f)) :=
  affiliated_firstOrderStatDensity (hf.reindexDensity e) (measurable_reindexDensity hfm e)
    (fun _ => hf0 _) hi

/-! ### Conditional distributions as value distributions -/

/-- **The conditional distribution of `Y` given `X = x` as a distribution on `[0, ω]`** in the sense
of Appendix A. The hypotheses concern only the slice `f (x, ·)`: it is integrable, positive and
continuous on the interior of `[0, ω]`, and zero outside `[0, ω]`. The conditioning variable `x` may
be a vector. -/
noncomputable def condValueDist {α : Type*} (f : α × ℝ → ℝ) (x : α) (ω : EReal) (hω : 0 < ω)
    (h0 : ∀ y, 0 ≤ f (x, y)) (hpos : ∀ y ∈ openSupport ω, 0 < f (x, y))
    (hzero : ∀ y, y ∉ closedSupport ω → f (x, y) = 0)
    (hc : ContinuousOn (fun y => f (x, y)) (openSupport ω))
    (hi : Integrable fun y => f (x, y)) : ValueDist :=
  have hm : 0 < condMass f x := by
    refine (integral_pos_iff_support_of_nonneg h0 hi).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (fun y hy => (hpos y hy).ne' :
      openSupport ω ⊆ Function.support fun y => f (x, y)))
    exact (isOpen_openSupport _).measure_pos _ (openSupport_nonempty hω)
  { ω := ω
    f := condDensity f x
    ω_pos := hω
    f_nonneg := fun y => div_nonneg (h0 y) hm.le
    f_pos := fun y h1 h2 => div_pos (hpos y ⟨h1, h2⟩) hm
    f_zero := fun y hy => by
      rw [condDensity, hzero y fun h => hy.elim (fun h1 => absurd h.1 (not_le.2 h1))
        fun h1 => absurd h.2 (not_le.2 h1), zero_div]
    f_cont := hc.div_const _
    f_int := hi.div_const _
    f_one := integral_condDensity hm }

/-- A value distribution whose density is the conditional density has the conditional
distribution function, and its expectations are the conditional expectations. Every
`condValueDist` is of this kind, with `hD := rfl`. -/
theorem valueDist_cond_eq {α : Type*} {f : α × ℝ → ℝ} {x : α} {D : ValueDist}
    (hD : D.f = condDensity f x) :
    D.F = condCdf f x ∧ D.mean = condMean f id x ∧
      ∀ γ : ℝ → ℝ, ∫ y, γ y ∂D.law = condMean f γ x := by
  have h : ∀ γ : ℝ → ℝ, ∫ y, γ y ∂D.law = condMean f γ x := fun γ => by
    rw [D.integral_law, hD]
    rfl
  exact ⟨funext fun y => by rw [ValueDist.F, hD]; rfl, h id, h⟩

/-- **Likelihood ratio dominance of the conditional distributions** (Krishna, p. 287, in the
language of Appendix B): if `X` (possibly a vector) and `Y` are affiliated and `x ≤ x'`, then the
distribution of `Y` given `X = x'` dominates that given `X = x` in terms of the likelihood ratio. -/
theorem likelihoodRatioDominates_of_affiliated {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {D D' : ValueDist}
    (hD : D.f = condDensity f x) (hD' : D'.f = condDensity f x') (hω : D'.ω = D.ω) :
    D'.LikelihoodRatioDominates D := by
  rw [ValueDist.likelihoodRatioDominates_iff_mul hω]
  intro y _ z _ hyz
  rw [hD, hD']
  have := condDensity_cross_le hf hf0 hx hyz.le
  linarith

/-- **All four stochastic orders** (Krishna, p. 287) for the conditional distributions of
affiliated variables, as statements about value distributions. -/
theorem condValueDist_orders_of_affiliated {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {D D' : ValueDist}
    (hD : D.f = condDensity f x) (hD' : D'.f = condDensity f x') (hω : D'.ω = D.ω) :
    D'.LikelihoodRatioDominates D ∧ D'.HazardRateDominates D ∧
      D'.ReverseHazardRateDominates D ∧ D'.FirstOrderDominates D := by
  have h := likelihoodRatioDominates_of_affiliated hf hf0 hx hD hD' hω
  exact ⟨h, h.hazardRateDominates hω, h.reverseHazardRateDominates hω,
    (h.hazardRateDominates hω).firstOrderDominates hω⟩

/-- `condValueDist_orders_of_affiliated` for the distributions constructed by `condValueDist`:
only the hypotheses that make the two conditional laws value distributions are left. -/
theorem condValueDist_likelihoodRatioDominates {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {ω : EReal} (hω : 0 < ω)
    (hpos : ∀ y ∈ openSupport ω, 0 < f (x, y)) (hpos' : ∀ y ∈ openSupport ω, 0 < f (x', y))
    (hzero : ∀ y, y ∉ closedSupport ω → f (x, y) = 0)
    (hzero' : ∀ y, y ∉ closedSupport ω → f (x', y) = 0)
    (hc : ContinuousOn (fun y => f (x, y)) (openSupport ω))
    (hc' : ContinuousOn (fun y => f (x', y)) (openSupport ω))
    (hi : Integrable fun y => f (x, y)) (hi' : Integrable fun y => f (x', y)) :
    (condValueDist f x' ω hω (fun _ => hf0 _) hpos' hzero' hc' hi').LikelihoodRatioDominates
      (condValueDist f x ω hω (fun _ => hf0 _) hpos hzero hc hi) :=
  likelihoodRatioDominates_of_affiliated hf hf0 hx rfl rfl rfl

namespace JointDist

/-- The joint density of `J` as a function on the plane. -/
def pairDensity (J : JointDist) (p : ℝ × ℝ) : ℝ := J.f p.1 p.2

/-- The conditional objects of Appendix A (`JointDist`) and of Appendix D are the same. -/
theorem cond_eq (J : JointDist) (x : ℝ) :
    condMass J.pairDensity x = J.margX x ∧
      Krishna.Foundations.condDensity J.pairDensity x = J.condDensity x ∧
      Krishna.Foundations.condMean J.pairDensity id x = J.condMean x ∧
      ∀ γ : ℝ → ℝ, Krishna.Foundations.condMean J.pairDensity γ x = J.condExpect γ x :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- **The four stochastic orders for a joint distribution** (Krishna, p. 287): if the joint density
of `J` is affiliated and `x ≤ x'` are interior points with finite marginal density, then
`F (· | x')` dominates `F (· | x)` in all four orders of Appendix B. -/
theorem condDist_orders_of_affiliated (J : JointDist) (hJ : Affiliated J.pairDensity) {x x' : ℝ}
    (hx : x ∈ openSupport J.ωX) (hx' : x' ∈ openSupport J.ωX) (hi : Integrable (J.f x))
    (hi' : Integrable (J.f x')) (hxx : x ≤ x') :
    (J.condDist x' hx' hi').LikelihoodRatioDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').HazardRateDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').ReverseHazardRateDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').FirstOrderDominates (J.condDist x hx hi) :=
  condValueDist_orders_of_affiliated hJ (fun _ => J.f_nonneg _ _) hxx rfl rfl rfl

end JointDist

/-! ### The signal structure of a joint density -/

/-- The marginal density of a measurable joint density is measurable. -/
theorem measurable_condMass {α β : Type*} [MeasurableSpace α] [MeasureSpace β]
    [SFinite (volume : Measure β)] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (condMass f) :=
  (hf.stronglyMeasurable.integral_prod_right').measurable

/-- The signals with positive marginal density. For other signals the conditional density has no
meaning. Positivity includes finiteness of the integral. -/
def positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) : Set ℝ :=
  {t | 0 < condMass (ownOthersDensity f i) t}

/-- The set of signals with positive marginal density is measurable. -/
theorem measurableSet_positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : MeasurableSet (positiveSignals f i) :=
  measurableSet_lt measurable_const (measurable_condMass (measurable_ownOthersDensity hf i))

/-- Where the marginal density is positive, the slice of the joint density is integrable. -/
theorem integrable_of_mem_positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    Integrable fun y => ownOthersDensity f i (t, y) :=
  not_imp_comm.1 integral_undef (ne_of_gt ht)

/-- The law of the profile given `X i = t`: the others' signals have the conditional density. -/
noncomputable def densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (t : ℝ) : Measure (ι → ℝ) :=
  (volume.withDensity fun y => ENNReal.ofReal (condDensity (ownOthersDensity f i) t y)).map
    fun y => joinSignal i (t, y)

/-- The conditional laws depend measurably on the signal. -/
theorem measurable_densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : Measurable (densityBelief f i) := by
  have hg := measurable_ownOthersDensity hf i
  have hd : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) =>
      ENNReal.ofReal (condDensity (ownOthersDensity f i) p.1 p.2) :=
    (hg.div ((measurable_condMass hg).comp measurable_fst)).ennreal_ofReal
  have hj : ∀ t, Measurable fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) := fun t =>
    (measurable_joinSignal i).comp measurable_prodMk_left
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ t, densityBelief f i t s = ∫⁻ y, ((joinSignal i ⁻¹' s).indicator fun p =>
      ENNReal.ofReal (condDensity (ownOthersDensity f i) p.1 p.2)) (t, y) := by
    intro t
    rw [densityBelief, Measure.map_apply (hj t) hs, withDensity_apply _ (hj t hs),
      ← lintegral_indicator (hj t hs)]
    rfl
  simp only [e]
  exact (hd.indicator (measurable_joinSignal i hs)).lintegral_prod_right'

/-- Joining a given own signal is a measurable embedding. -/
theorem measurableEmbedding_joinSignal {ι : Type*} [DecidableEq ι] (i : ι) (t : ℝ) :
    MeasurableEmbedding fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) := by
  refine ⟨fun y z h => ?_, (measurable_joinSignal i).comp measurable_prodMk_left, fun s hs => ?_⟩
  · funext j
    have := congrFun h j
    simpa using this
  · have : (fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y)) '' s =
        {x | x i = t} ∩ (fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simp, by simpa using hy⟩
      · rintro ⟨h1, h2⟩
        refine ⟨_, h2, ?_⟩
        have h3 : x i = t := h1
        rw [← h3]
        exact joinSignal_split i x
    rw [this]
    have ho : Measurable fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j :=
      measurable_pi_iff.2 fun j => measurable_pi_apply j.1
    exact (measurable_pi_apply i (measurableSet_singleton t)).inter (ho hs)

/-- The conditional law given `X i = t` as a kernel. At signals without positive marginal density,
which have probability zero, it is the unit mass at the constant profile `t`. -/
noncomputable def densityPost {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (i : ι) : ProbabilityTheory.Kernel ℝ (ι → ℝ) :=
  open Classical in
  ProbabilityTheory.Kernel.piecewise (measurableSet_positiveSignals hf i)
    ⟨densityBelief f i, measurable_densityBelief hf i⟩
    (ProbabilityTheory.Kernel.deterministic (fun t _ => t)
      (measurable_pi_iff.2 fun _ => measurable_id))

/-- The kernel at a signal with positive marginal density. -/
theorem densityPost_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    densityPost f hf i t = densityBelief f i t := by
  simp only [densityPost, ProbabilityTheory.Kernel.piecewise_apply, ht, ↓reduceIte]
  rfl

/-- The kernel at the other signals. -/
theorem densityPost_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) {i : ι} {t : ℝ} (ht : t ∉ positiveSignals f i) :
    densityPost f hf i t = Measure.dirac fun _ => t := by
  simp only [densityPost, ProbabilityTheory.Kernel.piecewise_apply, ht, ↓reduceIte,
    ProbabilityTheory.Kernel.deterministic_apply]

/-- Integrals of nonnegative functions against the conditional law. -/
theorem lintegral_densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) (t : ℝ) {h : (ι → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(densityBelief f i t) =
      ∫⁻ y, ENNReal.ofReal (condDensity (ownOthersDensity f i) t y) * h (joinSignal i (t, y)) := by
  have hj : Measurable fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) :=
    (measurable_joinSignal i).comp measurable_prodMk_left
  have hd : Measurable fun y => condDensity (ownOthersDensity f i) t y :=
    ((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _
  have hhj : Measurable fun y : {j // j ≠ i} → ℝ => h (joinSignal i (t, y)) := hh.comp hj
  rw [densityBelief, lintegral_map hh hj, lintegral_withDensity_eq_lintegral_mul _
    hd.ennreal_ofReal hhj]
  rfl

/-- **The conditional laws built from the density are conditional laws of the prior.** -/
theorem isPosterior_densityPost {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) (i : ι) :
    IsPosterior (X := fun _ : ι => ℝ) (volume.withDensity fun x => ENNReal.ofReal (f x)) i
      (densityPost f hf i) := by
  have hg := measurable_ownOthersDensity hf i
  have hg0 : ∀ p, 0 ≤ ownOthersDensity f i p := fun _ => hf0 _
  have hfi : Integrable f := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
  have hei : Measurable fun x : ι → ℝ => x i := measurable_pi_apply i
  refine ⟨⟨fun t => ?_⟩, fun t => ?_, ?_⟩
  · by_cases ht : t ∈ positiveSignals f i
    · rw [densityPost_of_mem hf ht]
      refine ⟨?_⟩
      have h := lintegral_densityBelief hf i t (h := fun _ => 1) measurable_const
      simp only [lintegral_const, one_mul, mul_one] at h
      rw [h, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_condDensity (integrable_of_mem_positiveSignals ht))
        (.of_forall fun y => condDensity_nonneg hg0 t y), integral_condDensity ht,
        ENNReal.ofReal_one]
    · rw [densityPost_of_notMem hf ht]
      infer_instance
  · have hs : MeasurableSet {x : ι → ℝ | x i = t} := hei (measurableSet_singleton t)
    by_cases ht : t ∈ positiveSignals f i
    · rw [densityPost_of_mem hf ht, densityBelief,
        ae_map_iff (measurableEmbedding_joinSignal i t).measurable.aemeasurable hs]
      exact .of_forall fun y => by simp
    · rw [densityPost_of_notMem hf ht, ae_dirac_iff hs]
  · have hT := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
    have hgi : Integrable (ownOthersDensity f i) (volume.prod volume) :=
      (hT.integrable_comp hg.aestronglyMeasurable).1
        (hfi.congr (.of_forall fun x => by simp [ownOthersDensity, joinSignal_split]))
    have hmap : (volume.withDensity fun x => ENNReal.ofReal (f x)).map (fun x : ι → ℝ => x i) =
        volume.withDensity fun t => ∫⁻ y, ENNReal.ofReal (ownOthersDensity f i (t, y)) := by
      rw [← map_fst_withDensity_prod hg.ennreal_ofReal, ← Measure.volume_eq_prod,
        ← map_ownOthers_withDensity hf i, Measure.map_map measurable_fst hT.measurable]
      rfl
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have hK : Measurable fun t => ∫⁻ x, h x ∂(densityPost f hf i t) :=
      hh.lintegral_kernel
    have hjh : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => h (joinSignal i p) :=
      hh.comp (measurable_joinSignal i)
    rw [Measure.lintegral_bind (densityPost f hf i).aemeasurable hh.aemeasurable, hmap,
      lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal.lintegral_prod_right' hK,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hh]
    have hR : ∫⁻ x, ((fun x => ENNReal.ofReal (f x)) * h) x =
        ∫⁻ t, ∫⁻ y, ENNReal.ofReal (ownOthersDensity f i (t, y)) * h (joinSignal i (t, y)) := by
      have := lintegral_own_others (fun _ : ι => (volume : Measure ℝ)) i
        (hg.ennreal_ofReal.mul hjh)
      simp only [Pi.mul_apply, ownOthersDensity, joinSignal_split] at this
      exact this
    rw [hR]
    refine lintegral_congr_ae ?_
    filter_upwards [hgi.prod_right_ae] with t hti
    have hM := ofReal_integral_eq_lintegral_ofReal hti (.of_forall fun y => hg0 (t, y))
    simp only [Pi.mul_apply]
    rw [← hM]
    have hgt : Measurable fun y => ownOthersDensity f i (t, y) := hg.comp measurable_prodMk_left
    by_cases ht : t ∈ positiveSignals f i
    · have hc : Measurable fun y => ENNReal.ofReal (condDensity (ownOthersDensity f i) t y) *
          h (joinSignal i (t, y)) :=
        (hgt.div_const _).ennreal_ofReal.mul (hjh.comp measurable_prodMk_left)
      rw [densityPost_of_mem hf ht, lintegral_densityBelief hf i t hh, ← lintegral_const_mul _ hc]
      refine lintegral_congr fun y => ?_
      have h1 : 0 ≤ ∫ y, ownOthersDensity f i (t, y) := integral_nonneg fun _ => hg0 _
      rw [← mul_assoc, ← ENNReal.ofReal_mul h1, mul_comm (∫ y, ownOthersDensity f i (t, y))]
      congr 2
      exact condDensity_mul_condMass ht y
    · have h0 : ∫ y, ownOthersDensity f i (t, y) = 0 :=
        le_antisymm (not_lt.1 ht) (integral_nonneg fun _ => hg0 _)
      rw [h0, ENNReal.ofReal_zero, zero_mul]
      have h2 := (integral_eq_zero_iff_of_nonneg (fun y => hg0 (t, y)) hti).1 h0
      refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
      filter_upwards [h2] with y hy
      simp only [Pi.zero_apply] at hy ⊢
      rw [hy, ENNReal.ofReal_zero, zero_mul]

/-- **The signal structure with joint density `f`** (Krishna, pp. 87-88 and 295-296). The beliefs of
bidder `i` with signal `t` are given by the conditional density at every `t` with positive marginal
density. -/
noncomputable def densitySignals {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) :
    SignalStructure fun _ : ι => ℝ where
  prior := volume.withDensity fun x => ENNReal.ofReal (f x)
  prior_prob := by
    have hfi : Integrable f := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf0), hf1, ENNReal.ofReal_one]
  post := densityPost f hf
  post_spec := isPosterior_densityPost hf hf0 hf1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {hf : Measurable f}
  {hf0 : ∀ x, 0 ≤ f x} {hf1 : ∫ x, f x = 1}

/-- **Expectations given `X i = t` are integrals against the conditional density**, for every `t`
with positive marginal density and every function `h` of the profile. -/
theorem integral_densitySignals_post {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) =
      ∫ y, h (joinSignal i (t, y)) * condDensity (ownOthersDensity f i) t y := by
  change ∫ x, h x ∂(densityPost f hf i t) = _
  rw [densityPost_of_mem hf ht, densityBelief, (measurableEmbedding_joinSignal i t).integral_map]
  exact integral_withDensity_ofReal_eq
    (((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _)
    (fun y => condDensity_nonneg (fun _ => hf0 _) t y) _

/-- Integrability given `X i = t`. -/
theorem integrable_densitySignals_post_iff {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) :
    Integrable h ((densitySignals f hf hf0 hf1).post i t) ↔
      Integrable fun y => h (joinSignal i (t, y)) * ownOthersDensity f i (t, y) := by
  change Integrable h (densityPost f hf i t) ↔ _
  rw [densityPost_of_mem hf ht, densityBelief,
    (measurableEmbedding_joinSignal i t).integrable_map_iff]
  refine (integrable_withDensity_ofReal_iff
    (((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _)
    (fun y => condDensity_nonneg (fun _ => hf0 _) t y) _).trans ?_
  have hm : condMass (ownOthersDensity f i) t ≠ 0 := ne_of_gt ht
  have e : (fun y => (h ∘ fun y => joinSignal i (t, y)) y *
      (ownOthersDensity f i (t, y) / condMass (ownOthersDensity f i) t)) =
      fun y => h (joinSignal i (t, y)) * ownOthersDensity f i (t, y) *
        (condMass (ownOthersDensity f i) t)⁻¹ := by
    funext y
    simp only [Function.comp_apply]
    ring
  change Integrable (fun y => (h ∘ fun y => joinSignal i (t, y)) y *
      (ownOthersDensity f i (t, y) / condMass (ownOthersDensity f i) t)) ↔ _
  rw [e]
  exact integrable_mul_const_iff (IsUnit.mk0 _ (inv_ne_zero hm)) _

/-- The same expectation as a ratio of integrals, the form in which `condMeanOn_mono` applies. -/
theorem integral_densitySignals_post_eq_condMeanOn {i : ι} {t : ℝ}
    (ht : t ∈ positiveSignals f i) (h : (ι → ℝ) → ℝ) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) =
      condMeanOn (ownOthersDensity f i) (fun p => h (joinSignal i p)) t Set.univ := by
  rw [integral_densitySignals_post ht, condMeanOn, Measure.restrict_univ, ← integral_div]
  simp only [condDensity, condMass, mul_div_assoc]

/-- On the event that the others' signals lie in `S`, for instance the event that bidder `i` wins:
`E[h(X); X₋ᵢ ∈ S | X i = t]`. -/
theorem setIntegral_densitySignals_post {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) {S : Set ({j // j ≠ i} → ℝ)} (hS : MeasurableSet S) :
    ∫ x in (fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j) ⁻¹' S, h x
        ∂((densitySignals f hf hf0 hf1).post i t) =
      ∫ y in S, h (joinSignal i (t, y)) * condDensity (ownOthersDensity f i) t y := by
  have hm : Measurable fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← integral_indicator (hm hS), integral_densitySignals_post ht, ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ S <;> simp [Set.indicator, hy]

/-- **Interim payoffs under a joint density** (Krishna, (F.1), p. 296, as used in Chapter 6): the
payoff of bidder `i` with signal `t` from the action `a` is the integral over the others' signals
`y` against their conditional density given `t`. -/
theorem interim_densitySignals {A : ι → Type*} (u : ι → (∀ j, A j) → (ι → ℝ) → ℝ)
    (α : ∀ i, ℝ → A i) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) (a : A i) :
    IncompleteGame.interim ⟨densitySignals f hf hf0 hf1, u⟩ α i t a =
      ∫ y, u i (Function.update (fun j => α j (joinSignal i (t, y) j)) i a) (joinSignal i (t, y)) *
        condDensity (ownOthersDensity f i) t y :=
  integral_densitySignals_post (hf := hf) (hf0 := hf0) (hf1 := hf1) ht _

/-- **Interim expectations are nondecreasing in the signal** (Krishna, p. 288 and (6.2)): with
affiliated signals, `E[h(X) | X i = t]` is nondecreasing in `t` for `h` nondecreasing on a
sublattice `D` that carries the signals. -/
theorem integral_densitySignals_post_mono (hfa : Affiliated f) {D : Set (ι → ℝ)}
    (hD : IsSublattice D) (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0)
    {h : (ι → ℝ) → ℝ} (hh : MonotoneOn h D) (hhm : Measurable h) {i : ι} {t t' : ℝ}
    (ht : t ∈ positiveSignals f i) (ht' : t' ∈ positiveSignals f i) (htt : t ≤ t')
    (hi : Integrable h ((densitySignals f hf hf0 hf1).post i t))
    (hi' : Integrable h ((densitySignals f hf hf0 hf1).post i t')) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) ≤
      ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t') := by
  rw [integral_densitySignals_post_eq_condMeanOn ht, integral_densitySignals_post_eq_condMeanOn ht']
  have jsup : ∀ p q, joinSignal i (p ⊔ q) = joinSignal i p ⊔ joinSignal i q := fun p q => by
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]
  have jinf : ∀ p q, joinSignal i (p ⊓ q) = joinSignal i p ⊓ joinSignal i q := fun p q => by
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]
  have jmono : ∀ p q, p ≤ q → joinSignal i p ≤ joinSignal i q := fun p q hpq => by
    rw [← sup_eq_right, ← jsup, sup_eq_right.2 hpq]
  refine condMeanOn_mono (affiliatedLaw_volume_pi _) (hfa.ownOthersDensity i)
    (measurable_ownOthersDensity hf i) (fun _ => hf0 _) (D := joinSignal i ⁻¹' D)
    ⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩ (measurable_joinSignal i hDm)
    (fun p hp => hfD _ hp) (fun p hp q hq hpq => hh hp hq (jmono p q hpq))
    (hhm.comp (measurable_joinSignal i)) htt .univ .univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) ?_ ?_ ?_ ?_
  · rw [Set.mem_preimage, jsup]
    exact hD.supClosed hp hq
  · rw [Set.mem_preimage, jinf]
    exact hD.infClosed hp hq
  · simpa using (integrable_densitySignals_post_iff ht h).1 hi
  · simpa using (integrable_densitySignals_post_iff ht' h).1 hi'
  · simpa [condMass, positiveSignals] using ht
  · simpa [condMass, positiveSignals] using ht'

/-- **The law of the highest signal of the others given `X i = t`** (Krishna, p. 88, `G(· | x)` and
`g(· | x)`), for a symmetric joint density: it has the conditional density `g(· | t)` computed from
the joint density of `(X₁, Y₁)`, for every `t` with positive marginal density. -/
theorem map_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    ((densitySignals f hf hf0 hf1).post i t).map
        (fun x => orderStat 1 fun j : {j // j ≠ i} => x j) =
      volume.withDensity fun s =>
        ENNReal.ofReal (condDensity (firstOrderStatDensity (reindexDensity e f)) t s) := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hi := integrable_of_mem_positiveSignals ht
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have hF := (measurable_firstOrderStatDensity (measurable_reindexDensity hf e)).comp
    (measurable_prodMk_left (x := t))
  have hc := condMass_firstOrderStatDensity hf hf0 hs e i hi
  have hm : 0 < condMass (ownOthersDensity f i) t := ht
  have div : ∀ a : ℝ, ENNReal.ofReal (a / condMass (ownOthersDensity f i) t) =
      ENNReal.ofReal (condMass (ownOthersDensity f i) t)⁻¹ * ENNReal.ofReal a := fun a => by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), div_eq_inv_mul]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  change ∫⁻ s, h s ∂((densityPost f hf i t).map _) = _
  have hhY : Measurable fun x : ι → ℝ => h (orderStat 1 fun j : {j // j ≠ i} => x j) := hh.comp hY
  have hFc : Measurable fun s =>
      ENNReal.ofReal (condDensity (firstOrderStatDensity (reindexDensity e f)) t s) :=
    (hF.div_const _).ennreal_ofReal
  rw [densityPost_of_mem hf ht, lintegral_map hh hY, lintegral_densityBelief hf i t hhY,
    lintegral_withDensity_eq_lintegral_mul _ hFc hh]
  have h1 := lintegral_orderStat_one_others hf hf0 hs e i hi hh
  have mL : Measurable fun y => ENNReal.ofReal (ownOthersDensity f i (t, y)) *
      h (orderStat 1 y) :=
    ((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).ennreal_ofReal.mul
      (hh.comp measurable_orderStat_one_others)
  have mR : Measurable fun s =>
      ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) (t, s)) * h s :=
    hF.ennreal_ofReal.mul hh
  have h2 := congrArg (ENNReal.ofReal (condMass (ownOthersDensity f i) t)⁻¹ * ·) h1
  rw [← lintegral_const_mul _ mL, ← lintegral_const_mul _ mR] at h2
  refine Eq.trans (lintegral_congr fun y => ?_) (h2.trans (lintegral_congr fun s => ?_))
  · simp only [joinSignal_others]
    rw [condDensity, div, mul_assoc]
  · simp only [Pi.mul_apply, condDensity]
    rw [hc, div, mul_assoc]

/-- `E[φ(Y₁) | X i = t]` is `condMean` of the joint density of `(X₁, Y₁)`. -/
theorem integral_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    ∫ x, φ (orderStat 1 fun j : {j // j ≠ i} => x j) ∂((densitySignals f hf hf0 hf1).post i t) =
      condMean (firstOrderStatDensity (reindexDensity e f)) φ t := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have h := integral_map (μ := (densitySignals f hf hf0 hf1).post i t) hY.aemeasurable
    (f := φ) hφ.aestronglyMeasurable
  rw [← h, map_orderStat_one_densitySignals_post hs e ht]
  exact integral_withDensity_ofReal_eq (((measurable_firstOrderStatDensity
    (measurable_reindexDensity hf e)).comp measurable_prodMk_left).div_const _)
    (fun s => condDensity_nonneg (firstOrderStatDensity_nonneg fun _ => hf0 _) t s) φ

/-- `G(y | t) = P(Y₁ ≤ y | X i = t)` is `condCdf` of the joint density of `(X₁, Y₁)`. -/
theorem measureReal_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) (y : ℝ) :
    ((densitySignals f hf hf0 hf1).post i t).real
        {x | orderStat 1 (fun j : {j // j ≠ i} => x j) ≤ y} =
      condCdf (firstOrderStatDensity (reindexDensity e f)) t y := by
  have h := integral_orderStat_one_densitySignals_post (hf := hf) (hf0 := hf0) (hf1 := hf1) hs e ht
    (φ := (Set.Iic y).indicator 1) (measurable_one.indicator measurableSet_Iic)
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have hset : MeasurableSet {x : ι → ℝ | orderStat 1 (fun j : {j // j ≠ i} => x j) ≤ y} :=
    hY measurableSet_Iic
  rw [condCdf, ← integral_indicator measurableSet_Iic, ← integral_indicator_one hset]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hsy : s ∈ Set.Iic y
    · simp [hsy]
    · simp [hsy]

/-! ### An instance -/

/-- The density `(4/5)(1 + x₀ x₁)` on the unit square, as a density of a profile of two signals. -/
noncomputable def pairSquareDensity (x : Fin 2 → ℝ) : ℝ := squareDensity (x 0, x 1)

/-- `squareDensity` does not depend on the order of its arguments. -/
theorem squareDensity_swap (a b : ℝ) : squareDensity (b, a) = squareDensity (a, b) := by
  have h : (b, a) ∈ unitSquare ↔ (a, b) ∈ unitSquare := and_comm
  by_cases hs : (a, b) ∈ unitSquare
  · rw [squareDensity, Set.indicator_of_mem hs, Set.indicator_of_mem (h.2 hs)]
    ring
  · rw [squareDensity, Set.indicator_of_notMem hs, Set.indicator_of_notMem (h.not.2 hs)]

/-- **The hypotheses on the joint density hold for a density with dependent signals**: it is
affiliated, measurable, nonnegative, symmetric, and integrates to one. -/
theorem pairSquareDensity_spec :
    Affiliated pairSquareDensity ∧ Measurable pairSquareDensity ∧ (∀ x, 0 ≤ pairSquareDensity x) ∧
      SymmetricDensity pairSquareDensity ∧ ∫ x, pairSquareDensity x = 1 := by
  refine ⟨affiliated_squareDensity.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl)
    fun _ _ => rfl, measurable_squareDensity.comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)), fun _ => squareDensity_nonneg _,
    fun σ x => ?_, ?_⟩
  · have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
    have h : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [pairSquareDensity, h0, h1]
    · simp only [pairSquareDensity, h0, h1]
      exact squareDensity_swap _ _
  · rw [← integral_squareDensity]
    exact (volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding squareDensity

/-- Every signal in `[0, 1]` has positive marginal density in this example, for both bidders. -/
theorem mem_positiveSignals_pairSquareDensity (i : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ positiveSignals pairSquareDensity i := by
  have hcard : Fintype.card {j // j ≠ i} = 1 := by simp
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have e : ∀ y : {j // j ≠ i} → ℝ,
      ownOthersDensity pairSquareDensity i (t, y) = squareDensity (t, y default) := by
    intro y
    have hd : ∀ j : {j // j ≠ i}, y j = y default := fun j => by rw [Subsingleton.elim j default]
    fin_cases i
    · simp [ownOthersDensity, pairSquareDensity, joinSignal, hd]
    · simp only [ownOthersDensity, pairSquareDensity, joinSignal, hd]
      exact squareDensity_swap _ _
  have h1 : condMass (ownOthersDensity pairSquareDensity i) t = condMass squareDensity t := by
    simp only [condMass, e]
    have h := (volume_preserving_funUnique {j // j ≠ i} ℝ).integral_comp
      (MeasurableEquiv.funUnique _ _).measurableEmbedding fun s => squareDensity (t, s)
    convert h
    rfl
  rw [positiveSignals, Set.mem_ofPred_eq, h1, condMass_squareDensity ht]
  linarith [ht.1]

end Krishna.Foundations
