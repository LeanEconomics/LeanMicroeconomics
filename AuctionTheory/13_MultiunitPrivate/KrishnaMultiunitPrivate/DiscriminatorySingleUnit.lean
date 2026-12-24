/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.ConditionalMeanBid
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import KrishnaMultiunitPrivate.FlatDemands
import KrishnaMultiunitPrivate.SingleUnitUniform

/-!
# The discriminatory auction with single-unit demand

Krishna, *Auction Theory*, §13.5.2 (p. 200): `N` symmetric bidders, each with use for one unit, and
`K < N` units.

* `competing_single`: the bid to be defeated for the first unit is the `K`-th highest bid of the
  rivals.
* `claim_13_single_discriminatory`: bidding `E[Y_K | Y_K < x]`, where `Y_K` is the `K`-th highest of
  `N - 1` values, is an equilibrium; all bid vectors with `K` bids are allowed as deviations.
* `claim_13_single_discriminatory_efficient`: this equilibrium is efficient.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- An increasing function of the `k`-th highest value is the `k`-th highest value of the
function. -/
theorem orderStat_comp_monotone {κ : Type*} [Fintype κ] {g : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card κ) {x : κ → ℝ} (h0 : ∀ j, 0 ≤ x j) (hg : MonotoneOn g (Set.Ici 0)) :
    orderStat k (fun j => g (x j)) = g (orderStat k x) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩]
  exact orderStat_eq_of_antitone (x := fun j => g (x j)) e
    (fun i j hij => hg (h0 _) (h0 _) (he hij)) ⟨m, by omega⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

omit [DecidableEq ι] in
theorem card_rivals [DecidableEq ι] (i : ι) : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  simp

/-- If every rival bids for one unit only and there are at least `K` rivals, the bid that has to be
defeated for the first unit is the `K`-th highest bid of the rivals. -/
theorem competing_single [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (b : ι → {b : ℝ // 0 ≤ b}) (i : ι) :
    competing (fun j => (oneUnitBid K (b j)).1) i (Fin.rev ⟨0, hK⟩) =
      orderStat K fun j : {j // j ≠ i} => (b j).1 := by
  have hc := card_rivals i
  have hK' : ((Fin.rev (⟨0, hK⟩ : Fin K) : Fin K) : ℕ) + 1 = K := by
    rw [Fin.val_rev]; change K - (0 + 1) + 1 = K; omega
  have hcard : ∀ y : ℝ, 0 ≤ y →
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y < (oneUnitBid K (b c.1)).1 c.2).card =
        (Finset.univ.filter fun j : {j // j ≠ i} => y < (b j).1).card := fun y hy => by
    refine (Finset.card_bij (fun j _ => (j, (⟨0, hK⟩ : Fin K))) (fun j hj => ?_)
      (fun j _ j' _ h => congrArg Prod.fst h) fun c hc => ?_).symm
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2.trans_eq (oneUnitBid_first (f := ⟨0, hK⟩) rfl (b j)).symm⟩
    · rw [Finset.mem_filter] at hc
      have h1 : (c.2 : ℕ) = 0 := by
        by_contra h
        have h2 := hc.2
        rw [oneUnitBid_zero _ _ h] at h2
        exact absurd h2 (not_lt.2 hy)
      refine ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl (Fin.ext h1.symm)⟩
      exact hc.2.trans_eq (oneUnitBid_first h1 _)
  have hiff : ∀ y : ℝ, 0 ≤ y →
      (competing (fun j => (oneUnitBid K (b j)).1) i (Fin.rev ⟨0, hK⟩) ≤ y ↔
      orderStat K (fun j : {j // j ≠ i} => (b j).1) ≤ y) := fun y hy => by
    unfold competing
    rw [hK', orderStat_le_iff (by omega) (le_card_rivalBids i), orderStat_le_iff (by omega)
      (by omega), hcard y hy]
  have h1 : 0 ≤ orderStat K fun j : {j // j ≠ i} => (b j).1 := by
    obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (b j).1
    rw [hj]; exact (b j).2
  exact le_antisymm ((hiff _ h1).2 le_rfl)
    ((hiff _ (competing_nonneg (fun j => (oneUnitBid K (b j)).2.2) i _)).1 le_rfl)

variable (ν : Measure {b : ℝ // 0 ≤ b}) [IsProbabilityMeasure ν]

/-- The distribution of `Y_K`, the `K`-th highest of `n` independent draws from `ν`. -/
noncomputable def kthLaw (n K : ℕ) : Measure ℝ := orderStatLaw (ν.map (↑)) n K

omit [DecidableEq ι] in
theorem kthLaw_eq [DecidableEq ι] (i : ι) (K : ℕ) : kthLaw ν (Fintype.card ι - 1) K =
    (Measure.pi fun _ : ι => ν).map fun x => orderStat K fun j : {j // j ≠ i} => (x j).1 := by
  have hp : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  rw [kthLaw, ← map_orderStat_pi _ (card_rivals i)]
  have h1 : MeasurePreserving (fun (x : ι → {b : ℝ // 0 ≤ b}) (j : {j // j ≠ i}) => (x j).1)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν.map (↑)) :=
    (measurePreserving_pi _ _ fun _ : {j // j ≠ i} =>
      measurable_subtype_coe.measurePreserving ν).comp
        (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν)
          fun j => j ≠ i))
  rw [← h1.map_eq, Measure.map_map (measurable_orderStat K) h1.measurable]
  rfl

theorem isProbabilityMeasure_kthLaw (n K : ℕ) : IsProbabilityMeasure (kthLaw ν n K) :=
  have : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  isProbabilityMeasure_orderStatLaw _ n K

omit [DecidableEq ι] in
/-- `Y_K` is nonnegative. -/
theorem kthLaw_nonneg [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) :
    ∀ᵐ y ∂(kthLaw ν (Fintype.card ι - 1) K), 0 ≤ y := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  rw [kthLaw_eq ν i, ae_map_iff hm.aemeasurable measurableSet_Ici]
  refine ae_of_all _ fun x => ?_
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
    fun j : {j // j ≠ i} => (x j).1
  rw [hj]; exact (x j).2

omit [DecidableEq ι] in
/-- `Y_K` has no mass points if the values have none. -/
theorem kthLaw_noAtoms [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) : NullSingletonClass (kthLaw ν (Fintype.card ι - 1) K) := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  refine ⟨fun z => ?_⟩
  rw [kthLaw_eq ν i, Measure.map_apply hm (measurableSet_singleton z)]
  refine measure_mono_null (t := ⋃ j : ι, {x | (x j).1 = z}) (fun x hx => ?_)
    (measure_iUnion_null fun j => ?_)
  · obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (x j).1
    exact Set.mem_iUnion.2 ⟨j, hj.symm.trans hx⟩
  · exact (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.preimage_null (hν z)

omit [DecidableEq ι] in
/-- If a value has positive probability of being in `[y, x)`, so has `Y_K`. -/
theorem kthLaw_pos [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) {x y : ℝ}
    (h : 0 < ν {t | t.1 ∈ Set.Ico y x}) :
    0 < kthLaw ν (Fintype.card ι - 1) K (Set.Ico y x) := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  rw [kthLaw_eq ν i, Measure.map_apply hm measurableSet_Ico]
  have h1 : 0 < Measure.pi (fun _ : ι => ν) (Set.univ.pi fun _ => {t | t.1 ∈ Set.Ico y x}) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => h.ne')
  refine h1.trans_le (measure_mono fun u hu => ?_)
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
    fun j : {j // j ≠ i} => (u j).1
  change (orderStat K fun j : {j // j ≠ i} => (u j).1) ∈ Set.Ico y x
  rw [hj]
  exact hu j (Set.mem_univ _)

/-! ### The equilibrium -/

/-- The bid `E[Y_K | Y_K < x]`, where `Y_K` is the `K`-th highest of the `N - 1` other values. -/
noncomputable def kthMeanBid (N K : ℕ) (x : {b : ℝ // 0 ≤ b}) : {b : ℝ // 0 ≤ b} :=
  ⟨max (conditionalMean (kthLaw ν (N - 1) K) x.1) 0, le_max_right _ _⟩

omit [DecidableEq ι] in
theorem kthMeanBid_eq [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (x : {b : ℝ // 0 ≤ b}) : (kthMeanBid ν (Fintype.card ι) K x).1 =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K) x.1 := by
  classical
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  exact max_eq_left (conditionalMean_mem (kthLaw_nonneg ν hK hN) x.2).1

theorem measurable_oneUnitBid : Measurable (oneUnitBid K) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun k => by
    by_cases hk : (k : ℕ) < 1
    · simpa only [hk, ↓reduceIte] using measurable_subtype_coe
    · simpa only [hk, ↓reduceIte] using measurable_const)

omit [DecidableEq ι] in
theorem measurable_kthMeanBid [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) :
    Measurable (kthMeanBid ν (Fintype.card ι) K) := by
  classical
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have h1 : Measurable fun y : ℝ => conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (max y 0) :=
    Monotone.measurable fun y z hyz => conditionalMean_mono (kthLaw_nonneg ν hK hN)
      (le_max_right _ _) (max_le_max hyz le_rfl)
  refine Measurable.subtype_mk ?_
  have h2 : (fun x : {b : ℝ // 0 ≤ b} =>
      max (conditionalMean (kthLaw ν (Fintype.card ι - 1) K) x.1) 0) = fun x =>
        max (conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (max x.1 0)) 0 :=
    funext fun x => by rw [max_eq_left x.2]
  rw [h2]
  exact (h1.comp measurable_subtype_coe).max measurable_const

/-- The first bid to be defeated has the distribution of `E[Y_K | Y_K < y]` at `y = Y_K`. -/
theorem kthMeanBid_rival [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) (i : ι)
    (x : ι → {b : ℝ // 0 ≤ b}) :
    rivalBid (fun _ : ι => fun t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
        (Fin.rev ⟨0, hK⟩) x =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K)
        (orderStat K fun j : {j // j ≠ i} => (x j).1) := by
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hc := card_rivals i
  unfold rivalBid
  rw [competing_single hK hN (fun j => kthMeanBid ν (Fintype.card ι) K (x j)) i]
  simp only [kthMeanBid_eq ν hK hN]
  exact orderStat_comp_monotone (by omega) (by omega) (fun j => (x j).2)
    fun a ha b _ hab => conditionalMean_mono (kthLaw_nonneg ν hK hN) ha hab

/-- **p. 200** (Krishna), §13.5.2: `N` bidders with use for one unit draw their values independently
from one distribution without mass points, and `K < N` units are sold. Then bidding
`β(x) = E[Y_K | Y_K < x]` for one unit is a symmetric equilibrium of the discriminatory auction. It
is optimal for every value among all bid vectors. -/
theorem claim_13_single_discriminatory [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
      fun _ => oneUnitBid K).IsBNE
        fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) := by
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  set L := kthLaw ν (Fintype.card ι - 1) K with hL
  set β : ι → {b : ℝ // 0 ≤ b} → BidVec K :=
    fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) with hβdef
  have hβ : ∀ i, Measurable (β i) := fun _ =>
    measurable_oneUnitBid.comp (measurable_kthMeanBid ν hK hN)
  intro i t a
  set f : Fin K := ⟨0, hK⟩ with hf
  have hval : ∀ _ : ι, Measurable (oneUnitBid K) := fun _ => measurable_oneUnitBid
  have hm := measurable_rivalBid hβ i (Fin.rev f)
  have hY : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  -- events in terms of `Y_K`
  have hev : ∀ s : Set ℝ, MeasurableSet s → (Measure.pi fun _ : ι => ν).real
      {x | orderStat K (fun j : {j // j ≠ i} => (x j).1) ∈ s} = L.real s := fun s hs => by
    rw [hL, kthLaw_eq ν i, measureReal_def, measureReal_def,
      Measure.map_apply hY hs]
    rfl
  have g := integral_bidGain (P := Measure.pi fun _ : ι => ν) hm
  have u := integral_unitTie (P := Measure.pi fun _ : ι => ν) hm
  have hx0 : ∀ k : Fin K, (k : ℕ) ≠ 0 → (oneUnitBid K t).1 k = 0 := oneUnitBid_zero t
  have hxf : (oneUnitBid K t).1 f = t.1 := oneUnitBid_first rfl t
  have hbf : (β i t).1 f = conditionalMean L t.1 :=
    (oneUnitBid_first rfl _).trans (kthMeanBid_eq ν hK hN t)
  have hmem := conditionalMean_mem h0 t.2
  -- the equilibrium payoff
  have hlow : L.real (Set.Iio t.1) * (t.1 - conditionalMean L t.1) ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).interim β i t (β i t) := by
    rw [interim_eq_integral discriminatory_isMeasurable _ hval hβ]
    refine le_trans ?_ (integral_mono (g ((oneUnitBid K t).1 f) ((β i t).1 f)).1
      (integrable_discriminatory_payoff _ hβ i _ (β i t)) fun x => ?_)
    · rw [(g _ _).2, hxf, hbf]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hmem.2)
      rw [← hev _ measurableSet_Iio]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      have h1 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ z,
          (orderStat K fun j : {j // j ≠ i} => (x j).1) < z →
          0 < L (Set.Ico (orderStat K fun j : {j // j ≠ i} => (x j).1) z) := by
        have h2 := ae_interval_pos (L := L)
        rw [hL, kthLaw_eq ν i] at h2
        rw [hL, kthLaw_eq ν i]
        exact ae_of_ae_map hY.aemeasurable h2
      filter_upwards [h1] with x hx (hlt : orderStat K _ < t.1)
      have h3 : 0 ≤ orderStat K fun j : {j // j ≠ i} => (x j).1 := by
        have hc := card_rivals i
        obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
          fun j : {j // j ≠ i} => (x j).1
        rw [hj]; exact (x j).2
      exact (kthMeanBid_rival ν hK hN i x).trans_lt
        (conditionalMean_lt h0 h3 hlt.le (hx _ hlt))
    · have h1 := le_discriminatory_payoff_units (bidsWith_antitone (playAt β x) i (β i t)) i
        (x := (oneUnitBid K t).1) fun l _ => by
          rw [bidsWith_self]
          by_cases hl : (l : ℕ) = 0
          · rw [show l = f from Fin.ext hl, hxf, hbf]; exact hmem.2
          · rw [hx0 l hl]; exact (oneUnitBid_zero _ l hl).le
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.sum_eq_single f]
      · rw [competing_bidsWith, bidsWith_self]
      · intro l _ hl
        have hl0 : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
        have h2 : (β i t).1 l = 0 := oneUnitBid_zero _ l hl0
        rw [bidsWith_self, hx0 l hl0, h2, bidGain, sub_self, ite_self]
      · exact fun h => absurd (Finset.mem_univ f) h
  refine le_trans ?_ hlow
  -- every other bid vector
  have hub : ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
      fun _ => oneUnitBid K).interim β i t a ≤
      (Measure.pi fun _ : ι => ν).real {x | rivalBid β i (Fin.rev f) x < a.1 f} * (t.1 - a.1 f) +
      (Measure.pi fun _ : ι => ν).real {x | rivalBid β i (Fin.rev f) x = a.1 f} *
        max (t.1 - a.1 f) 0 := by
    rw [interim_eq_integral discriminatory_isMeasurable _ hval hβ, ← hxf, ← (g _ _).2,
      ← (u _ _).2, ← integral_add (g _ _).1 (u _ _).1]
    refine integral_mono (integrable_discriminatory_payoff _ hβ i _ a)
      ((g _ _).1.add (u _ _).1) fun x => ?_
    refine (discriminatory_payoff_le_units (bidsWith_antitone (playAt β x) i a) i _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
    refine (add_le_add le_rfl (Finset.sum_nonpos fun l hl => ?_)).trans_eq (add_zero _) |>.trans ?_
    · have hl0 : (l : ℕ) ≠ 0 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
      rw [bidsWith_self, hx0 l hl0, bidGain, unitTie, zero_sub, max_eq_right
        (neg_nonpos.2 (a.2.2 l)), ite_self, add_zero]
      split_ifs
      exacts [neg_nonpos.2 (a.2.2 l), le_rfl]
    · rw [competing_bidsWith, bidsWith_self]
  refine hub.trans ?_
  rcases le_or_gt (a.1 f) t.1 with h | h
  · rw [max_eq_left (sub_nonneg.2 h), ← add_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h))
      (conditionalMean_optimal h0 t.2 h)
    have hd : Disjoint {x | rivalBid β i (Fin.rev f) x < a.1 f}
        {x | rivalBid β i (Fin.rev f) x = a.1 f} :=
      Set.disjoint_left.2 fun x (h1 : rivalBid β i (Fin.rev f) x < a.1 f)
        (h2 : rivalBid β i (Fin.rev f) x = a.1 f) => h1.ne h2
    have he : MeasurableSet {x | rivalBid β i (Fin.rev f) x = a.1 f} :=
      hm (measurableSet_singleton _)
    rw [← measureReal_union hd he]
    have hAe : MeasurableSet {y : ℝ | 0 ≤ y ∧ conditionalMean L y ≤ a.1 f} := by
      have h5 : {y : ℝ | 0 ≤ y ∧ conditionalMean L y ≤ a.1 f} =
          Set.Ici 0 ∩ {y | conditionalMean L (max y 0) ≤ a.1 f} := by
        ext y
        refine and_congr_right fun (hy : 0 ≤ y) => ?_
        rw [Set.mem_ofPred_eq, max_eq_left hy]
      rw [h5]
      refine measurableSet_Ici.inter (measurableSet_le (Monotone.measurable fun y z hyz => ?_)
        measurable_const)
      exact conditionalMean_mono h0 (le_max_right _ _) (max_le_max hyz le_rfl)
    rw [← hev _ hAe]
    refine measureReal_mono fun x hx => ?_
    have h6 : rivalBid β i (Fin.rev f) x ≤ a.1 f := by
      rcases hx with hx | hx
      · exact le_of_lt hx
      · exact le_of_eq hx
    refine ⟨?_, (kthMeanBid_rival ν hK hN i x).symm.trans_le h6⟩
    have hc := card_rivals i
    obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (x j).1
    rw [hj]; exact (x j).2
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (by linarith)).trans
      (mul_nonneg measureReal_nonneg (sub_nonneg.2 hmem.2))

/-- **p. 200** (Krishna), §13.5.2: "since all bidders follow the same strategy, the `K` highest bids
come from bidders with the `K` highest values; so with single-unit demand, the auction is
efficient", almost surely and for every way of breaking ties. -/
theorem claim_13_single_discriminatory_efficient [Nontrivial ι] (hK : 0 < K)
    (hN : K < Fintype.card ι) (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ S : Finset (ι × Fin K),
      IsWinning (fun j => (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K (x j))).1) S →
        IsEfficientAlloc (fun j => (oneUnitBid K (x j)).1) (units S) := by
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  have hp : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hna : NullSingletonClass (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) := ⟨fun z => by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton z)]
    exact hν z⟩
  -- almost surely higher values lead to higher bids
  have h1 : ∀ᵐ t ∂ν, 0 < t.1 ∧ ∀ z, t.1 < z → 0 < ν {s | s.1 ∈ Set.Ico t.1 z} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hν 0),
      ae_of_ae_map measurable_subtype_coe.aemeasurable
        (ae_interval_pos (L := ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)))] with t ht0 ht
    refine ⟨lt_of_le_of_ne t.2 (Ne.symm ht0), fun z hz => ?_⟩
    have h2 := ht z hz
    rwa [Measure.map_apply measurable_subtype_coe measurableSet_Ico] at h2
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ j, 0 < (x j).1 ∧
      ∀ z, (x j).1 < z → 0 < ν {s | s.1 ∈ Set.Ico (x j).1 z} := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ j,
      0 < ν {s | s.1 ∈ Set.Ico 0 (x j).1} := by
    have h4 : ν {t | ν {s | s.1 ∈ Set.Ico 0 t.1} = 0} = 0 := by
      have h5 := cdf_zero_null (P := ν) measurable_subtype_coe hν
      refine measure_mono_null (fun t ht => ?_) h5
      have ht' : ν {s | s.1 ∈ Set.Ico 0 t.1} = 0 := ht
      refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun s (hs : s.1 ≤ t.1) => ?_)
        (measure_union_null ht' (hν t.1)))
      exact (lt_or_eq_of_le hs).imp (fun h => ⟨s.2, h⟩) id
    exact ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.ae
        ((measure_eq_zero_iff_ae_notMem.1 h4).mono fun t ht => pos_iff_ne_zero.2 ht)
  filter_upwards [h2, h3] with x hx hx' S hS
  have hbid : ∀ j, (kthMeanBid ν (Fintype.card ι) K (x j)).1 =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (x j).1 := fun j =>
    kthMeanBid_eq ν hK hN (x j)
  have hpos : ∀ j, 0 < (kthMeanBid ν (Fintype.card ι) K (x j)).1 := fun j => by
    rw [hbid]
    exact (conditionalMean_mem h0 le_rfl).1.trans_lt
      (conditionalMean_lt h0 le_rfl (x j).2 (kthLaw_pos ν hK hN (hx' j)))
  have hW : IsWinning (fun j => (oneUnitBid K (x j)).1) S := by
    refine ⟨hS.card, fun s hs t ht => ?_⟩
    have h4 := hS.le s hs t ht
    by_cases ht0 : (t.2 : ℕ) = 0
    · rw [oneUnitBid_first ht0] at h4
      by_cases hs0 : (s.2 : ℕ) = 0
      · rw [oneUnitBid_first hs0, hbid, hbid] at h4
        rw [oneUnitBid_first ht0, oneUnitBid_first hs0]
        refine not_lt.1 fun hlt => absurd h4 (not_le.2 ?_)
        exact conditionalMean_lt h0 (x s.1).2 hlt.le
          (kthLaw_pos ν hK hN ((hx s.1).2 _ hlt))
      · rw [oneUnitBid_zero _ _ hs0] at h4
        exact absurd h4 (not_le.2 (hpos t.1))
    · rw [oneUnitBid_zero _ _ ht0]
      exact (oneUnitBid K (x s.1)).2.2 _
  exact hW.isEfficientAlloc (fun j => (oneUnitBid K (x j)).2.1) fun j => (oneUnitBid K (x j)).2.2

end Krishna.MultiunitPrivate
