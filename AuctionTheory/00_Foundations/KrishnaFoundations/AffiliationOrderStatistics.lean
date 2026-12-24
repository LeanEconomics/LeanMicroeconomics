/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationMarginals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affiliation of a signal and the order statistics of the others

Krishna, *Auction Theory*, Appendix D, p. 286 (and Chapter 6, p. 88). With `n = m + 1` variables
`X₁, ..., Xₙ`, indexed from `0`, let `Y₁ ≥ ... ≥ Yₘ` be the others in decreasing order.

* `orderStatDensity f`: the function `m! f (x, y₁, ..., yₘ)` for `y₁ ≥ ... ≥ yₘ`, and `0` otherwise.
* `affiliated_orderStatDensity`: it is affiliated when `f` is.
* `map_orderStat_withDensity`: for symmetric `f` it is the joint density of `X₁, Y₁, ..., Yₘ`,
  for any function `s` that lists the coordinates in decreasing order (`IsDecreasingSort s`).
* `firstOrderStatDensity`: the joint density of `X₁` and `Y₁`, which is affiliated.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

/-- The function `s` lists the coordinates of each vector in decreasing order. -/
def IsDecreasingSort {m : ℕ} (s : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ y, Antitone (s y) ∧ ∃ σ : Equiv.Perm (Fin m), s y = y ∘ σ

/-- The coordinates of `y` in decreasing order: the order statistics `y₁ ≥ y₂ ≥ ... ≥ yₘ`. -/
noncomputable def decreasingSort {m : ℕ} (y : Fin m → ℝ) : Fin m → ℝ :=
  y ∘ Tuple.sort fun i => -y i

/-- `decreasingSort` lists the coordinates in decreasing order. -/
theorem isDecreasingSort_decreasingSort (m : ℕ) : IsDecreasingSort (decreasingSort (m := m)) := by
  refine fun y => ⟨fun i j hij => ?_, _, rfl⟩
  have := Tuple.monotone_sort (fun i => -y i) hij
  simpa [decreasingSort] using this

/-- Two decreasing rearrangements of a vector are equal. -/
theorem antitone_rearrangement_unique {m : ℕ} {y : Fin m → ℝ} {σ τ : Equiv.Perm (Fin m)}
    (hσ : Antitone (y ∘ σ)) (hτ : Antitone (y ∘ τ)) : y ∘ σ = y ∘ τ := by
  have := Tuple.unique_monotone (f := fun i => -y i) (σ := σ) (τ := τ)
    (fun i j h => neg_le_neg (hσ h)) fun i j h => neg_le_neg (hτ h)
  funext i
  simpa using congrFun this i

/-- A decreasing sort does nothing to a decreasing vector. -/
theorem IsDecreasingSort.eq_self {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ} (hs : IsDecreasingSort s)
    {y : Fin m → ℝ} (hy : Antitone y) : s y = y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  rw [hσ] at h ⊢
  exact antitone_rearrangement_unique (τ := 1) h (by simpa using hy)

/-- A decreasing sort does not depend on the order of the coordinates. -/
theorem IsDecreasingSort.comp_perm {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ}
    (hs : IsDecreasingSort s) (y : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : s (y ∘ τ) = s y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  obtain ⟨h', σ', hσ'⟩ := hs (y ∘ τ)
  rw [hσ] at h ⊢
  rw [hσ'] at h' ⊢
  exact antitone_rearrangement_unique (y := y) (σ := τ * σ') (τ := σ)
    (by simpa [Function.comp_assoc] using h') h

/-- The set of decreasing vectors is closed. -/
theorem measurableSet_antitone (m : ℕ) : MeasurableSet {y : Fin m → ℝ | Antitone y} := by
  have : {y : Fin m → ℝ | Antitone y} = ⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {y | y j ≤ y i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

/-- The set of decreasing vectors is a sublattice. -/
theorem isSublattice_antitone (m : ℕ) : IsSublattice {y : Fin m → ℝ | Antitone y} :=
  ⟨fun _ hx _ hy _ _ h => sup_le_sup (hx h) (hy h), fun _ hx _ hy _ _ h => inf_le_inf (hx h) (hy h)⟩

/-- Every decreasing sort is measurable. -/
theorem IsDecreasingSort.measurable {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ}
    (hs : IsDecreasingSort s) : Measurable s := by
  have mp : ∀ σ : Equiv.Perm (Fin m), Measurable fun y : Fin m → ℝ => y ∘ σ := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  intro B hB
  have : s ⁻¹' B = ⋃ σ : Equiv.Perm (Fin m),
      ((fun y => y ∘ σ) ⁻¹' {y | Antitone y} ∩ (fun y => y ∘ σ) ⁻¹' B) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    obtain ⟨h, σ, hσ⟩ := hs y
    constructor
    · intro hy
      exact ⟨σ, hσ ▸ h, hσ ▸ hy⟩
    · rintro ⟨τ, h1, h2⟩
      rw [hσ] at h ⊢
      rwa [antitone_rearrangement_unique h h1]
  rw [this]
  exact .iUnion fun σ => (mp σ (measurableSet_antitone m)).inter (mp σ hB)

/-- Ties have probability zero under Lebesgue measure. -/
theorem ae_injective_pi (m : ℕ) : ∀ᵐ y : Fin m → ℝ, Function.Injective y := by
  have h : ∀ i j : Fin m, i ≠ j → ∀ᵐ y : Fin m → ℝ, y i ≠ y j := by
    intro i j hij
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i - LinearMap.proj j
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have h1 : L (Pi.single i 1) = 0 := by
        have : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        exact this
      simp [L, Ne.symm hij] at h1
    have h0 := Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) _ hne
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) h0
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy
    simp [L, hy]
  have h' : ∀ᵐ y : Fin m → ℝ, ∀ i j : Fin m, i ≠ j → y i ≠ y j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using h i j hij
  filter_upwards [h'] with y hy i j hij
  by_contra hne
  exact hy i j hne hij

/-- Permuting the coordinates preserves Lebesgue measure. -/
theorem measurePreserving_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun y : Fin m → ℝ => y ∘ σ) volume volume := by
  have := measurePreserving_arrowCongr' (fun _ : Fin m => (volume : Measure ℝ))
    (fun _ : Fin m => (volume : Measure ℝ)) σ.symm (MeasurableEquiv.refl ℝ)
    fun _ => MeasurePreserving.id _
  exact this

/-- **Folding**: the integral of a symmetric function over `ℝᵐ` is `m!` times its integral over
the decreasing vectors. -/
theorem lintegral_eq_factorial_mul {m : ℕ} {k : (Fin m → ℝ) → ℝ≥0∞} (hk : Measurable k)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) y, k (y ∘ σ) = k y) :
    ∫⁻ y, k y = m.factorial * ∫⁻ y in {y : Fin m → ℝ | Antitone y}, k y := by
  set A := {y : Fin m → ℝ | Antitone y} with hA
  have hAm : MeasurableSet A := measurableSet_antitone m
  have h1 : ∫⁻ y, k y = ∫⁻ y, ∑ σ : Equiv.Perm (Fin m), A.indicator k (y ∘ σ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_injective_pi m] with y hy
    obtain ⟨h, σ, hσ⟩ := isDecreasingSort_decreasingSort m y
    rw [hσ] at h
    rw [Finset.sum_eq_single σ, Set.indicator_of_mem (show y ∘ σ ∈ A from h), hsym]
    · intro τ _ hτ
      refine Set.indicator_of_notMem (fun hmem => hτ ?_) _
      have := antitone_rearrangement_unique hmem h
      ext i
      exact congrArg _ (hy (congrFun this i))
    · simp
  have h2 : ∀ σ : Equiv.Perm (Fin m), ∫⁻ y, A.indicator k (y ∘ σ) = ∫⁻ y in A, k y := by
    intro σ
    rw [(measurePreserving_comp_perm σ).lintegral_comp (hk.indicator hAm),
      lintegral_indicator hAm]
  have mσ : ∀ σ : Equiv.Perm (Fin m), Measurable fun y : Fin m → ℝ => A.indicator k (y ∘ σ) :=
    fun σ => (hk.indicator hAm).comp (measurePreserving_comp_perm σ).measurable
  rw [h1, lintegral_finsetSum _ fun σ _ => mσ σ, Finset.sum_congr rfl fun σ _ => h2 σ]
  simp [Fintype.card_perm]

/-- Folding for nonnegative real functions. -/
theorem integral_eq_factorial_mul {m : ℕ} {k : (Fin m → ℝ) → ℝ} (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hsym : ∀ (σ : Equiv.Perm (Fin m)) y, k (y ∘ σ) = k y) :
    ∫ y, k y = m.factorial * ∫ y in {y : Fin m → ℝ | Antitone y}, k y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hk0) hk.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hk0) hk.aestronglyMeasurable,
    lintegral_eq_factorial_mul hk.ennreal_ofReal fun σ y => by rw [hsym]]
  simp [ENNReal.toReal_mul]

open Classical in
/-- **The joint density of `X₁, Y₁, ..., Yₘ`** (Krishna, p. 286): `m! f (x, y₁, ..., yₘ)` when
`y₁ ≥ ... ≥ yₘ` and `0` otherwise, for the density `f` of `m + 1` variables. -/
noncomputable def orderStatDensity {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ)
    (p : ℝ × (Fin m → ℝ)) : ℝ :=
  if Antitone p.2 then m.factorial * f (Fin.cons p.1 p.2) else 0

/-- Joining a first coordinate preserves joins. -/
theorem fin_cons_sup {m : ℕ} (p q : ℝ × (Fin m → ℝ)) :
    (Fin.cons (p ⊔ q).1 (p ⊔ q).2 : Fin (m + 1) → ℝ) =
      (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) ⊔ (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Joining a first coordinate preserves meets. -/
theorem fin_cons_inf {m : ℕ} (p q : ℝ × (Fin m → ℝ)) :
    (Fin.cons (p ⊓ q).1 (p ⊓ q).2 : Fin (m + 1) → ℝ) =
      (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) ⊓ (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Joining a first coordinate is measurable. -/
theorem measurable_fin_cons (m : ℕ) :
    Measurable fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- An affiliated density on `ℝᵐ⁺¹` is affiliated as a function of the first coordinate and the
vector of the others. -/
theorem Affiliated.fin_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Affiliated f) :
    Affiliated fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2) :=
  hf.comp (φ := fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ))
    fin_cons_sup fin_cons_inf

/-- The density of `X₁, Y₁, ..., Yₘ` is nonnegative. -/
theorem orderStatDensity_nonneg {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ × (Fin m → ℝ)) : 0 ≤ orderStatDensity f p := by
  unfold orderStatDensity
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (hf0 _)
  · exact le_rfl

/-- The density of `X₁, Y₁, ..., Yₘ` is measurable. -/
theorem measurable_orderStatDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hfm : Measurable f) :
    Measurable (orderStatDensity f) :=
  Measurable.ite (measurable_snd (measurableSet_antitone m))
    ((hfm.comp (measurable_fin_cons m)).const_mul _) measurable_const

/-- **`X₁, Y₁, ..., Yₙ₋₁` are affiliated** (Krishna, p. 286): their joint density satisfies (D.1)
when the density of `X₁, ..., Xₙ` does. -/
theorem affiliated_orderStatDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Affiliated f)
    (hf0 : ∀ x, 0 ≤ f x) : Affiliated (orderStatDensity f) := by
  have h1 : IsSublattice ((Set.univ : Set ℝ) ×ˢ {y : Fin m → ℝ | Antitone y}) :=
    isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ (isSublattice_antitone m)
  have h2 := ((hf.fin_cons.const_mul (m.factorial : ℝ)).affiliatedOn
    ((Set.univ : Set ℝ) ×ˢ {y : Fin m → ℝ | Antitone y})).indicator h1
    fun p _ => mul_nonneg (Nat.cast_nonneg _) (hf0 _)
  convert h2 using 1
  funext p
  by_cases hp : Antitone p.2 <;> simp [orderStatDensity, hp, Set.indicator]

/-- **The density formula for `X₁, Y₁, ..., Yₙ₋₁`** (Krishna, p. 286): if the density `f` of
`X₁, ..., Xₙ` is symmetric in the last `n - 1` variables, then `orderStatDensity f` is the density
of the first variable and the others in decreasing order. -/
theorem map_orderStat_withDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hfm : Measurable f)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) x y,
      f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y))
    {s : (Fin m → ℝ) → Fin m → ℝ} (hs : IsDecreasingSort s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map (fun x => (x 0, s (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (orderStatDensity f p) := by
  have ht : Measurable fun x : Fin (m + 1) → ℝ => (x 0, Fin.tail x) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ)
  have hT : Measurable fun x : Fin (m + 1) → ℝ => (x 0, s (Fin.tail x)) :=
    (measurable_fst.prodMk (hs.measurable.comp measurable_snd)).comp ht
  have hF := (hfm.comp (measurable_fin_cons m)).ennreal_ofReal
  have hG := (measurable_orderStatDensity hfm).ennreal_ofReal
  have hH : ∀ {h : ℝ × (Fin m → ℝ) → ℝ≥0∞}, Measurable h → Measurable fun p : ℝ × (Fin m → ℝ) =>
      ENNReal.ofReal (f (Fin.cons p.1 p.2)) * h (p.1, s p.2) := fun hh =>
    hF.mul (hh.comp (measurable_fst.prodMk (hs.measurable.comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh hT, lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
    (g := fun x : Fin (m + 1) → ℝ => h (x 0, s (Fin.tail x))) (hh.comp hT),
    lintegral_withDensity_eq_lintegral_mul _ hG hh]
  have e1 : ∫⁻ x : Fin (m + 1) → ℝ, ((fun x => ENNReal.ofReal (f x)) *
      fun x : Fin (m + 1) → ℝ => h (x 0, s (Fin.tail x))) x =
      ∫⁻ p : ℝ × (Fin m → ℝ), ENNReal.ofReal (f (Fin.cons p.1 p.2)) * h (p.1, s p.2) := by
    have mp : MeasurePreserving (fun x : Fin (m + 1) → ℝ => (x 0, Fin.tail x)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    rw [← mp.lintegral_comp (hH hh)]
    refine lintegral_congr fun x => ?_
    simp [Fin.cons_self_tail]
  rw [e1, Measure.volume_eq_prod, lintegral_prod _ (hH hh).aemeasurable,
    lintegral_prod _ (hG.mul hh).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm : Measurable fun y : Fin m → ℝ => ENNReal.ofReal (f (Fin.cons x y)) * h (x, s y) :=
    (hF.comp measurable_prodMk_left).mul (hh.comp (measurable_const.prodMk hs.measurable))
  rw [lintegral_eq_factorial_mul hm fun σ y => by rw [hsym, hs.comp_perm],
    ← lintegral_indicator (measurableSet_antitone m), ← lintegral_const_mul _
      (hm.indicator (measurableSet_antitone m))]
  refine lintegral_congr fun y => ?_
  by_cases hy : Antitone y
  · simp only [Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte, Pi.mul_apply, orderStatDensity,
      hs.eq_self hy]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  · simp [Set.indicator, hy, orderStatDensity]

/-- The joint density of `X₁` and the largest `Y₁` of the other `k + 1` variables: the density
of `X₁, Y₁, ..., Yₖ₊₁` with `y₂, ..., yₖ₊₁` integrated out. -/
noncomputable def firstOrderStatDensity {k : ℕ} (f : (Fin (k + 2) → ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z : Fin k → ℝ, orderStatDensity f (p.1, Fin.cons p.2 z)

/-- The three-block density `(x, y), z ↦ g (x, y, z)` is affiliated. -/
theorem affiliated_orderStatDensity_blocks {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hf0 : ∀ x, 0 ≤ f x) :
    Affiliated fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
      orderStatDensity f (q.1.1, Fin.cons q.1.2 q.2) := by
  refine (affiliated_orderStatDensity hf hf0).comp
    (φ := fun q : (ℝ × ℝ) × (Fin k → ℝ) => (q.1.1, (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)))
    (fun p q => ?_) fun p q => ?_
  · exact Prod.ext rfl (fin_cons_sup (p.1.2, p.2) (q.1.2, q.2))
  · exact Prod.ext rfl (fin_cons_inf (p.1.2, p.2) (q.1.2, q.2))

/-- The three-block density is measurable. -/
theorem measurable_orderStatDensity_blocks {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hfm : Measurable f) : Measurable fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
      orderStatDensity f (q.1.1, Fin.cons q.1.2 q.2) :=
  (measurable_orderStatDensity hfm).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- **`X₁` and `Y₁` are affiliated** (Krishna, pp. 88 and 286), on a sublattice `D` of the plane,
such as the product of the intervals, where the joint density is finite. -/
theorem affiliatedOn_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {D : Set (ℝ × ℝ)}
    (hD : IsSublattice D) (hi : ∀ p ∈ D, Integrable fun z : Fin k → ℝ =>
      f (Fin.cons p.1 (Fin.cons p.2 z : Fin (k + 1) → ℝ))) :
    AffiliatedOn D (firstOrderStatDensity f) := by
  refine AffiliatedOn.integral_right (affiliatedLaw_volume_pi (Fin k)) hD
    ((affiliated_orderStatDensity_blocks hf hf0).affiliatedOn _)
    (measurable_orderStatDensity_blocks hfm) (fun _ => orderStatDensity_nonneg hf0 _) ?_
  intro p hp
  refine ((hi p hp).const_mul ((k + 1).factorial : ℝ)).mono'
    ((measurable_orderStatDensity_blocks hfm).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (orderStatDensity_nonneg hf0 _)]
  unfold orderStatDensity
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (hf0 _)

/-- **`X₁` and `Y₁` are affiliated** (Krishna, pp. 88 and 286), when their joint density is finite
everywhere. -/
theorem affiliated_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ))) :
    Affiliated (firstOrderStatDensity f) :=
  affiliatedOn_univ.1 (affiliatedOn_firstOrderStatDensity hf hfm hf0
    ⟨supClosed_univ, infClosed_univ⟩ fun _ _ => hi _ _)

/-- The first coordinate of a decreasing sort is the maximum. -/
theorem IsDecreasingSort.apply_zero {k : ℕ} {s : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (hs : IsDecreasingSort s) (y : Fin (k + 1) → ℝ) :
    s y 0 = Finset.univ.sup' Finset.univ_nonempty y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => ?_)
  · rw [hσ]
    exact Finset.le_sup' y (Finset.mem_univ (σ 0))
  · have := h (Fin.zero_le (σ.symm i))
    rw [hσ] at this ⊢
    simpa using this

/-- **`firstOrderStatDensity f` is the joint density of `X₁` and `Y₁ = max (X₂, ..., Xₙ)`**
(Krishna, pp. 88 and 286), when it is finite. -/
theorem map_firstOrderStat_withDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
      f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y))
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      orderStatDensity f (x, Fin.cons y z)) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x 0, Finset.univ.sup' Finset.univ_nonempty (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (firstOrderStatDensity f p) := by
  have hs := isDecreasingSort_decreasingSort (k + 1)
  have hr : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => (p.1, p.2 0) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hT : Measurable fun x : Fin (k + 2) → ℝ => (x 0, decreasingSort (Fin.tail x)) :=
    (measurable_pi_apply 0).prodMk (hs.measurable.comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ))
  have hG := (measurable_orderStatDensity hfm).ennreal_ofReal
  have hB := (measurable_orderStatDensity_blocks hfm).ennreal_ofReal
  have e0 : (fun x : Fin (k + 2) → ℝ =>
      (x 0, Finset.univ.sup' Finset.univ_nonempty (Fin.tail x))) =
      (fun p : ℝ × (Fin (k + 1) → ℝ) => (p.1, p.2 0)) ∘
        fun x : Fin (k + 2) → ℝ => (x 0, decreasingSort (Fin.tail x)) := by
    funext x
    simp only [Function.comp_apply, hs.apply_zero]
  have e1 : (fun p => ENNReal.ofReal (firstOrderStatDensity f p)) = fun p : ℝ × ℝ =>
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (p.1, Fin.cons p.2 z)) := by
    funext p
    rw [firstOrderStatDensity, ofReal_integral_eq_lintegral_ofReal (hi _ _)
      (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]
  have hL : Measurable fun p : ℝ × ℝ =>
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (p.1, Fin.cons p.2 z)) :=
    hB.lintegral_prod_right'
  rw [e0, ← Measure.map_map hr hT, map_orderStat_withDensity hfm hsym hs, e1]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hh' : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => h (p.1, p.2 0) := hh.comp hr
  rw [lintegral_map hh hr, lintegral_withDensity_eq_lintegral_mul _ hG hh',
    lintegral_withDensity_eq_lintegral_mul _ hL hh, Measure.volume_eq_prod,
    lintegral_prod _ (hG.mul hh').aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ (hL.mul hh).aemeasurable]
  refine lintegral_congr fun x => ?_
  have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hm : Measurable fun q : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) * h (x, q.1) :=
    (hB.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
      (hh.comp (measurable_const.prodMk measurable_fst))
  have e2 := mp.lintegral_comp hm
  simp only [Fin.cons_self_tail] at e2
  simp only [Pi.mul_apply]
  rw [e2, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : Measurable fun z : Fin k → ℝ =>
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons y z)) :=
    hB.comp (measurable_prodMk_left (x := (x, y)))
  exact lintegral_mul_const (h (x, y)) hy

/-- The usual formula for the joint density of `X₁` and `Y₁`: `n - 1` choices of the variable
that attains the maximum, and the remaining ones below it,
`g (x, y) = (n - 1) ∫_{z ≤ y} f (x, y, z) dz`. -/
theorem firstOrderStatDensity_eq {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) x y z, f (Fin.cons x
      (Fin.cons y (z ∘ σ) : Fin (k + 1) → ℝ)) = f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)))
    (x y : ℝ) : firstOrderStatDensity f (x, y) =
      (k + 1) * ∫ z in {z : Fin k → ℝ | ∀ i, z i ≤ y},
        f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) := by
  have hB : MeasurableSet {z : Fin k → ℝ | ∀ i, z i ≤ y} := by
    rw [Set.ofPred_forall]
    exact .iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have hm : Measurable fun z : Fin k → ℝ => f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) :=
    hfm.comp ((measurable_fin_cons (k + 1)).comp (measurable_const.prodMk
      ((measurable_fin_cons k).comp measurable_prodMk_left)))
  rw [← integral_indicator hB, integral_eq_factorial_mul (hm.indicator hB)
    (Set.indicator_nonneg fun _ _ => hf0 _), ← integral_indicator (measurableSet_antitone k),
    ← integral_const_mul, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have key : Antitone (Fin.cons y z : Fin (k + 1) → ℝ) ↔ (∀ i, z i ≤ y) ∧ Antitone z := by
      constructor
      · intro h
        exact ⟨fun i => by simpa using h (Fin.zero_le i.succ),
          fun i j hij => by simpa using h (Fin.succ_le_succ_iff.2 hij)⟩
      · rintro ⟨h1, h2⟩ i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · intro _
          simpa using h1 j
        · intro h
          exact absurd h (by simp)
        · intro h
          simpa using h2 (Fin.succ_le_succ_iff.1 h)
    by_cases h1 : ∀ i, z i ≤ y <;> by_cases h2 : Antitone z <;>
      simp [orderStatDensity, key, h1, h2, Set.indicator, Nat.factorial_succ, mul_assoc]
  · intro σ z
    have : (∀ i, (z ∘ σ) i ≤ y) ↔ ∀ i, z i ≤ y :=
      ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    simp only [Set.indicator, Set.mem_ofPred_eq, this, hsym]

end Krishna.Foundations
