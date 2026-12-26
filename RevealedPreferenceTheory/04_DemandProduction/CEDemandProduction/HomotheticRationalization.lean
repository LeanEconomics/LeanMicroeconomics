/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.HomotheticAxiom

/-!
# Rationalization by a homothetic preference

Chambers and Echenique, *Revealed Preference Theory*, §4.2.1 (pp. 60-63): Varian's Theorem 4.2, the
utility function of its proof, Remark 4.3, Figure 4.2, and the claims made in the text.

* `remark_4_3`: the version for arbitrary incomes, with zero bundles allowed; Theorem 4.2
  (`theorem_4_2`) is the case of incomes equal to one.
* `claim_4_2_utility`: the utility `min_k (U k + U k * p k · (x - x k))` of p. 63 is continuous,
  concave, strictly increasing, homogeneous of degree one and rationalizes the data.

Correction. Remark 4.3 keeps the requirement that all `U k` are strictly positive. It then fails
as soon as one observed bundle is zero and another is not (`remark_4_3_printed_false`); the correct
requirement is `U k ≥ 0`, with `U k > 0` exactly when `x k ≠ 0`. In the displayed axiom of the
remark the factor `p^{k_1} · x^{k_{i+1}}` must be `p^{k_i} · x^{k_{i+1}}`
(`remark_4_3_axiom_printed_false`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### The utility function -/

/-- **The utility function of p. 63** (Chambers-Echenique): if incomes are one and `U` solves (III)
of Theorem 4.2, Afriat's utility with `lam = U`, that is
`u x = min_k (U k + U k * p k · (x - x k)) = min_k U k * p k · x`, is continuous, concave, strictly
increasing and homogeneous of degree one, has the values `U k`, and rationalizes the data. -/
theorem claim_4_2_utility [Fintype κ] [Nonempty κ] {D : Dataset κ X}
    (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) {U : κ → ℝ} (hU : ∀ k, 0 < U k)
    (h : ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k)) :
    Continuous (afriatUtility D U U) ∧ ConcaveOn ℝ Set.univ (afriatUtility D U U) ∧
      StrictMono (afriatUtility D U U) ∧
      (∀ α : ℝ, 0 < α → ∀ x, afriatUtility D U U (α • x) = α * afriatUtility D U U x) ∧
      (∀ k, afriatUtility D U U (D.x k) = U k) ∧
      D.UtilityRationalizes (afriatUtility D U U) := by
  have hval : ∀ k x, U k + U k * (D.p k ⬝ᵥ (x - D.x k)) = U k * (D.p k ⬝ᵥ x) := fun k x => by
    rw [dotProduct_sub, hn]
    ring
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := afriatUtility_spec D (U := U) (lam := U) hU fun k l => by
    rw [hval]
    exact h k l
  refine ⟨h1, h2, h3, fun α hα x => eq_of_forall_le_iff fun r => ?_, h4, h5⟩
  rw [← div_le_iff₀' hα, afriatUtility, le_minUtility_iff, le_minUtility_iff]
  refine forall_congr' fun k => ?_
  rw [hval, hval, dotProduct_smul, smul_eq_mul, div_le_iff₀' hα]
  exact iff_of_eq (congrArg _ (by ring))

/-- The data with prices `p k / (p k · x k)`, p. 61, for nonzero bundles. -/
noncomputable def normalizedDataset (D : Dataset κ X) (hX : ∀ x ∈ X, 0 ≤ x)
    (h : ∀ k, D.x k ≠ 0) : Dataset κ X where
  x := D.x
  p := fun k => (D.p k ⬝ᵥ D.x k)⁻¹ • D.p k
  mem := D.mem
  price_pos := fun k i => mul_pos (inv_pos.2 (expenditure_pos hX D k (h k))) (D.price_pos k i)

/-- **Normalization of prices** (Chambers-Echenique, p. 61): with nonzero bundles the prices can be
divided by the incomes. The new incomes are one, the budgets and so the rationalizing preferences
are the same, and HARP for the new data is the non-normalized axiom for the old ones. -/
theorem claim_4_2_normalization (D : Dataset κ X) (hX : ∀ x ∈ X, 0 ≤ x)
    (h : ∀ k, D.x k ≠ 0) :
    (∀ k, (normalizedDataset D hX h).p k ⬝ᵥ (normalizedDataset D hX h).x k = 1) ∧
      (∀ R : X → X → Prop,
        (normalizedDataset D hX h).WeaklyRationalizes R ↔ D.WeaklyRationalizes R) ∧
      (∀ u, (normalizedDataset D hX h).UtilityRationalizes u ↔ D.UtilityRationalizes u) ∧
      (HARP (normalizedDataset D hX h) ↔ GeneralHARP D) := by
  have hpos := fun k => expenditure_pos hX D k (h k)
  have hb : ∀ k y, (normalizedDataset D hX h).p k ⬝ᵥ y ≤
      (normalizedDataset D hX h).p k ⬝ᵥ (normalizedDataset D hX h).x k ↔
        D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k := fun k y => by
    simp only [normalizedDataset, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_iff_right₀ (inv_pos.2 (hpos k))
  refine ⟨fun k => ?_, fun R => ?_, fun u => ?_, ?_⟩
  · simp only [normalizedDataset, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ (hpos k).ne'
  · simp only [Dataset.WeaklyRationalizes, hb]
    rfl
  · simp only [Dataset.UtilityRationalizes, hb]
    rfl
  · refine forall_congr' fun L => forall_congr' fun k => ?_
    simp only [normalizedDataset, smul_dotProduct, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    have hP : 0 < ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) :=
      Finset.prod_pos fun i _ => hpos _
    rw [← one_le_div hP]
    refine iff_of_eq (congrArg _ ?_)
    rw [Finset.prod_range_succ, div_eq_mul_inv, mul_inv]
    ring

/-- (III) implies (IV) for arbitrary incomes and bundles, with a utility on the whole space. -/
theorem exists_homothetic_utility [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (D : Dataset κ X) {U : κ → ℝ} (hU : ∀ k, D.x k ≠ 0 → 0 < U k)
    (h : ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) ∧ D.UtilityRationalizes u := by
  classical
  have := Fintype.ofFinite κ
  have hzero : ∀ (u : (ι → ℝ) → ℝ) k, D.x k = 0 → ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k →
      u y ≤ u (D.x k) := by
    intro u k hk y hy hp
    rw [hk, dotProduct_zero] at hp
    have : y = 0 := by
      by_contra hne
      have h1 := D.p_strictMono k (lt_of_le_of_ne (hX.nonneg y hy) (Ne.symm hne))
      rw [dotProduct_zero] at h1
      exact h1.not_ge hp
    rw [this, hk]
  rcases isEmpty_or_nonempty {k // D.x k ≠ 0} with hS | hS
  · refine ⟨fun x => ∑ i, x i, by fun_prop, ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩,
      fun x y hxy => ?_, fun α _ x => ?_, fun k y hy hp => ?_⟩
    · simp [Finset.sum_add_distrib, Finset.mul_sum]
    · obtain ⟨h1, i, h2⟩ := Pi.lt_def.1 hxy
      exact Finset.sum_lt_sum (fun i _ => h1 i) ⟨i, Finset.mem_univ i, h2⟩
    · simp [Finset.mul_sum]
    · exact hzero (fun x => ∑ i, x i) k (not_not.1 fun hk => hS.elim ⟨k, hk⟩) y hy hp
  · let D₁ : Dataset {k // D.x k ≠ 0} X :=
      ⟨fun k => D.x k, fun k => D.p k, fun k => D.mem k, fun k => D.price_pos k⟩
    obtain ⟨h1, -, h3, -⟩ := claim_4_2_normalization D₁ hX.nonneg fun k => k.2
    obtain ⟨g1, g2, g3, g4, -, g6⟩ := claim_4_2_utility h1 (U := fun k => U k)
      (fun k => hU k k.2) fun k l => by
        have hl := expenditure_pos hX.nonneg D l l.2
        have := h k l
        simp only [normalizedDataset, D₁, smul_dotProduct, smul_eq_mul]
        rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hl]
        exact this
    refine ⟨_, g1, g2, g3, g4, fun k y hy hp => ?_⟩
    by_cases hk : D.x k = 0
    · exact hzero _ k hk y hy hp
    · exact (h3 _).1 g6 ⟨k, hk⟩ y hy hp

/-! ### Theorem 4.2 and Remark 4.3 -/

/-- **Remark 4.3, corrected** (Chambers-Echenique, p. 63). Let `X` be a convex cone that is a
consumption space, and `D` a finite dataset with arbitrary incomes, possibly with zero bundles.
The following are equivalent: (I) `D` has a locally nonsatiated homothetic weak rationalization;
(II) `D` satisfies the non-normalized axiom `GeneralHARP`; (III) there are numbers `U k ≥ 0`,
positive exactly when `x k ≠ 0`, with `U k p l · x l ≤ U l p l · x k`; (IV) `D` has a continuous,
concave, homothetic and monotonic rationalization `u : X → ℝ`; (V) the homothetic revealed
preference pair is acyclic. -/
theorem remark_4_3 [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (hc : IsCone X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R,
      GeneralHARP D,
      ∃ U : κ → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
        ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ HomotheticUtility X u ∧
        (∀ x ∈ X, ∀ y ∈ X, StrongLT y x → u y < u x) ∧ D.UtilityRationalizes u,
      AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)].TFAE := by
  tfae_have 1 → 5 := fun ⟨_, hR, hl, hh, h⟩ => homotheticRevealed_acyclic hc hR hl hh h
  tfae_have 5 → 2 := generalHARP_of_acyclic hX.nonneg hc
  tfae_have 2 → 3 := fun h => h.exists_numbers hX.nonneg
  tfae_have 3 → 4 := by
    rintro ⟨U, -, hU, h⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
      exists_homothetic_utility hX D (fun k hk => (hU k).2 hk) h
    exact ⟨u, h1.continuousOn, h2.subset (Set.subset_univ X) hconv,
      homotheticUtility_of_homogeneous h4 X, fun x _ y _ hxy => h3 (gt_of_strongLT hxy), h5⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hh, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hM : MonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_monotonic hu).2 fun x y hxy => hm x x.2 y y.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hM, hh,
      (Dataset.claim_3_1_utilityRationalizes_iff hu).1 h⟩
  tfae_finish

/-- **Theorem 4.2** (Varian; Chambers-Echenique, pp. 61-62). Let `X` be a convex cone that is a
consumption space and `D` a finite dataset, with at least one observation, such that
`p k · x k = 1` for all `k`. The following are equivalent: (I) `D` has a locally nonsatiated and
homothetic weak rationalization; (II) `D` satisfies HARP; (III) there are strictly positive numbers
`U k` with `U k ≤ U l p l · x k` for all `k`, `l`; (IV) `D` has a concave, homothetic, continuous
and monotonic rationalization `u : X → ℝ`; (V) the pair `⟨≽ᴴ, ≻ᴴ⟩` is acyclic. -/
theorem theorem_4_2 [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (hc : IsCone X) (D : Dataset κ X) (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R,
      HARP D,
      ∃ U : κ → ℝ, (∀ k, 0 < U k) ∧ ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ HomotheticUtility X u ∧
        (∀ x ∈ X, ∀ y ∈ X, StrongLT y x → u y < u x) ∧ D.UtilityRationalizes u,
      AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)].TFAE := by
  have hne := ne_zero_of_normalized hn
  have : Nonempty ι := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact (Function.ne_iff.1 (hne k)).nonempty
  have H := remark_4_3 hX hconv hc D
  tfae_have 1 ↔ 2 := (H.out 1 2).trans (generalHARP_iff_harp hn)
  tfae_have 1 ↔ 3 := by
    refine (H.out 1 3).trans (exists_congr fun U => ?_)
    simp only [hn, mul_one]
    exact ⟨fun h => ⟨fun k => (h.2.1 k).2 (hne k), h.2.2⟩,
      fun h => ⟨fun k => (h.1 k).le, fun k => iff_of_true (h.1 k) (hne k), h.2⟩⟩
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 1 ↔ 5 := H.out 1 5
  tfae_finish

/-- The utility in (IV) of Theorem 4.2 can moreover be taken strictly increasing and homogeneous of
degree one, on all of `ℝⁿ`. -/
theorem theorem_4_2_utility [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (hc : IsCone X) (D : Dataset κ X) (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1)
    {R : X → X → Prop} (hR : IsPreference R) (hl : LocallyNonsatiated R) (hh : HomotheticPref R)
    (h : D.WeaklyRationalizes R) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) ∧ D.UtilityRationalizes u := by
  have hne := ne_zero_of_normalized hn
  have : Nonempty ι := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact (Function.ne_iff.1 (hne k)).nonempty
  obtain ⟨U, -, hU, h'⟩ := (generalHARP_of_acyclic hX.nonneg hc
    (homotheticRevealed_acyclic hc hR hl hh h)).exists_numbers hX.nonneg
  exact exists_homothetic_utility hX D (fun k hk => (hU k).2 hk) h'

/-! ### Claims in the text -/

/-- **The necessary condition of p. 61** (Chambers-Echenique), for two observations with nonzero
bundles and arbitrary incomes: with `θ = (p l · x l) / (p l · x k)` a homothetic, locally
nonsatiated rationalization requires `θ p k · x k ≤ p k · x l`, or
`1 ≤ (p k · x l / p k · x k) (p l · x k / p l · x l)`. -/
theorem claim_4_2_two_observations (hX : IsConsumptionSpace X) (hc : IsCone X)
    {D : Dataset κ X} {R : X → X → Prop} (hR : IsPreference R) (hl : LocallyNonsatiated R)
    (hh : HomotheticPref R) (h : D.WeaklyRationalizes R) {k l : κ} (hk : D.x k ≠ 0)
    (hl' : D.x l ≠ 0) :
    (D.p l ⬝ᵥ D.x l) / (D.p l ⬝ᵥ D.x k) * (D.p k ⬝ᵥ D.x k) ≤ D.p k ⬝ᵥ D.x l ∧
      1 ≤ (D.p k ⬝ᵥ D.x l) / (D.p k ⬝ᵥ D.x k) *
        ((D.p l ⬝ᵥ D.x k) / (D.p l ⬝ᵥ D.x l)) := by
  have h1 := generalHARP_of_acyclic hX.nonneg hc (homotheticRevealed_acyclic hc hR hl hh h) 1
    fun i => if i = 0 then k else l
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, one_ne_zero, zero_add,
    ↓reduceIte] at h1
  have hkk := expenditure_pos hX.nonneg D k hk
  have hll := expenditure_pos hX.nonneg D l hl'
  have hlk := expenditure_pos hX.nonneg D l hk
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hlk]
    linarith
  · rw [div_mul_div_comm, le_div_iff₀ (mul_pos hkk hll)]
    linarith

/-- **Supporting hyperplanes** (Chambers-Echenique, p. 60): if `p` supports the upper contour set
of a homothetic preference at `x`, it supports the upper contour set at `θ x`, for `θ > 0`. -/
theorem claim_4_2_supporting (hc : IsCone X) {R : X → X → Prop} (hh : HomotheticPref R)
    {p : ι → ℝ} {x x' : X} {θ : ℝ} (hθ : 0 < θ) (hx : (x' : ι → ℝ) = θ • (x : ι → ℝ))
    (h : ∀ y : X, R y x → p ⬝ᵥ (x : ι → ℝ) ≤ p ⬝ᵥ (y : ι → ℝ)) (y : X) (hy : R y x') :
    p ⬝ᵥ (x' : ι → ℝ) ≤ p ⬝ᵥ (y : ι → ℝ) := by
  have h1 := h ⟨θ⁻¹ • y, hc _ y.2 _ (inv_pos.2 hθ).le⟩
    (hh θ⁻¹ (inv_pos.2 hθ) y x' _ _ rfl (by rw [hx, smul_smul, inv_mul_cancel₀ hθ.ne',
      one_smul]) hy)
  rw [hx, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_smul, smul_eq_mul] at h1
  rwa [le_inv_mul_iff₀ hθ] at h1

/-- **HARP is stronger than GARP** (Chambers-Echenique, p. 61), for incomes equal to one. -/
theorem claim_4_2_harp_garp (hX : ∀ x ∈ X, 0 ≤ x) {D : Dataset κ X}
    (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h : HARP D) : D.GARP := by
  rw [Dataset.claim_3_1_garp_iff_seq]
  intro L k hk hle
  simp only [hn] at hle ⊢
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hjne⟩ := hne
  have hlt := lt_of_le_of_ne (hle j hj) hjne
  have hj' := Finset.mem_range.2 hj
  have h1 : ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) < 1 := by
    rw [← Finset.mul_prod_erase _ _ hj']
    refine lt_of_le_of_lt (mul_le_of_le_one_right (expenditure_nonneg hX D _ _) ?_) hlt
    exact Finset.prod_le_one₀ (fun i _ => expenditure_nonneg hX D _ _)
      fun i hi => hle i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
  rcases L with - | L
  · exact absurd hj (Nat.not_lt_zero j)
  · have h2 := h L k
    rw [Finset.prod_range_succ, hk, mul_comm] at h1
    exact h2.not_gt h1

/-- The situation of Figure 4.2, p. 60: `x = (1, 0)` at prices `(1, 1/2)` and `x' = (0, 3)` at
prices `(1/6, 1/3)`. -/
noncomputable def figure_4_2 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![1, 0], ![0, 3]]
  p := ![![1, 1 / 2], ![1 / 6, 1 / 3]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

/-- The projected data of Figure 4.2(b): the bundle `x` is replaced by `θ x = (6, 0)`, which lies on
the budget line of `x'`. -/
noncomputable def figure_4_2_projected : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![6, 0], ![0, 3]]
  p := ![![1, 1 / 2], ![1 / 6, 1 / 3]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

theorem isCone_nonneg (ι : Type*) : IsCone {x : ι → ℝ | 0 ≤ x} := fun _ hx _ hα i =>
  mul_nonneg hα (hx i)

/-- **Figure 4.2** (Chambers-Echenique, pp. 60-61): the data have incomes one and satisfy GARP, but
they violate HARP and have no locally nonsatiated homothetic rationalization; the projected data
violate WARP. So HARP is strictly stronger than GARP. -/
theorem claim_4_2_figure :
    (∀ k, figure_4_2.p k ⬝ᵥ figure_4_2.x k = 1) ∧ figure_4_2.GARP ∧ ¬ HARP figure_4_2 ∧
      (¬ ∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        figure_4_2.WeaklyRationalizes R) ∧
      figure_4_2_projected.x 0 = (6 : ℝ) • figure_4_2.x 0 ∧
      figure_4_2.p 1 ⬝ᵥ figure_4_2_projected.x 0 = figure_4_2.p 1 ⬝ᵥ figure_4_2.x 1 ∧
      ¬ figure_4_2_projected.WARP := by
  have hn : ∀ k, figure_4_2.p k ⬝ᵥ figure_4_2.x k = 1 := by
    simp only [Fin.forall_fin_two, figure_4_2, dotProduct, Fin.sum_univ_two]
    norm_num
  have hH : ¬ HARP figure_4_2 := by
    intro h
    have := h 1 fun i => if i = 0 then 0 else 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_ne_zero, zero_add,
      ↓reduceIte, figure_4_2, dotProduct, Fin.sum_univ_two] at this
    norm_num at this
  refine ⟨hn, ?_, hH, fun h => hH (((theorem_4_2 (isConsumptionSpace_nonneg _) (convex_Ici 0)
    (isCone_nonneg _) _ hn).out 1 2).1 h), ?_, ?_, fun h => ?_⟩
  · have hU : AfriatNumbers figure_4_2.excess ![1, 2] ![3, 1] := by
      refine ⟨by simp [Fin.forall_fin_succ], by simp [Fin.forall_fin_succ], ?_⟩
      simp only [Fin.forall_fin_two, Dataset.excess, figure_4_2, dotProduct, Fin.sum_univ_two,
        Pi.sub_apply]
      norm_num
    exact Dataset.garp_iff_matrixGARP.2 hU.matrixGARP
  · ext i
    fin_cases i <;> simp [figure_4_2, figure_4_2_projected]
  · simp only [figure_4_2, figure_4_2_projected, dotProduct, Fin.sum_univ_two]
    norm_num
  · have := h 1 0
    simp only [figure_4_2_projected, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- An instance of the hypotheses and statements of Theorem 4.2 with two different observations:
the bundles `(1/2, 1/4)` and `(1/4, 1/2)` at prices `(1, 2)` and `(2, 1)`, which maximize
`√(x₁ x₂)`. -/
theorem theorem_4_2_instance : ∃ D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x},
    (∀ k, D.p k ⬝ᵥ D.x k = 1) ∧ D.x 0 ≠ D.x 1 ∧ HARP D := by
  let D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} :=
    { x := ![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]]
      p := ![![1, 2], ![2, 1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  have hn : ∀ k, D.p k ⬝ᵥ D.x k = 1 := by
    simp only [Fin.forall_fin_two, D, dotProduct, Fin.sum_univ_two]
    norm_num
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 < U k) ∧ ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k) := by
    refine ⟨1, fun _ => one_pos, ?_⟩
    simp only [Fin.forall_fin_two, D, dotProduct, Fin.sum_univ_two, Pi.one_apply]
    norm_num
  refine ⟨D, hn, fun h => ?_, ((theorem_4_2 (isConsumptionSpace_nonneg _) (convex_Ici 0)
    (isCone_nonneg _) D hn).out 2 3).2 h3⟩
  have := congrFun h 0
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  norm_num at this

/-! ### Remark 4.3 as printed -/

/-- **Remark 4.3 fails as printed** for condition (III): if one observed bundle is zero and another
is not, the data can have a homothetic rationalization, and satisfy the non-normalized axiom,
although no strictly positive numbers satisfy `U k p l · x l ≤ U l p l · x k`. -/
theorem remark_4_3_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      (∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R) ∧ GeneralHARP D ∧
      ¬ ∃ U : Fin 2 → ℝ, (∀ k, 0 < U k) ∧
        ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![0, 1]
      p := fun _ => 1
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := fun _ _ => one_pos }
  have H := remark_4_3 (isConsumptionSpace_nonneg _) (convex_Ici 0) (isCone_nonneg _) D
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) :=
    ⟨![0, 1], by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two, D],
      by simp [Fin.forall_fin_two, D]⟩
  refine ⟨D, (H.out 1 3).2 h3, (H.out 2 3).2 h3, ?_⟩
  rintro ⟨U, hU, h⟩
  have := h 0 1
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_zero, dotProduct_one,
    Finset.univ_unique, Pi.one_apply, Finset.sum_const, Finset.card_singleton, one_smul,
    mul_one, mul_zero] at this
  exact (hU 0).not_ge this

/-- **The axiom displayed in Remark 4.3 is misprinted**: with the factors `p^{k_1} · x^{k_{i+1}}`
instead of `p^{k_i} · x^{k_{i+1}}` it is not necessary. One good, bundles `1`, `1` at prices `1`,
`2`, and the sequence `0, 1, 0`. -/
theorem remark_4_3_axiom_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      (∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R) ∧
      ¬ ∀ (L : ℕ) (k : ℕ → Fin 2), ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) ≤
        D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k 0) ⬝ᵥ D.x (k (i + 1)) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := fun _ => 1
      p := ![1, 2]
      mem := fun _ => (zero_le_one : (0 : Fin 1 → ℝ) ≤ 1)
      price_pos := by simp [Fin.forall_fin_succ] }
  have H := remark_4_3 (isConsumptionSpace_nonneg _) (convex_Ici 0) (isCone_nonneg _) D
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) :=
    ⟨1, fun _ => zero_le_one, fun _ => iff_of_true one_pos one_ne_zero, fun _ _ => le_rfl⟩
  refine ⟨D, (H.out 1 3).2 h3, fun h => ?_⟩
  have := h 2 fun i => if i = 1 then 1 else 0
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, D, dotProduct,
    Finset.univ_unique, Finset.sum_singleton] at this
  norm_num at this

end CE.DemandProduction
