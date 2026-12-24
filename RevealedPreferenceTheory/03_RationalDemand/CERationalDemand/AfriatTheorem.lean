/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.WeakRationalization
import CEFoundations.CyclicMonotonicity
import CEFoundations.Supergradients
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Afriat's theorem

Chambers and Echenique, *Revealed Preference Theory*, pp. 39-42 and 44: Afriat's theorem for a
finite dataset on an arbitrary convex consumption space, Remark 3.6, the interpretation of the
Afriat inequalities through first-order conditions and through cyclic monotonicity, and Remark 3.7.

The substantive step, from GARP to the Afriat inequalities, is `matrixGARP_iff_afriatNumbers` in
`AfriatInequalities` (constructive proof of §3.1.2); `AfriatAlternative` has the proof of §3.1.1.

* `minUtility U lam g`: the function `x ↦ min_k (U k + lam k * g k x)`. It serves linear budgets,
  `g k x = p k · (x - x k)`, here, and general budget sets in Theorem 3.8.
* `afriat_theorem`, `afriatUtility_spec`: the theorem, and the explicit utility of p. 41.

Departure. Afriat's theorem needs at least one good: without goods no preference is locally
nonsatiated. The prices in the example of Remark 3.7 have zero entries, so the printed data are not
a dataset in the sense of p. 35; `remark_3_7_positive` has strictly positive prices.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-! ### The minimum of finitely many functions -/

/-- The function `x ↦ min_k (U k + lam k * g k x)`, pp. 41 and 47. -/
noncomputable def minUtility {κ E : Type*} [Fintype κ] [Nonempty κ] (U lam : κ → ℝ)
    (g : κ → E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k => U k + lam k * g k x

variable {κ : Type*} [Fintype κ] [Nonempty κ] {U lam : κ → ℝ}

theorem minUtility_le {E : Type*} (g : κ → E → ℝ) (x : E) (k : κ) :
    minUtility U lam g x ≤ U k + lam k * g k x :=
  Finset.inf'_le _ (Finset.mem_univ k)

theorem le_minUtility_iff {E : Type*} {g : κ → E → ℝ} {x : E} {r : ℝ} :
    r ≤ minUtility U lam g x ↔ ∀ k, r ≤ U k + lam k * g k x := by
  simp [minUtility]

/-- By the Afriat inequalities the utility of the `l`-th bundle is `U l`, p. 44. -/
theorem minUtility_eq {E : Type*} {g : κ → E → ℝ} {y : E} {l : κ} (hl : g l y = 0)
    (h : ∀ k, U l ≤ U k + lam k * g k y) : minUtility U lam g y = U l := by
  refine le_antisymm ?_ (le_minUtility_iff.2 h)
  have := minUtility_le (U := U) (lam := lam) g y l
  rwa [hl, mul_zero, add_zero] at this

/-- A bundle affordable at observation `k` has utility at most `U k`, p. 44. -/
theorem minUtility_le_of_affordable {E : Type*} {g : κ → E → ℝ} {y : E} {k : κ}
    (hlam : 0 < lam k) (h : g k y ≤ 0) : minUtility U lam g y ≤ U k := by
  have := minUtility_le (U := U) (lam := lam) g y k
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le h]

theorem minUtility_lt {E : Type*} {g : κ → E → ℝ} (hlam : ∀ k, 0 < lam k) {x y : E}
    (h : ∀ k, g k x < g k y) : minUtility U lam g x < minUtility U lam g y := by
  rw [minUtility, minUtility, Finset.lt_inf'_iff]
  intro k _
  have := minUtility_le (U := U) (lam := lam) g x k
  exact this.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left (h k) (hlam k)) _)

theorem continuousOn_minUtility {E : Type*} [TopologicalSpace E] {S : Set E} {g : κ → E → ℝ}
    (h : ∀ k, ContinuousOn (g k) S) : ContinuousOn (minUtility U lam g) S := by
  have := ContinuousOn.finset_inf'_apply (s := Finset.univ) (Finset.univ_nonempty (α := κ))
    (f := fun k x => U k + lam k * g k x) (t := S)
    fun k _ => continuousOn_const.add (continuousOn_const.mul (h k))
  exact this

theorem concaveOn_minUtility {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {g : κ → E → ℝ} (hS : Convex ℝ S) (hlam : ∀ k, 0 < lam k) (h : ∀ k, ConcaveOn ℝ S (g k)) :
    ConcaveOn ℝ S (minUtility U lam g) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => le_minUtility_iff.2 fun k => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (minUtility_le (U := U) (lam := lam) g x k) ha
  have h2 := mul_le_mul_of_nonneg_left (minUtility_le (U := U) (lam := lam) g y k) hb
  have h3 := mul_le_mul_of_nonneg_left ((h k).2 hx hy ha hb hab) (hlam k).le
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h4 : a * U k + b * U k = U k := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Afriat's theorem -/

variable {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- **Afriat's utility function** (Chambers-Echenique, p. 41):
`u x = min_k (U k + lam k * p k · (x - x k))`. -/
noncomputable def afriatUtility (D : Dataset κ X) (U lam : κ → ℝ) : (ι → ℝ) → ℝ :=
  minUtility U lam fun k x => D.p k ⬝ᵥ (x - D.x k)

/-- **The step (III) ⇒ (IV)** (Chambers-Echenique, pp. 41 and 44). For any solution of the Afriat
inequalities, Afriat's utility is continuous, concave and strictly increasing on all of `ℝⁿ`, takes
the value `U k` at `x k`, weakly rationalizes the data, and has the supergradient `lam k • p k` at
`x k`. The numbers `U k` may have any sign. -/
theorem afriatUtility_spec (D : Dataset κ X) (hlam : ∀ k, 0 < lam k)
    (h : ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    Continuous (afriatUtility D U lam) ∧ ConcaveOn ℝ Set.univ (afriatUtility D U lam) ∧
      StrictMono (afriatUtility D U lam) ∧ (∀ k, afriatUtility D U lam (D.x k) = U k) ∧
      D.UtilityRationalizes (afriatUtility D U lam) ∧
      ∀ k, IsSupergradient Set.univ (afriatUtility D U lam) (D.x k) (lam k • D.p k) := by
  have hval : ∀ k, afriatUtility D U lam (D.x k) = U k := fun k =>
    minUtility_eq (g := fun k x => D.p k ⬝ᵥ (x - D.x k)) (by simp) fun l => h k l
  refine ⟨?_, ?_, fun x y hxy => ?_, hval, fun k y _ hp => ?_, fun k y _ => ?_⟩
  · refine continuousOn_univ.1 (continuousOn_minUtility fun k => Continuous.continuousOn ?_)
    simp only [dotProduct, Pi.sub_apply]
    fun_prop
  · refine concaveOn_minUtility convex_univ hlam fun k => ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : a * (D.p k ⬝ᵥ D.x k) + b * (D.p k ⬝ᵥ D.x k) = D.p k ⬝ᵥ D.x k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · refine minUtility_lt hlam fun k => ?_
    simp only [dotProduct_sub]
    exact sub_lt_sub_right (D.p_strictMono k hxy) _
  · rw [hval]
    refine minUtility_le_of_affordable (hlam k) ?_
    simp only [dotProduct_sub]
    exact sub_nonpos.2 hp
  · rw [hval, smul_dotProduct, smul_eq_mul]
    exact minUtility_le _ y k

omit [Fintype κ] [Nonempty κ] in
/-- The Afriat inequalities in the notation of the book and for the matrix `p k · (x l - x k)`. -/
theorem afriatNumbers_excess_iff (D : Dataset κ X) (U lam : κ → ℝ) :
    AfriatNumbers D.excess U lam ↔ (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) :=
  ⟨fun h => ⟨h.value_pos, h.mult_pos, fun k l => h.ineq l k⟩,
    fun h => ⟨h.1, h.2.1, fun k l => h.2.2 l k⟩⟩

omit [Fintype κ] in
/-- **Afriat's Theorem** (Chambers-Echenique, p. 40). Let `X` be a convex consumption space and `D`
a finite dataset with at least one observation. The following are equivalent:
(I) `D` has a locally nonsatiated weak rationalization;
(II) `D` satisfies GARP;
(III) there are strictly positive numbers `U k`, `lam k` with
`U k ≤ U l + lam l * p l · (x k - x l)` for all `k`, `l`;
(IV) `D` has a continuous, concave and strictly monotonic rationalization `u : X → ℝ`. -/
theorem afriat_theorem [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      D.GARP,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ StrictMonoOn u X ∧
        D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  tfae_have 1 → 2 := fun ⟨_, hR, hl, h⟩ => Dataset.garp_of_locallyNonsatiated hR hl h
  tfae_have 2 → 3 := by
    rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers]
    exact fun ⟨U, lam, h⟩ => ⟨U, lam, (afriatNumbers_excess_iff D U lam).1 h⟩
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, h3, -, h4, -⟩ := afriatUtility_spec D hlam h
    exact ⟨_, h1.continuousOn, h2.subset (Set.subset_univ X) hconv, h3.strictMonoOn X, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hsm : StrictlyMonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => hm x.2 y.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hsm.monotonicPref,
      (Dataset.claim_3_1_utilityRationalizes_iff hu).1 h⟩
  tfae_finish

omit [Fintype κ] [Nonempty κ] in
/-- **Remark 3.6** (Chambers-Echenique, p. 40): GARP, and so each statement in Afriat's theorem, is
already equivalent to the solvability of the smaller system that has the inequality for `k`, `l`
only when `p l · (x k - x l) ≤ 0`. -/
theorem remark_3_6 [Finite κ] (D : Dataset κ X) :
    D.GARP ↔ ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 →
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers, afriatNumbers_iff_reduced]
  exact ⟨fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun k l => h l k⟩,
    fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun k l => h l k⟩⟩

/-- A solution of the smaller system need not solve the full one, so Remark 3.6 is about
solvability: with `x¹ = (1, 0)`, `p¹ = (1, 2)`, `x² = (0, 1)`, `p² = (2, 1)` neither bundle is
affordable at the other observation, the smaller system is empty for `k ≠ l`, and `U = (1, 100)`,
`lam = (1, 1)` solves only it. -/
theorem remark_3_6_solutions_differ :
    ∃ (D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x}) (U lam : Fin 2 → ℝ), (∀ k, 0 < U k) ∧
      (∀ k, 0 < lam k) ∧ (∀ k l, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 →
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) ∧
      ¬ ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  let D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} :=
    { x := ![![1, 0], ![0, 1]]
      p := ![![1, 2], ![2, 1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, ![1, 100], ![1, 1], by simp [Fin.forall_fin_succ], by simp [Fin.forall_fin_succ],
    ?_, fun h => ?_⟩
  · simp only [D, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Fin.forall_fin_two]
    norm_num
  · have := h 1 0
    simp only [D, dotProduct, Fin.sum_univ_two, Pi.sub_apply] at this
    norm_num at this

/-- Without goods no preference is locally nonsatiated, so statement (I) fails for every dataset. -/
theorem afriat_theorem_needs_goods {X : Set (Fin 0 → ℝ)} (x : X) (R : X → X → Prop) :
    ¬ LocallyNonsatiated R := by
  intro h
  obtain ⟨y, -, hy⟩ := h x 1 one_pos
  obtain rfl : y = x := Subtype.ext (Subsingleton.elim _ _)
  exact hy.2 hy.1

/-! ### Figure 3.3 -/

/-- The situation of Figure 3.3(a), p. 41: `x¹ = (1, 3)`, `p¹ = (2, 1)`, `x² = (3, 1)`,
`p² = (1, 2)`. -/
def figure_3_3 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![1, 3], ![3, 1]]
  p := ![![2, 1], ![1, 2]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

/-- **Figure 3.3** (Chambers-Echenique, p. 41): the data satisfy GARP and WARP, all Afriat numbers
can be taken equal to one, and Afriat's utility is then the piecewise linear function
`min (2 x₁ + x₂ - 4) (x₁ + 2 x₂ - 4)`. -/
theorem claim_3_1_figure_3_3 :
    AfriatNumbers figure_3_3.excess 1 1 ∧ figure_3_3.GARP ∧ figure_3_3.WARP ∧
      ∀ x, afriatUtility figure_3_3 1 1 x = min (2 * x 0 + x 1 - 4) (x 0 + 2 * x 1 - 4) := by
  have h : AfriatNumbers figure_3_3.excess 1 1 := by
    refine ⟨fun _ => one_pos, fun _ => one_pos, ?_⟩
    simp only [Dataset.excess, figure_3_3, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Pi.one_apply, Fin.forall_fin_two]
    norm_num
  have hG := Dataset.garp_iff_matrixGARP.2 h.matrixGARP
  refine ⟨h, hG, hG.warp, fun x => ?_⟩
  refine eq_of_forall_le_iff fun r => ?_
  rw [afriatUtility, le_minUtility_iff, le_min_iff, Fin.forall_fin_two]
  simp only [figure_3_3, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.one_apply]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### First-order conditions -/

omit [Fintype κ] [Nonempty κ] in
/-- **The first-order condition** `∇u(x k) = lam * p k` (Chambers-Echenique, p. 40), derived: if `u`
weakly rationalizes the data and is differentiable at `x k`, an interior point of `X`, then the
gradient is a nonnegative multiple of the price vector. -/
theorem claim_3_1_first_order [DecidableEq ι] [Nonempty ι] {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityRationalizes u) {k : κ} (hx : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = lam • D.p k := by
  set f := fderiv ℝ u (D.x k)
  have hneg : ∀ v, D.p k ⬝ᵥ v ≤ 0 → f v ≤ 0 := by
    intro v hv
    have hmax : IsLocalMaxOn u {y | D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k} (D.x k) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx),
        self_mem_nhdsWithin] with y hy hp
      exact h k y hy hp
    refine hmax.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset ?_)
    intro y hy
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ (D.x k) (D.x k + v) ▸ hy)
    simp only [add_sub_cancel_left, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hv]
  have hzero : ∀ v, D.p k ⬝ᵥ v = 0 → f v = 0 := fun v hv => by
    have h1 := hneg v hv.le
    have h2 := hneg (-v) (by rw [dotProduct_neg, hv, neg_zero])
    rw [map_neg] at h2
    linarith
  have hpp : 0 < D.p k ⬝ᵥ D.p k := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.sum_pos (fun j _ => mul_pos (D.price_pos k j) (D.price_pos k j))
      ⟨i, Finset.mem_univ i⟩
  refine ⟨f (D.p k) / (D.p k ⬝ᵥ D.p k), div_nonneg ?_ hpp.le, funext fun i => ?_⟩
  · have := hneg (-D.p k) (by rw [dotProduct_neg]; linarith)
    rw [map_neg] at this
    linarith
  · have := hzero (Pi.single i 1 - (D.p k i / (D.p k ⬝ᵥ D.p k)) • D.p k) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpp.ne']
      simp)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, Pi.smul_apply, smul_eq_mul]
    ring

omit [Fintype κ] [Nonempty κ] in
/-- **The Afriat inequalities from first-order conditions** (Chambers-Echenique, p. 40). Suppose
that a concave `u` weakly rationalizes the data, that the bundles are interior points of `X` at
which `u` is differentiable, and that no observed bundle is satiated. Then there are multipliers
`lam k > 0` with `∇u(x k) = lam k * p k`, and with `U k = u (x k)` they satisfy the Afriat
inequalities. -/
theorem claim_3_1_first_order_afriat [DecidableEq ι] [Nonempty ι] {D : Dataset κ X}
    {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u) (h : D.UtilityRationalizes u)
    (hx : ∀ k, D.x k ∈ interior X) (hd : ∀ k, DifferentiableAt ℝ u (D.x k))
    (hs : ∀ k, ∃ y ∈ X, u (D.x k) < u y) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      (∀ k, (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = lam k • D.p k) ∧
      ∀ k l, u (D.x k) - u (D.x l) ≤ lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  choose lam h0 hg using fun k => claim_3_1_first_order h (hx k) (hd k)
  have hsup : ∀ l, ∀ y ∈ X, u y ≤ u (D.x l) + lam l * (D.p l ⬝ᵥ (y - D.x l)) := by
    intro l y hy
    have h1 : lam l • D.p l ∈ superdifferential X u (D.x l) := by
      rw [claim_1_4_superdifferential_differentiable hu (hx l) (hd l), ← hg l]
      exact Set.mem_singleton _
    have := h1 y hy
    rwa [smul_dotProduct, smul_eq_mul] at this
  refine ⟨lam, fun k => (h0 k).lt_of_ne fun hc => ?_, hg, fun k l => ?_⟩
  · obtain ⟨y, hy, hlt⟩ := hs k
    have := hsup k y hy
    rw [← hc, zero_mul, add_zero] at this
    exact this.not_gt hlt
  · linarith [hsup l _ (D.mem k)]

/-- An instance of the hypotheses of `claim_3_1_first_order_afriat`: the utility `x₁ + x₂` and the
bundle `(1, 1)` bought at prices `(1, 1)`. -/
theorem claim_3_1_first_order_instance :
    ∃ (D : Dataset (Fin 1) {x : Fin 2 → ℝ | 0 ≤ x}) (u : (Fin 2 → ℝ) → ℝ),
      ConcaveOn ℝ {x : Fin 2 → ℝ | 0 ≤ x} u ∧ D.UtilityRationalizes u ∧
      (∀ k, D.x k ∈ interior {x : Fin 2 → ℝ | 0 ≤ x}) ∧
      (∀ k, DifferentiableAt ℝ u (D.x k)) ∧
      ∀ k, ∃ y ∈ {x : Fin 2 → ℝ | 0 ≤ x}, u (D.x k) < u y := by
  refine ⟨⟨fun _ => 1, fun _ => 1, fun _ => (zero_le_one : (0 : Fin 2 → ℝ) ≤ 1),
    fun _ _ => one_pos⟩,
    fun x => x 0 + x 1, ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro k y _ h
    have h' : y 0 + y 1 ≤ 2 := by simpa [dotProduct, Fin.sum_univ_two] using h
    simp only [Pi.one_apply]
    linarith
  · intro k
    refine mem_interior.2 ⟨⋂ i, {x : Fin 2 → ℝ | 0 < x i}, fun x hx i => ?_,
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i),
      Set.mem_iInter.2 fun i => (one_pos : (0 : ℝ) < 1)⟩
    exact (Set.mem_iInter.1 hx i).le
  · intro k
    fun_prop
  · exact fun k => ⟨2, (zero_le_two : (0 : Fin 2 → ℝ) ≤ 2), by norm_num⟩

/-! ### Cyclic monotonicity -/

/-- The correspondence `ρ(y) = ⋃_{k : y = x k} {lam k * p k}`, p. 41. -/
def multiplierCorr {κ ι : Type*} (x p : κ → ι → ℝ) (lam : κ → ℝ) (y : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ k, y = x k ∧ z = lam k • p k}

omit [Fintype κ] [Nonempty κ] in
/-- Stringing together Afriat inequalities along a sequence `k 0, …, k L`, `k L = k 0`, p. 41. -/
theorem claim_3_1_string_inequalities (D : Dataset κ X)
    (h : ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) (L : ℕ) (k : ℕ → κ)
    (hk : k L = k 0) : 0 ≤ ∑ i ∈ Finset.range L,
      lam (k i) * (D.p (k i) ⬝ᵥ (D.x (k (i + 1)) - D.x (k i))) := by
  calc (0 : ℝ) = ∑ i ∈ Finset.range L, (U (k (i + 1)) - U (k i)) := by
        rw [Finset.sum_range_sub fun i => U (k i), hk, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [h (k (i + 1)) (k i)]

omit [Fintype κ] in
/-- **The interpretation on p. 41**: for given `lam > 0`, the correspondence `ρ` is cyclically
monotone iff `lam` can be completed by numbers `U` to a solution of the Afriat inequalities. -/
theorem claim_3_1_cyclicallyMonotone_iff [Finite κ] (D : Dataset κ X) (hlam : ∀ k, 0 < lam k) :
    CyclicallyMonotone X (multiplierCorr D.x D.p lam) ↔
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  have := Fintype.ofFinite κ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  constructor
  · intro h
    have hfin : (⋃ x ∈ X, multiplierCorr D.x D.p lam x).Finite := by
      refine (Set.finite_range fun k => lam k • D.p k).subset fun z hz => ?_
      simp only [Set.mem_iUnion] at hz
      obtain ⟨-, -, k, -, rfl⟩ := hz
      exact ⟨k, rfl⟩
    obtain ⟨u, hu⟩ := ((theorem_1_9_finite_values (ρ := multiplierCorr D.x D.p lam)
      ⟨_, D.mem k₀⟩ (Or.inr ⟨⟨_, Set.mem_biUnion (D.mem k₀) ⟨k₀, rfl, rfl⟩⟩, hfin⟩)).out 1 2
        rfl rfl).1 h
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := hu _ (D.mem l) _ (D.mem k) _ ⟨l, rfl, rfl⟩
    rw [smul_dotProduct, smul_eq_mul] at this
    simp only
    linarith
  · rintro ⟨U, hU⟩
    have : Nonempty κ := ⟨k₀⟩
    refine cyclicallyMonotone_of_supergradient (u := afriatUtility D U lam) ?_
    rintro _ - y - _ ⟨k, rfl, rfl⟩
    have := (afriatUtility_spec D hlam hU).2.2.2.2.2 k y (Set.mem_univ y)
    linarith

omit [Fintype κ] in
/-- **GARP as an ordinal version of cyclic monotonicity** (Chambers-Echenique, p. 41): a dataset
satisfies GARP iff there are `lam k > 0` for which `ρ` is cyclically monotone. -/
theorem claim_3_1_garp_iff_cyclicallyMonotone [Finite κ] (D : Dataset κ X) :
    D.GARP ↔ ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      CyclicallyMonotone X (multiplierCorr D.x D.p lam) := by
  rw [Dataset.garp_iff_matrixGARP]
  constructor
  · intro h
    obtain ⟨U, lam, h⟩ := (matrixGARP_iff_afriatNumbers _).1 h
    exact ⟨lam, h.mult_pos, (claim_3_1_cyclicallyMonotone_iff D h.mult_pos).2
      ⟨U, fun k l => h.ineq l k⟩⟩
  · rintro ⟨lam, hlam, h⟩
    obtain ⟨U, hU⟩ := (claim_3_1_cyclicallyMonotone_iff D hlam).1 h
    exact matrixGARP_of_reduced hlam fun k l _ => hU l k

omit [Fintype κ] in
/-- The rationalizing utility through Theorem 1.9 and Corollary 1.10, p. 41: if `ρ` is cyclically
monotone and `X` is convex, some concave `u` has the supergradients `lam k * p k` at `x k`, and any
such `u` weakly rationalizes the data. -/
theorem claim_3_1_utility_of_cyclicallyMonotone [Finite κ] (D : Dataset κ X)
    (hconv : Convex ℝ X) (hlam : ∀ k, 0 < lam k)
    (h : CyclicallyMonotone X (multiplierCorr D.x D.p lam)) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ X u ∧ ∀ k, IsSupergradient X u (D.x k) (lam k • D.p k)) ∧
      ∀ u : (ι → ℝ) → ℝ, (∀ k, IsSupergradient X u (D.x k) (lam k • D.p k)) →
        D.UtilityRationalizes u := by
  constructor
  · have := Fintype.ofFinite κ
    obtain ⟨U, hU⟩ := (claim_3_1_cyclicallyMonotone_iff D hlam).1 h
    obtain ⟨-, h2, -, -, -, h6⟩ := afriatUtility_spec D hlam hU
    exact ⟨_, h2.subset (Set.subset_univ X) hconv, fun k y _ => h6 k y (Set.mem_univ y)⟩
  · intro u hu k y hy hp
    have h1 := hu k y hy
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sub] at h1
    linarith [mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hp)]

/-! ### Remark 3.7 -/

omit [Fintype κ] [Nonempty κ] in
/-- The true half of Remark 3.7: if `ρ` is monotone for some `lam > 0`, the data satisfy WARP. -/
theorem remark_3_7_warp (D : Dataset κ X) (hlam : ∀ k, 0 < lam k)
    (h : MonotoneCorrespondence X (multiplierCorr D.x D.p lam)) : D.WARP := by
  intro k l hkl hlk
  have := h _ (D.mem k) _ (D.mem l) _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
  simp only [smul_dotProduct, smul_eq_mul, dotProduct_sub] at this
  linarith [mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hkl),
    mul_neg_of_pos_of_neg (hlam l) (sub_neg.2 hlk)]

/-- The computation behind Remark 3.7: three inequalities that no positive `lam` satisfies. -/
theorem no_monotone_multipliers {X : Set (Fin 3 → ℝ)} {x p : Fin 3 → Fin 3 → ℝ}
    (hx : ∀ k, x k ∈ X)
    (h01 : p 1 ⬝ᵥ (x 0 - x 1) ≤ -(p 0 ⬝ᵥ (x 1 - x 0))) (h01' : p 0 ⬝ᵥ (x 1 - x 0) < 0)
    (h12 : p 2 ⬝ᵥ (x 1 - x 2) < -(p 1 ⬝ᵥ (x 2 - x 1))) (h12' : 0 < p 2 ⬝ᵥ (x 1 - x 2))
    (h20 : p 0 ⬝ᵥ (x 2 - x 0) ≤ -(p 2 ⬝ᵥ (x 0 - x 2))) (h20' : p 2 ⬝ᵥ (x 0 - x 2) < 0) :
    ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧ MonotoneCorrespondence X (multiplierCorr x p lam) := by
  rintro ⟨lam, hlam, h⟩
  have key : ∀ k l, 0 ≤ lam k * (p k ⬝ᵥ (x l - x k)) + lam l * (p l ⬝ᵥ (x k - x l)) := by
    intro k l
    have := h _ (hx k) _ (hx l) _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
    simpa only [smul_dotProduct, smul_eq_mul] using this
  have h1 : lam 0 ≤ lam 1 := by
    refine le_of_mul_le_mul_right ?_ (neg_pos.2 h01')
    linarith [key 0 1, mul_le_mul_of_nonneg_left h01 (hlam 1).le]
  have h2 : lam 1 < lam 2 := by
    refine lt_of_mul_lt_mul_right ?_ h12'.le
    linarith [key 1 2, mul_lt_mul_of_pos_left h12 (hlam 1)]
  have h3 : lam 2 ≤ lam 0 := by
    refine le_of_mul_le_mul_right ?_ (neg_pos.2 h20')
    linarith [key 2 0, mul_le_mul_of_nonneg_left h20 (hlam 0).le]
  linarith

/-- **Remark 3.7, the printed data** (Chambers-Echenique, p. 42): `p¹ = (1,0,0)`, `x¹ = (3,3,3)`,
`p² = (0,1,0)`, `x² = (2,2,5)`, `p³ = (0,0,1)`, `x³ = (4,0,4)`. The inequalities of WARP hold, but
`ρ` is not monotone for any `lam > 0`. -/
theorem remark_3_7 :
    let x : Fin 3 → Fin 3 → ℝ := ![![3, 3, 3], ![2, 2, 5], ![4, 0, 4]]
    let p : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (∀ k l, p k ⬝ᵥ x l ≤ p k ⬝ᵥ x k → ¬ p l ⬝ᵥ x k < p l ⬝ᵥ x l) ∧
      ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧
        MonotoneCorrespondence {x : Fin 3 → ℝ | 0 ≤ x} (multiplierCorr x p lam) := by
  intro x p
  constructor
  · simp only [x, p, dotProduct, Fin.sum_univ_three]
    simp only [Fin.forall_fin_succ]
    norm_num
  · refine no_monotone_multipliers (by simp [x, Pi.le_def, Fin.forall_fin_succ])
      ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [x, p, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
      norm_num

/-- **Remark 3.7 with strictly positive prices** (Chambers-Echenique, p. 42): the same bundles at
the prices `(10,1,1)`, `(1,10,1)`, `(1,1,10)`. So monotonicity of `ρ` for some `lam > 0` is not
equivalent to WARP. -/
theorem remark_3_7_positive : ∃ D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x}, D.WARP ∧
    ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧
      MonotoneCorrespondence {x : Fin 3 → ℝ | 0 ≤ x} (multiplierCorr D.x D.p lam) := by
  let D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x} :=
    { x := ![![3, 3, 3], ![2, 2, 5], ![4, 0, 4]]
      p := ![![10, 1, 1], ![1, 10, 1], ![1, 1, 10]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, ?_, no_monotone_multipliers D.mem ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp only [Dataset.WARP, D, dotProduct, Fin.sum_univ_three]
    simp only [Fin.forall_fin_succ]
    norm_num
  all_goals
    simp only [D, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    norm_num

end CE.RationalDemand
