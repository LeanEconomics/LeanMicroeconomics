/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ConsumerChoice.Slutsky
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Preservation of integrability conditions under aggregation

Kreps I, Problem 13.2(a), pp. 326–327. The actual derivative of fixed-share
aggregate demand is derived by the chain rule. Local common affine income slopes
make its Slutsky matrix the sum of the individual matrices. Symmetry and negative
semidefiniteness follow. Walras law, nonnegativity, homogeneity at compared points,
and continuous differentiability are preserved separately. The local-domain
wrapper does not require the demand formula outside that domain. A global
positive-income corollary is provided separately. The affine identity connects
fixed-share evaluation to every income allocation in the common-affine region.

These are the integrability conditions discussed in Chapter 11, p. 281. This
module proves their preservation, as requested by the exercise; it does not
claim to construct a utility representation from arbitrary differential data.
-/

namespace Kreps.Aggregation
open ConsumerChoice

/-- The continuous linear map that allocates a fixed share of aggregate income. -/
noncomputable def wealthScaleMap {k : ℕ} (a : ℝ) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] ((Fin k → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).prod
    (a • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)

/-- The fixed-share map leaves prices unchanged and scales only income. -/
theorem wealthScaleMap_apply {k : ℕ} (a : ℝ) (p : Fin k → ℝ) (w : ℝ) :
    wealthScaleMap a (p, w) = (p, a * w) := rfl

/-- Aggregate demand along a fixed income-share allocation. -/
def shareAggregate {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (d : ι → DemandFunction k) : DemandFunction k :=
  fun p w => ∑ i, d i p (a i * w)

/-- The sum of individual derivatives composed with their income-share maps. -/
noncomputable def shareAggregateDerivative {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ) := ∑ i, (D i).comp (wealthScaleMap (a i))

/-- The aggregate derivative is derived from actual individual derivatives. -/
theorem shareAggregate_hasFDerivAt {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} {d : ι → DemandFunction k} {p : Fin k → ℝ} {w : ℝ}
    {D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : ∀ i, HasFDerivAt (Function.uncurry (d i)) (D i) (p, a i * w)) :
    HasFDerivAt (Function.uncurry (shareAggregate a d)) (shareAggregateDerivative a D) (p, w) := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (hD i).comp (p, w) (wealthScaleMap (a i)).hasFDerivAt

/-- Aggregate price effects are the sums of individual price effects. -/
theorem shareAggregate_priceEffect {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (l j : Fin k) :
    priceEffect (shareAggregateDerivative a D) l j = ∑ i, priceEffect (D i) l j := by
  simp [priceEffect, shareAggregateDerivative, wealthScaleMap_apply]

/-- Aggregate wealth effects are share-weighted individual wealth effects. -/
theorem shareAggregate_wealthEffect {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (l : Fin k) :
    wealthEffect (shareAggregateDerivative a D) l = ∑ i, a i * wealthEffect (D i) l := by
  simp only [wealthEffect, shareAggregateDerivative, sum_apply,
    ContinuousLinearMap.comp_apply, wealthScaleMap_apply, mul_one, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((0, a i) : (Fin k → ℝ) × ℝ) = a i • (0, 1) := by simp
  rw [he, map_smul]
  rfl

/-- Common income slopes make the aggregate Slutsky matrix the sum of individual matrices. -/
theorem common_income_slutsky_sum {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1)
    (D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)) (x : ι → Fin k → ℝ)
    {b : Fin k → ℝ} (hb : ∀ i l, wealthEffect (D i) l = b l) :
    slutskyMatrix (shareAggregateDerivative a D) (∑ i, x i) = ∑ i, slutskyMatrix (D i) (x i) := by
  ext l j
  simp only [slutskyMatrix, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply]
  rw [shareAggregate_priceEffect, shareAggregate_wealthEffect]
  simp only [hb, ← Finset.sum_mul, ha, one_mul, Finset.mul_sum, Finset.sum_add_distrib]

/-- A finite sum of negative semidefinite substitution matrices is negative semidefinite. -/
theorem matrix_sum_negSemidef {ι : Type*} [Fintype ι] {k : ℕ}
    {S : ι → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ i, NegSemidef (S i)) :
    NegSemidef (∑ i, S i) := by
  intro z
  have he : z ⬝ᵥ (∑ i, S i).mulVec z = ∑ i, z ⬝ᵥ (S i).mulVec z := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [he]
  exact Finset.sum_nonpos (fun i _ => hS i z)

/-- Individual budget exhaustion and shares summing to one imply aggregate budget exhaustion. -/
theorem shareAggregate_walras_at {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ} (hW : ∀ i, p ⬝ᵥ d i p (a i * w) = a i * w) :
    p ⬝ᵥ shareAggregate a d p w = w := by
  simp only [shareAggregate, dotProduct_sum, hW, ← Finset.sum_mul, ha, one_mul]

/-- Individual homogeneity at the compared observations implies aggregate homogeneity. -/
theorem shareAggregate_homogeneous_at {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {p : Fin k → ℝ} {w t : ℝ}
    (hH : ∀ i, d i (t • p) (t * (a i * w)) = d i p (a i * w)) :
    shareAggregate a d (t • p) (t * w) = shareAggregate a d p w := by
  apply Finset.sum_congr rfl
  intro i _
  have he : a i * (t * w) = t * (a i * w) := by ring
  rw [he, hH]

/-- Nonnegative individual bundles sum to a nonnegative aggregate bundle. -/
theorem shareAggregate_nonnegative_at {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {p : Fin k → ℝ} {w : ℝ}
    (hn : ∀ i, 0 ≤ d i p (a i * w)) : 0 ≤ shareAggregate a d p w :=
  Finset.sum_nonneg (fun i _ => hn i)

/-- A locally affine income formula determines the wealth component of an actual derivative. -/
theorem affine_wealth_derivative {k : ℕ} {d : DemandFunction k}
    {p a b : Fin k → ℝ} {w : ℝ} {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, w))
    (haff : (fun y => d p y) =ᶠ[nhds w] fun y => a + y • b) :
    ∀ l, wealthEffect D l = b l := by
  have hpath := hasDerivAt_path hD 0 1
  have hlin : HasDerivAt (fun t : ℝ => a + (w + t) • b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add w).smul_const b).const_add a
  have he : (fun t : ℝ => d (p + t • 0) (w + t * 1)) =ᶠ[nhds 0]
      fun t => a + (w + t) • b := by
    have hc : Filter.Tendsto (fun t : ℝ => w + t) (nhds 0) (nhds w) := by
      have hcont : Continuous (fun t : ℝ => w + t) := by fun_prop
      simpa only [add_zero] using hcont.tendsto (0 : ℝ)
    filter_upwards [hc.eventually haff] with t ht
    simpa using ht
  have hd := hpath.unique (hlin.congr_of_eventuallyEq he)
  intro l
  exact congrFun hd l

/-- A finite sum of symmetric substitution matrices is symmetric. -/
theorem matrix_sum_symmetric {ι : Type*} [Fintype ι] {k : ℕ}
    {S : ι → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ i, (S i).IsSymm) : (∑ i, S i).IsSymm := by
  change (∑ i, S i).transpose = ∑ i, S i
  ext l j
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M l j) (hS i).eq

/-- Problem 13.2(a): the actual aggregate Slutsky matrix equals the sum of individual matrices
and inherits symmetry and negative semidefiniteness, under local common affinity. -/
theorem problem_13_2a_substitution {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ}
    {D : ι → ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : ∀ i, HasFDerivAt (Function.uncurry (d i)) (D i) (p, a i * w))
    {intercept : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (haff : ∀ i, (fun y => d i p y) =ᶠ[nhds (a i * w)] fun y => intercept i + y • b)
    (hS : ∀ i, (slutskyMatrix (D i) (d i p (a i * w))).IsSymm)
    (hN : ∀ i, NegSemidef (slutskyMatrix (D i) (d i p (a i * w)))) :
    let M := slutskyMatrix (fderiv ℝ (Function.uncurry (shareAggregate a d)) (p, w))
      (shareAggregate a d p w)
    M = ∑ i, slutskyMatrix (D i) (d i p (a i * w)) ∧ M.IsSymm ∧ NegSemidef M := by
  dsimp only
  rw [(shareAggregate_hasFDerivAt hD).fderiv]
  have he := common_income_slutsky_sum ha D (fun i => d i p (a i * w))
    (fun i => affine_wealth_derivative (hD i) (haff i))
  unfold shareAggregate
  rw [he]
  exact ⟨rfl, matrix_sum_symmetric hS, matrix_sum_negSemidef hN⟩

/-- Any specified order of continuous differentiability is preserved on the mapped domains. -/
theorem shareAggregate_contDiffOn {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℝ) {d : ι → DemandFunction k} {S : Set ((Fin k → ℝ) × ℝ)}
    {U : ι → Set ((Fin k → ℝ) × ℝ)} {n : WithTop ℕ∞}
    (hd : ∀ i, ContDiffOn ℝ n (Function.uncurry (d i)) (U i))
    (hm : ∀ i, Set.MapsTo (wealthScaleMap (a i)) S (U i)) :
    ContDiffOn ℝ n (Function.uncurry (shareAggregate a d)) S := by
  apply ContDiffOn.sum
  intro i _
  exact (hd i).comp (wealthScaleMap (a i)).contDiff.contDiffOn (hm i)

/-- The Slutsky matrix formed from the actual Frechet derivative of demand. -/
noncomputable def demandSlutsky {k : ℕ} (d : DemandFunction k) (p : Fin k → ℝ) (w : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  slutskyMatrix (fderiv ℝ (Function.uncurry d) (p, w)) (d p w)

/-- Problem 13.2(a), global positive-income corollary: fixed-share aggregation preserves
nonnegativity, Walras law, homogeneity, differentiability, symmetry and negative
semidefiniteness. -/
theorem problem_13_2a {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) (hap : ∀ i, 0 < a i)
    {d : ι → DemandFunction k} (hW : ∀ i, WalrasLaw (d i))
    (hH : ∀ i, HomogeneousZero (d i))
    (hNonneg : ∀ i p w, PWDomain p w → 0 ≤ d i p w)
    (hd : ∀ i p w, PWDomain p w → DifferentiableAt ℝ (Function.uncurry (d i)) (p, w))
    (haff : ∀ p w, PWDomain p w → ∃ intercept : ι → Fin k → ℝ, ∃ b : Fin k → ℝ,
      ∀ i, (fun y => d i p y) =ᶠ[nhds (a i * w)] fun y => intercept i + y • b)
    (hS : ∀ i p w, PWDomain p w → (demandSlutsky (d i) p w).IsSymm)
    (hN : ∀ i p w, PWDomain p w → NegSemidef (demandSlutsky (d i) p w)) :
    WalrasLaw (shareAggregate a d) ∧ HomogeneousZero (shareAggregate a d) ∧
      ∀ p w, PWDomain p w → 0 ≤ shareAggregate a d p w ∧
        DifferentiableAt ℝ (Function.uncurry (shareAggregate a d)) (p, w) ∧
        (demandSlutsky (shareAggregate a d) p w).IsSymm ∧
        NegSemidef (demandSlutsky (shareAggregate a d) p w) := by
  have hdom : ∀ (p : Fin k → ℝ) w, PWDomain p w → ∀ i, PWDomain p (a i * w) :=
    fun p w hp i => ⟨hp.1, mul_pos (hap i) hp.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p w hp
    exact shareAggregate_walras_at ha (fun i => hW i p _ (hdom p w hp i))
  · intro p w t hp ht
    exact shareAggregate_homogeneous_at a (fun i => hH i p _ t (hdom p w hp i) ht)
  · intro p w hp
    have hD := fun i => (hd i p _ (hdom p w hp i)).hasFDerivAt
    obtain ⟨intercept, b, hb⟩ := haff p w hp
    have hmat := problem_13_2a_substitution ha hD hb
      (fun i => hS i p _ (hdom p w hp i)) (fun i => hN i p _ (hdom p w hp i))
    exact ⟨shareAggregate_nonnegative_at a (fun i => hNonneg i p _ (hdom p w hp i)),
      (shareAggregate_hasFDerivAt hD).differentiableAt, hmat.2⟩

/-- With common affine income slopes, the fixed-share formula is aggregate intercept plus total
income times the slope. -/
theorem shareAggregate_affine {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {p : Fin k → ℝ} {w : ℝ} {c : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (hd : ∀ i, d i p (a i * w) = c i + (a i * w) • b) :
    shareAggregate a d p w = (∑ i, c i) + w • b := by
  simp only [shareAggregate, hd, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_mul, ha, one_mul]

/-- Any two income allocations in the common-affine region with equal totals give the same
aggregate demand. -/
theorem affine_aggregate_same_total {ι : Type*} [Fintype ι] {k : ℕ}
    {d : ι → DemandFunction k} {p : Fin k → ℝ} {y z : ι → ℝ}
    {c : ι → Fin k → ℝ} {b : Fin k → ℝ}
    (hy : ∀ i, d i p (y i) = c i + y i • b)
    (hz : ∀ i, d i p (z i) = c i + z i • b) (hs : ∑ i, y i = ∑ i, z i) :
    (∑ i, d i p (y i)) = ∑ i, d i p (z i) := by
  simp only [hy, hz, Finset.sum_add_distrib, ← Finset.sum_smul, hs]

/-- Problem 13.2(a) on the stated local domains: continuous differentiability, Walras law,
nonnegativity and both Slutsky conditions are preserved. -/
theorem problem_13_2a_local {ι : Type*} [Fintype ι] {k : ℕ}
    {a : ι → ℝ} (ha : ∑ i, a i = 1) {d : ι → DemandFunction k}
    {S : Set ((Fin k → ℝ) × ℝ)} {U : ι → Set ((Fin k → ℝ) × ℝ)}
    (hU : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (d i)) (U i))
    (hm : ∀ i, Set.MapsTo (wealthScaleMap (a i)) S (U i))
    (hW : ∀ i q, q ∈ U i → q.1 ⬝ᵥ d i q.1 q.2 = q.2)
    (hn : ∀ i q, q ∈ U i → 0 ≤ d i q.1 q.2)
    (hS : ∀ i q, q ∈ U i → (demandSlutsky (d i) q.1 q.2).IsSymm)
    (hN : ∀ i q, q ∈ U i → NegSemidef (demandSlutsky (d i) q.1 q.2))
    (haff : ∀ q ∈ S, ∃ c : ι → Fin k → ℝ, ∃ b : Fin k → ℝ,
      ∀ i, (fun y => d i q.1 y) =ᶠ[nhds (a i * q.2)] fun y => c i + y • b) :
    ContDiffOn ℝ 1 (Function.uncurry (shareAggregate a d)) S ∧
      ∀ q ∈ S, q.1 ⬝ᵥ shareAggregate a d q.1 q.2 = q.2 ∧
        0 ≤ shareAggregate a d q.1 q.2 ∧
        (demandSlutsky (shareAggregate a d) q.1 q.2).IsSymm ∧
        NegSemidef (demandSlutsky (shareAggregate a d) q.1 q.2) := by
  refine ⟨shareAggregate_contDiffOn a hd hm, ?_⟩
  intro q hq
  have hi : ∀ i, (q.1, a i * q.2) ∈ U i := fun i => hm i hq
  have hD : ∀ i, DifferentiableAt ℝ (Function.uncurry (d i)) (q.1, a i * q.2) := by
    intro i
    exact ((hd i).differentiableOn (by norm_num)).differentiableAt
      ((hU i).mem_nhds (hi i))
  obtain ⟨c, b, hb⟩ := haff q hq
  have hmat := problem_13_2a_substitution ha (fun i => (hD i).hasFDerivAt) hb
    (fun i => hS i (q.1, a i * q.2) (hi i))
    (fun i => hN i (q.1, a i * q.2) (hi i))
  exact ⟨shareAggregate_walras_at ha (fun i => hW i _ (hi i)),
    shareAggregate_nonnegative_at a (fun i => hn i _ (hi i)), hmat.2⟩

end Kreps.Aggregation
