/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ImplicitFunction
import ClassicDemandTheory.IndirectEnvelope

/-!
# Smooth Marshallian demand on a locally fixed consumption face

Kreps I, Proposition 11.10, pp. 275–279. The bordered Hessian is represented by its
continuous linear operator on multiplier × active goods; its displayed columns
are proved explicitly. Nonsingularity gives a nonzero multiplier and invertibility
of the true first-order system's Jacobian by the book's row/column scaling.

The implicit-function branch is identified with actual demand using continuity
derived from the earlier Berge theorem. Multipliers come from necessary Kuhn–Tucker
conditions and are continuous by a consumed-good marginal-utility ratio. Neither
demand differentiability, sufficiency of first-order conditions, nor continuity of
a preselected multiplier is an assumption of the final proposition.

Inactive goods are zero-filled by a proved continuous linear embedding. Utility
needs C² only on the nonnegative orthant: after restriction to the active face,
the optimum is interior. The active marginal derivatives are explicitly identified
with the original utility's within-orthant derivatives. Positivity on the active
coordinates at the base point persists by continuity; the complementary zero
coordinates remain fixed in a neighborhood, exactly the book's condition (c).
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A continuous solution of a nonsingular C¹ implicit system is locally C¹ by branch
uniqueness. -/
theorem implicit_contDiffAt_of_continuous_solution
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {F : P × Q → Q} {s : P → Q} {a : P}
    (hF : ContDiffAt ℝ 1 F (a, s a))
    (hinv : ((fderiv ℝ F (a, s a)).comp (ContinuousLinearMap.inr ℝ P Q)).IsInvertible)
    (hs : ContinuousAt s a)
    (heq : ∀ᶠ p in 𝓝 a, F (p, s p) = F (a, s a)) : ContDiffAt ℝ 1 s a := by
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let g := hF.implicitFunction hone hinv
  have hg : ContDiffAt ℝ 1 g a := hF.contDiffAt_implicitFunction hone hinv
  have hnear := hF.eventually_apply_eq_iff_implicitFunction hone hinv
  have hcomp := (continuousAt_id.prodMk hs).eventually hnear
  have he : s =ᶠ[𝓝 a] g := by
    filter_upwards [hcomp, heq] with p hp he
    exact (hp.mp he).symm
  exact hg.congr_of_eventuallyEq he

/-- The bordered Hessian operator: gradient border and derivative-of-gradient lower-right block. -/
noncomputable def borderedOperator {n : ℕ} (g : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
  ((dualityDotCLM g).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight g +
      A.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))

/-- The derivative of the budget and marginal-utility equations in multiplier and active
quantities. -/
noncomputable def demandJacobian {n : ℕ} (p : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
  ((dualityDotCLM p).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (-p) +
      A.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))

/-- Scale only the multiplier coordinate in the bordered-system domain or codomain. -/
noncomputable def scaleFirst {n : ℕ} (a : ℝ) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
  (a • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))

/-- Nonzero scaling of the first coordinate is an invertible continuous linear map. -/
theorem scaleFirst_invertible {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (scaleFirst (n := n) a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := scaleFirst a⁻¹)
  · apply ContinuousLinearMap.ext
    intro v
    simp [scaleFirst, ContinuousLinearMap.comp_apply, ← mul_assoc, mul_inv_cancel₀ ha]
  · apply ContinuousLinearMap.ext
    intro v
    simp [scaleFirst, ContinuousLinearMap.comp_apply, ← mul_assoc, inv_mul_cancel₀ ha]

/-- A nonsingular bordered Hessian excludes a zero multiplier when the gradient equals λp. -/
theorem borderedOperator_multiplier_ne_zero {n : ℕ} {p : Fin n → ℝ}
    {a : ℝ} {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (h : (borderedOperator (a • p) A).IsInvertible) : a ≠ 0 := by
  rintro rfl
  obtain ⟨e, he⟩ := h
  have hz : e (1, 0) = e (0, 0) := by
    change (e : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) (1, 0) =
      (e : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) (0, 0)
    rw [he]
    simp [borderedOperator, dualityDotCLM_apply]
  have hh := congrArg Prod.fst (e.injective hz)
  norm_num at hh

/-- The book's row/column scaling transfers bordered-Hessian nonsingularity to the true
Jacobian. -/
theorem demandJacobian_invertible {n : ℕ} {p : Fin n → ℝ}
    {a : ℝ} {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (h : (borderedOperator (a • p) A).IsInvertible) :
    (demandJacobian p A).IsInvertible := by
  have ha := borderedOperator_multiplier_ne_zero h
  have hi := (scaleFirst_invertible (n := n) (inv_ne_zero ha)).comp
    (h.comp (scaleFirst_invertible (neg_ne_zero.mpr (inv_ne_zero ha))))
  have he : (scaleFirst a⁻¹).comp ((borderedOperator (a • p) A).comp
      (scaleFirst (-a⁻¹))) = demandJacobian p A := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · simp [scaleFirst, borderedOperator, demandJacobian, dualityDotCLM_apply,
        ContinuousLinearMap.comp_apply, smul_dotProduct, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ ha]
    · have hmul : a⁻¹ * (v.1 * a) = v.1 := by
        rw [mul_left_comm, inv_mul_cancel₀ ha, mul_one]
      simpa [scaleFirst, borderedOperator, demandJacobian, ContinuousLinearMap.comp_apply,
        smul_smul, mul_assoc] using congrArg (fun r : ℝ => r • p) hmul
  rwa [he] at hi

/-- The budget equation and all active-good marginal-utility equations, in the printed order. -/
def demandSystem {P : Type*} {n : ℕ} (p : P → Fin n → ℝ) (y : P → ℝ)
    (g : (Fin n → ℝ) → Fin n → ℝ) (v : P × (ℝ × (Fin n → ℝ))) :
    ℝ × (Fin n → ℝ) := (p v.1 ⬝ᵥ v.2.2 - y v.1, g v.2.2 - v.2.1 • p v.1)

/-- C¹ price, income and marginal-utility fields give a C¹ implicit system. -/
theorem demandSystem_contDiffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {p : P → Fin n → ℝ} {y : P → ℝ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {a : P} {b : ℝ × (Fin n → ℝ)} (hp : ContDiffAt ℝ 1 p a)
    (hy : ContDiffAt ℝ 1 y a) (hg : ContDiffAt ℝ 1 g b.2) :
    ContDiffAt ℝ 1 (demandSystem p y g) (a, b) := by
  unfold demandSystem
  apply ContDiffAt.prodMk
  · apply ContDiffAt.sub _ (hy.comp (a, b) contDiffAt_fst)
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_apply ℝ ℝ i _).comp (a, b) (hp.comp (a, b) contDiffAt_fst)).mul
      ((contDiffAt_apply ℝ ℝ i _).comp (a, b) (contDiffAt_snd.comp (a, b) contDiffAt_snd))
  · exact (hg.comp (a, b) (contDiffAt_snd.comp (a, b) contDiffAt_snd)).sub
      ((contDiffAt_fst.comp (a, b) contDiffAt_snd).smul (hp.comp (a, b) contDiffAt_fst))

/-- The exact derivative of the first-order system in its eliminated variables. -/
theorem demandSystem_unknown_derivative {P : Type*} {n : ℕ}
    (p : P → Fin n → ℝ) (y : P → ℝ) {g : (Fin n → ℝ) → Fin n → ℝ}
    (a : P) {b : ℝ × (Fin n → ℝ)} {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hg : HasFDerivAt g A b.2) :
    HasFDerivAt (fun v => demandSystem p y g (a, v)) (demandJacobian (p a) A) b := by
  have hfst := ((dualityDotCLM (p a)).hasFDerivAt.comp b
    (hasFDerivAt_snd (𝕜 := ℝ) (p := b))).sub_const (y a)
  have hsnd := (hg.comp b (hasFDerivAt_snd (𝕜 := ℝ) (p := b))).sub
    (((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (p a)).hasFDerivAt)
  have he : demandJacobian (p a) A =
      ((dualityDotCLM (p a)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).prod
        (A.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)) -
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (p a)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [demandJacobian, ContinuousLinearMap.comp_apply, sub_eq_add_neg, add_comm]
  rw [he]
  convert hfst.prodMk hsnd using 1
  ext v
  · simp [demandSystem, dualityDotCLM_apply]
  · rfl

/-- A continuous solution and multiplier of the nonsingular first-order system give C¹
quantities. -/
theorem demandSystem_solution_contDiffAt {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] {n : ℕ}
    {p : P → Fin n → ℝ} {y l : P → ℝ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {s : P → Fin n → ℝ} {a : P}
    (hp : ContDiffAt ℝ 1 p a) (hy : ContDiffAt ℝ 1 y a)
    (hg : ContDiffAt ℝ 1 g (s a)) (hs : ContinuousAt s a) (hl : ContinuousAt l a)
    (heq : ∀ᶠ q in 𝓝 a, p q ⬝ᵥ s q = y q ∧ g (s q) = l q • p q)
    (hb : (borderedOperator (g (s a)) (fderiv ℝ g (s a))).IsInvertible) :
    ContDiffAt ℝ 1 s a := by
  have hF := demandSystem_contDiffAt (b := (l a, s a)) hp hy hg
  have hd := demandSystem_unknown_derivative p y a (b := (l a, s a))
    ((hg.differentiableAt (by norm_num)).hasFDerivAt)
  have hc : HasFDerivAt (fun v : ℝ × (Fin n → ℝ) => (a, v))
      (ContinuousLinearMap.inr ℝ P (ℝ × (Fin n → ℝ))) (l a, s a) := by
    convert! (hasFDerivAt_const a (l a, s a)).prodMk (hasFDerivAt_id (l a, s a)) using 1
  have hj := hd.unique ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp (l a, s a) hc)
  have hinv : ((fderiv ℝ (demandSystem p y g) (a, (l a, s a))).comp
      (ContinuousLinearMap.inr ℝ P (ℝ × (Fin n → ℝ)))).IsInvertible := by
    rw [← hj]
    rw [heq.self_of_nhds.2] at hb
    exact demandJacobian_invertible hb
  have hzero : ∀ᶠ q in 𝓝 a, demandSystem p y g (q, (l q, s q)) = 0 := by
    filter_upwards [heq] with q hq
    simp [demandSystem, hq.1, hq.2]
  have hsol := implicit_contDiffAt_of_continuous_solution hF hinv (hl.prodMk hs)
    (hzero.mono fun q hq => hq.trans hzero.self_of_nhds.symm)
  exact contDiffAt_snd.comp a hsol

/-- The vector of marginal utilities computed from the Fréchet derivative. -/
noncomputable def marginalGradient {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := gradientVec (fderiv ℝ u x)

/-- Twice continuously differentiable utility has a continuously differentiable marginal
gradient. -/
theorem marginalGradient_contDiffAt {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (marginalGradient u) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    (contDiffAt_const (c := Pi.single i 1))

/-- Strict positivity of a continuous finite vector persists in a neighborhood. -/
theorem positive_near {P : Type*} [TopologicalSpace P] {n : ℕ}
    {f : P → Fin n → ℝ} {a : P} (hf : ContinuousAt f a) (hp : StrictlyPositive (f a)) :
    ∀ᶠ q in 𝓝 a, StrictlyPositive (f q) := by
  change ∀ᶠ q in 𝓝 a, ∀ i, 0 < f q i
  rw [eventually_all]
  intro i
  exact ((continuous_apply i).continuousAt.comp hf).eventually (eventually_gt_nhds (hp i))

/-- At a strictly positive bundle the nonnegative orthant is a neighborhood. -/
theorem positive_orthant_mem_nhds {n : ℕ} {x : Fin n → ℝ} (hx : StrictlyPositive x) :
    nonnegOrthant n ∈ 𝓝 x :=
  (positive_near continuousAt_id hx).mono fun _ h => fun i => (h i).le

/-- A nonsingular bordered Hessian has a nonzero gradient border. -/
theorem borderedOperator_gradient_ne_zero {n : ℕ} {g : Fin n → ℝ}
    {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (h : (borderedOperator g A).IsInvertible) :
    g ≠ 0 := by
  intro hg
  have h' : (borderedOperator ((0 : ℝ) • (0 : Fin n → ℝ)) A).IsInvertible := by
    simpa only [zero_smul, hg] using h
  exact borderedOperator_multiplier_ne_zero h' rfl

/-- Actual interior optimality and budget exhaustion yield C¹ demand under the bordered
condition. -/
theorem interior_optimum_contDiffAt {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant n))
    {p : P → Fin n → ℝ} {y : P → ℝ} {s : P → Fin n → ℝ} {a : P}
    (hp : ContDiffAt ℝ 1 p a) (hy : ContDiffAt ℝ 1 y a)
    (hs : ContinuousAt s a) (hp0 : StrictlyPositive (p a)) (hs0 : StrictlyPositive (s a))
    (hopt : ∀ᶠ q in 𝓝 a, s q ∈ walrasianDemand u (p q) (y q))
    (hbudget : ∀ᶠ q in 𝓝 a, p q ⬝ᵥ s q = y q)
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) : ContDiffAt ℝ 1 s a := by
  have huc : ContDiffAt ℝ 2 u (s a) := hu.contDiffAt (positive_orthant_mem_nhds hs0)
  have hg := marginalGradient_contDiffAt huc
  obtain ⟨j, _⟩ := Function.ne_iff.mp (borderedOperator_gradient_ne_zero hb)
  let l := fun q => marginalGradient u (s q) j / p q j
  have hl : ContinuousAt l a :=
    (((continuous_apply j).continuousAt.comp hg.continuousAt).comp hs).div
      ((continuous_apply j).continuousAt.comp hp.continuousAt) (hp0 j).ne'
  apply demandSystem_solution_contDiffAt (l := l) hp hy hg hs hl ?_ hb
  filter_upwards [hopt, hbudget, positive_near hp.continuousAt hp0, positive_near hs hs0]
    with q hq hqbudget hqp hqs
  have hdu := (hu.contDiffAt (positive_orthant_mem_nhds hqs)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨lam, _, he⟩ := equation_3_D_4 hqp hq hdu.hasFDerivAt hqs
  refine ⟨hqbudget, ?_⟩
  have hgq : marginalGradient u (s q) = lam • p q := he
  have hlq : l q = lam := by
    simp only [l, hgq, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hqp j).ne']
  rw [hlq, hgq]

/-- Embed active-good quantities into the full commodity space, filling inactive goods with
zeros. -/
noncomputable def activeEmbedding {n k : ℕ} (j : Fin n ↪ Fin k) :
    (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (j i) 1)

/-- The active embedding is the sum of its signed coordinate basis contributions. -/
theorem activeEmbedding_apply {n k : ℕ} (j : Fin n ↪ Fin k) (x : Fin n → ℝ) :
    activeEmbedding j x = ∑ i, x i • (Pi.single (j i) 1 : Fin k → ℝ) := by
  simp [activeEmbedding, sum_apply]

/-- The embedding preserves each indexed active coordinate. -/
theorem activeEmbedding_coordinate {n k : ℕ} (j : Fin n ↪ Fin k) (x : Fin n → ℝ)
    (i : Fin n) : activeEmbedding j x (j i) = x i := by
  classical
  rw [activeEmbedding_apply]
  simp [Finset.sum_apply, Pi.single_apply, j.injective.eq_iff]

/-- Every coordinate outside the active index range is zero. -/
theorem activeEmbedding_off {n k : ℕ} (j : Fin n ↪ Fin k) (x : Fin n → ℝ)
    {l : Fin k} (hl : l ∉ Set.range j) : activeEmbedding j x l = 0 := by
  classical
  rw [activeEmbedding_apply]
  have hne : ∀ i, l ≠ j i := fun i he => hl ⟨i, he.symm⟩
  simp [Finset.sum_apply, hne]

/-- A bundle with zero inactive coordinates is exactly the embedding of its active quantities. -/
theorem activeEmbedding_reconstruct {n k : ℕ} (j : Fin n ↪ Fin k) {x : Fin k → ℝ}
    (hx : ∀ l, l ∉ Set.range j → x l = 0) :
    activeEmbedding j (fun i => x (j i)) = x := by
  ext l
  by_cases hl : l ∈ Set.range j
  · obtain ⟨i, rfl⟩ := hl
    exact activeEmbedding_coordinate j _ i
  · rw [activeEmbedding_off j _ hl, hx l hl]

/-- Nonnegative active quantities embed into the original nonnegative consumption orthant. -/
theorem activeEmbedding_nonnegative {n k : ℕ} (j : Fin n ↪ Fin k) {x : Fin n → ℝ}
    (hx : x ∈ nonnegOrthant n) : activeEmbedding j x ∈ nonnegOrthant k := by
  rw [activeEmbedding_apply]
  change 0 ≤ ∑ i, x i • (Pi.single (j i) 1 : Fin k → ℝ)
  exact Finset.sum_nonneg fun i _ =>
    smul_nonneg (hx i) (show (0 : Fin k → ℝ) ≤ Pi.single (j i) 1 from
      Pi.single_nonneg.mpr zero_le_one)

/-- Active-good expenditure is exactly the original full-space budget dot product. -/
theorem activeEmbedding_expenditure {n k : ℕ} (j : Fin n ↪ Fin k)
    (p : Fin k → ℝ) (x : Fin n → ℝ) :
    p ⬝ᵥ activeEmbedding j x = (fun i => p (j i)) ⬝ᵥ x := by
  rw [activeEmbedding_apply]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- C² utility on the full orthant restricts to C² utility on the active input orthant. -/
theorem active_utility_contDiffOn {n k : ℕ} (j : Fin n ↪ Fin k)
    {u : (Fin k → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u (nonnegOrthant k)) :
    ContDiffOn ℝ 2 (fun x => u (activeEmbedding j x)) (nonnegOrthant n) :=
  hu.comp (activeEmbedding j).contDiff.contDiffOn (fun _ hx => activeEmbedding_nonnegative j hx)

/-- An actual full-space consumer optimum induces an optimum for the restricted active-good
problem. -/
theorem active_demand_optimal {n k : ℕ} (j : Fin n ↪ Fin k)
    {u : (Fin k → ℝ) → ℝ} {p x : Fin k → ℝ} {y : ℝ}
    (hx : x ∈ walrasianDemand u p y) (hoff : ∀ l, l ∉ Set.range j → x l = 0) :
    (fun i => x (j i)) ∈ walrasianDemand (fun v => u (activeEmbedding j v))
      (fun i => p (j i)) y := by
  have he := activeEmbedding_reconstruct j hoff
  refine ⟨⟨fun i => hx.1.1 (j i), ?_⟩, ?_⟩
  · rw [← activeEmbedding_expenditure, he]
    exact hx.1.2
  · intro v hv
    change u (activeEmbedding j v) ≤ u (activeEmbedding j (fun i => x (j i)))
    rw [he]
    exact hx.2 (activeEmbedding j v) ⟨activeEmbedding_nonnegative j hv.1,
      by rw [activeEmbedding_expenditure]; exact hv.2⟩

/-- Proposition 11.10: primitive C² utility, local unique demand and fixed active goods imply
locally C¹ demand under the exact bordered-Hessian condition. -/
theorem proposition_11_10 {n k : ℕ} (j : Fin n ↪ Fin k) {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hactive : ∀ i, 0 < s a (j i))
    (hzero : ∀ᶠ q in 𝓝 a, ∀ l, l ∉ Set.range j → s q l = 0)
    (hborder : (borderedOperator
      (marginalGradient (fun v => u (activeEmbedding j v)) (fun i => s a (j i)))
      (fderiv ℝ (marginalGradient (fun v => u (activeEmbedding j v)))
        (fun i => s a (j i)))).IsInvertible) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ 1 s U := by
  let t := fun q : (Fin k → ℝ) × ℝ => fun i => s q (j i)
  let p := fun q : (Fin k → ℝ) × ℝ => fun i => q.1 (j i)
  have hsc := local_demand_continuousAt hu.continuousOn ha hs
  have htc : ContinuousAt t a := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply (j i)).continuousAt.comp hsc
  have hp : ContDiffAt ℝ 1 p a := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiffAt_apply ℝ ℝ (j i) a.1).comp a contDiffAt_fst
  have hopt : ∀ᶠ q in 𝓝 a, t q ∈ walrasianDemand (fun v => u (activeEmbedding j v))
      (p q) q.2 := by
    filter_upwards [hs, hzero] with q hq hz
    exact active_demand_optimal j (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl) hz
  have hbudget : ∀ᶠ q in 𝓝 a, p q ⬝ᵥ t q = q.2 := by
    filter_upwards [hs, hzero] with q hq hz
    have h := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl
      (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl)
    change (fun i => q.1 (j i)) ⬝ᵥ (fun i => s q (j i)) = q.2
    rw [← activeEmbedding_expenditure, activeEmbedding_reconstruct j hz]
    exact h
  have ht := interior_optimum_contDiffAt (active_utility_contDiffOn j hu)
    hp contDiffAt_snd htc (fun i => ha.1 (j i)) hactive hopt hbudget hborder
  have he : s =ᶠ[𝓝 a] fun q => activeEmbedding j (t q) :=
    hzero.mono fun q hq => (activeEmbedding_reconstruct j hq).symm
  have hsd := ((activeEmbedding j).contDiff.contDiffAt.comp a ht).congr_of_eventuallyEq he
  obtain ⟨U, hU, hcd⟩ := hsd.contDiffOn (le_refl 1) (by norm_num)
  obtain ⟨V, hVU, hVo, haV⟩ := mem_nhds_iff.mp hU
  exact ⟨V, hVo, haV, hcd.mono hVU⟩

/-- The bordered operator has the printed gradient border and Hessian lower-right block. -/
theorem borderedOperator_coordinates {n : ℕ} (g : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (r : ℝ) (v : Fin n → ℝ) :
    borderedOperator g A (r, v) = (g ⬝ᵥ v, r • g + A v) := by
  simp [borderedOperator, dualityDotCLM_apply, ContinuousLinearMap.comp_apply]

/-- The operator's columns are the zero/gradient first column and the gradient/Hessian active
columns. -/
theorem borderedOperator_basis {n : ℕ} (g : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    borderedOperator g A (1, 0) = (0, g) ∧
      ∀ i, borderedOperator g A (0, Pi.single i 1) = (g i, A (Pi.single i 1)) := by
  constructor
  · simp [borderedOperator_coordinates]
  · intro i
    simp [borderedOperator_coordinates]

/-- Each active coordinate basis vector maps to its original commodity basis vector. -/
theorem activeEmbedding_basis {n k : ℕ} (j : Fin n ↪ Fin k) (i : Fin n) :
    activeEmbedding j (Pi.single i 1) = Pi.single (j i) 1 := by
  classical
  rw [activeEmbedding_apply]
  simp [Pi.single_apply]

/-- Restricted marginal utilities are the original utility's within-orthant derivatives in
active directions. -/
theorem active_marginalGradient {n k : ℕ} (j : Fin n ↪ Fin k)
    {u : (Fin k → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    {x : Fin n → ℝ} (hx : StrictlyPositive x) (i : Fin n) :
    marginalGradient (fun v => u (activeEmbedding j v)) x i =
      fderivWithin ℝ u (nonnegOrthant k) (activeEmbedding j x) (Pi.single (j i) 1) := by
  have hux := (hu.differentiableOn (by norm_num) _
    (activeEmbedding_nonnegative j (fun i => (hx i).le))).hasFDerivWithinAt
  have hc := hux.comp x (activeEmbedding j).hasFDerivWithinAt
    (fun _ hx => activeEmbedding_nonnegative j hx)
  have hd := hc.hasFDerivAt (positive_orthant_mem_nhds hx)
  change fderiv ℝ (u ∘ activeEmbedding j) x (Pi.single i 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, activeEmbedding_basis]

end Kreps.ClassicDemandTheory
