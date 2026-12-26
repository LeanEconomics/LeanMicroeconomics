/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Increasing differences and derivatives

Topkis, *Supermodularity and Complementarity*, p. 42 (and pp. 43-44, 53-54, where the criteria are
used): a differentiable function on `ℝⁿ` has increasing differences exactly when each partial
derivative is increasing in every other variable, and a twice differentiable one exactly when all
the mixed second partial derivatives are nonnegative.

* `partialDeriv f i x` is the derivative of `f` in coordinate `i` alone. It equals
  `fderiv ℝ f x (Pi.single i 1)` where `f` is differentiable (`partialDeriv_eq_fderiv`).
* The criteria are proved on boxes `Set.univ.pi S`, where each `S i` is convex with nonempty
  interior; `S i = Set.univ` gives the statements of the book.
* For functions `f x t` with `x` real, the parameter `t` may lie in any ordered set (suffix
  `_param`).
* The criteria with the derivatives only in the interior and `f` continuous on the box
  (suffix `_interior`) apply to cost functions on the nonnegative orthant.
-/

namespace Topkis.SupermodularFunctions

/-! ### One real variable and a parameter -/

/-- For `f x t` differentiable in the real variable `x`, increasing differences in `(x, t)` mean
that the derivative in `x` is increasing in `t`. The parameter `t` lies in an ordered set. -/
theorem increasingDiffOn_iff_deriv_param {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ} {A : Set ℝ}
    {T : Set τ} (hA : Convex ℝ A) (hne : (interior A).Nonempty)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a) :
    IncreasingDiffOn f (A ×ˢ T) ↔ ∀ a ∈ A, MonotoneOn (fun t => deriv (fun x => f x t) a) T := by
  constructor
  · intro h a ha s hs t ht hst
    have hmono : MonotoneOn (fun x => f x t - f x s) A := fun x hx y hy hxy =>
      h hxy hst ⟨hx, hs⟩ ⟨hy, hs⟩ ⟨hx, ht⟩ ⟨hy, ht⟩
    have h1 : 0 ≤ derivWithin (fun x => f x t - f x s) A a := hmono.derivWithin_nonneg
    have h2 := (hd a ha t ht).sub (hd a ha s hs)
    have h3 := h2.derivWithin (uniqueDiffOn_convex hA hne a ha)
    have h4 := deriv_fun_sub (hd a ha t ht) (hd a ha s hs)
    have h5 : derivWithin (fun x => f x t - f x s) A a = deriv (fun x => f x t - f x s) a := h3
    simp only
    linarith
  · intro h x y s t hxy hst hxs hys hxt _
    have hs : s ∈ T := hxs.2
    have ht : t ∈ T := hxt.2
    have hmono : MonotoneOn (fun x => f x t - f x s) A := by
      refine monotoneOn_of_deriv_nonneg hA (fun a ha =>
        ((hd a ha t ht).sub (hd a ha s hs)).continuousAt.continuousWithinAt) (fun a ha =>
        ((hd a (interior_subset ha) t ht).sub
          (hd a (interior_subset ha) s hs)).differentiableWithinAt) fun a ha => ?_
      rw [deriv_fun_sub (hd a (interior_subset ha) t ht) (hd a (interior_subset ha) s hs)]
      exact sub_nonneg.2 (h a (interior_subset ha) hs ht hst)
    exact hmono hxs.1 hys.1 hxy

/-- The strict criterion: if the derivative in `x` is strictly increasing in the parameter, the
function has strictly increasing differences. -/
theorem strictIncreasingDiffOn_of_deriv_param {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ}
    {A : Set ℝ} {T : Set τ} (hA : Convex ℝ A)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (h : ∀ a ∈ A, StrictMonoOn (fun t => deriv (fun x => f x t) a) T) :
    StrictIncreasingDiffOn f (A ×ˢ T) := by
  intro x y s t hxy hst hxs hys hxt _
  have hs : s ∈ T := hxs.2
  have ht : t ∈ T := hxt.2
  have hmono : StrictMonoOn (fun x => f x t - f x s) A := by
    refine strictMonoOn_of_deriv_pos hA (fun a ha =>
      ((hd a ha t ht).sub (hd a ha s hs)).continuousAt.continuousWithinAt) fun a ha => ?_
    rw [deriv_fun_sub (hd a (interior_subset ha) t ht) (hd a (interior_subset ha) s hs)]
    exact sub_pos.2 (h a (interior_subset ha) hs ht hst)
  exact hmono hxs.1 hys.1 hxy

/-- A function that is differentiable at the points of a convex set with nonempty interior is
increasing there exactly when its derivative is nonnegative. -/
theorem monotoneOn_iff_deriv_nonneg {g : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (hne : (interior T).Nonempty) (hd : ∀ t ∈ T, DifferentiableAt ℝ g t) :
    MonotoneOn g T ↔ ∀ t ∈ T, 0 ≤ deriv g t := by
  refine ⟨fun h t ht => ?_, fun h => monotoneOn_of_deriv_nonneg hT
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt)
    fun t ht => h t (interior_subset ht)⟩
  rw [← (hd t ht).derivWithin (uniqueDiffOn_convex hT hne t ht)]
  exact h.derivWithin_nonneg

/-- The second-derivative criterion for functions `f x t` of two real variables. -/
theorem increasingDiffOn_iff_deriv2 {f : ℝ → ℝ → ℝ} {A T : Set ℝ} (hA : Convex ℝ A)
    (hAne : (interior A).Nonempty) (hT : Convex ℝ T) (hTne : (interior T).Nonempty)
    (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (hd2 : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun s => deriv (fun x => f x s) a) t) :
    IncreasingDiffOn f (A ×ˢ T) ↔
      ∀ a ∈ A, ∀ t ∈ T, 0 ≤ deriv (fun s => deriv (fun x => f x s) a) t := by
  rw [increasingDiffOn_iff_deriv_param hA hAne hd]
  exact forall₂_congr fun a ha => monotoneOn_iff_deriv_nonneg hT hTne (hd2 a ha)

/-- A positive mixed second derivative gives strictly increasing differences. -/
theorem strictIncreasingDiffOn_of_deriv2_pos {f : ℝ → ℝ → ℝ} {A T : Set ℝ} (hA : Convex ℝ A)
    (hT : Convex ℝ T) (hd : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun x => f x t) a)
    (hd2 : ∀ a ∈ A, ∀ t ∈ T, DifferentiableAt ℝ (fun s => deriv (fun x => f x s) a) t)
    (h : ∀ a ∈ A, ∀ t ∈ T, 0 < deriv (fun s => deriv (fun x => f x s) a) t) :
    StrictIncreasingDiffOn f (A ×ˢ T) :=
  strictIncreasingDiffOn_of_deriv_param hA hd fun a ha => strictMonoOn_of_deriv_pos hT
    (fun t ht => (hd2 a ha t ht).continuousAt.continuousWithinAt)
    fun t ht => h a ha t (interior_subset ht)

/-! ### Partial derivatives -/

/-- The **partial derivative** of `f` with respect to coordinate `i` at `x`. -/
noncomputable def partialDeriv {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (x : ι → ℝ) : ℝ :=
  deriv (fun a => f (Function.update x i a)) (x i)

/-- Where `f` is differentiable, the partial derivative is the Fréchet derivative applied to the
unit vector. -/
theorem partialDeriv_eq_fderiv {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {i : ι}
    {x : ι → ℝ} (h : DifferentiableAt ℝ f x) :
    partialDeriv f i x = fderiv ℝ f x (Pi.single i 1) := by
  cases nonempty_fintype ι
  have h1 := hasDerivAt_update x i (x i)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact (h2.comp_hasDerivAt (x i) h1).deriv

/-- A differentiable function is differentiable in each coordinate. -/
theorem differentiableAt_update {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {i : ι}
    {x : ι → ℝ} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i) := by
  cases nonempty_fintype ι
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact (h2.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).differentiableAt

/-- The partial derivative of the negative. -/
theorem partialDeriv_neg {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) :
    partialDeriv (fun x => -f x) i = fun x => -partialDeriv f i x := by
  funext x
  exact deriv.fun_neg

/-- The partial derivative at a point where coordinate `i` is changed. -/
theorem partialDeriv_update {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ)
    (a : ℝ) : partialDeriv f i (Function.update x i a) =
      deriv (fun c => f (Function.update x i c)) a := by
  simp [partialDeriv]

/-! ### The criteria for functions of several variables -/

/-- The first-derivative criterion on a box: `f` has increasing differences exactly when each
partial derivative is increasing in every other coordinate. -/
theorem claim_2_6_deriv_box {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      MonotoneOn (fun b => partialDeriv f i (Function.update x j b)) (S j) := by
  rw [increasingDiffPiOn_box_iff]
  refine forall₂_congr fun i j => forall_congr' fun hij => ?_
  have e : ∀ x : ι → ℝ, ∀ a b, partialDeriv f i (Function.update (Function.update x i a) j b) =
      deriv (fun c => f (Function.update (Function.update x i c) j b)) a := by
    intro x a b
    rw [Function.update_comm hij, partialDeriv_update]
    simp only [Function.update_comm hij]
  have hd' : ∀ x ∈ Set.univ.pi S, ∀ a ∈ S i, ∀ b ∈ S j,
      DifferentiableAt ℝ (fun c => f (Function.update (Function.update x i c) j b)) a := by
    intro x hx a ha b hb
    have := hd i _ (update_mem_box (update_mem_box hx hb) ha)
    simpa [Function.update_comm hij] using this
  constructor
  · intro h x hx
    have := (increasingDiffOn_iff_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (hS i) (hne i) (hd' x hx)).1
      (fun a a' b b' h1 h2 m1 m2 m3 _ => h x hx a m1.1 a' m2.1 h1 b m1.2 b' m3.2 h2)
      (x i) (hx i trivial)
    intro b hb b' hb' hbb
    have := this hb hb' hbb
    simp only [← e, Function.update_eq_self] at this
    exact this
  · intro h x hx a ha a' ha' haa b hb b' hb' hbb
    refine (increasingDiffOn_iff_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (T := S j) (hS i) (hne i) (hd' x hx)).2 ?_
      haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
    intro c hc b hb b' hb' hbb
    have := h _ (update_mem_box hx hc) hb hb' hbb
    simp only [e] at this
    exact this

/-- The second-derivative criterion on a box: `f` has increasing differences exactly when all the
mixed second partial derivatives are nonnegative. -/
theorem claim_2_6_deriv2_box {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      0 ≤ partialDeriv (partialDeriv f i) j x := by
  rw [claim_2_6_deriv_box hS hne hd]
  refine forall₂_congr fun i j => forall_congr' fun hij => ?_
  have hd2' : ∀ x ∈ Set.univ.pi S, ∀ b ∈ S j,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) b := by
    intro x hx b hb
    simpa using hd2 hij _ (update_mem_box hx hb)
  constructor
  · intro h x hx
    exact (monotoneOn_iff_deriv_nonneg (hS j) (hne j) (hd2' x hx)).1 (h x hx) (x j) (hx j trivial)
  · intro h x hx
    refine (monotoneOn_iff_deriv_nonneg (hS j) (hne j) (hd2' x hx)).2 fun b hb => ?_
    simpa [partialDeriv_update (partialDeriv f i) j x b] using h _ (update_mem_box hx hb)

/-- The second-derivative criterion on a box for decreasing differences. -/
theorem claim_2_6_deriv2_box_decreasing {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    DecreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      partialDeriv (partialDeriv f i) j x ≤ 0 := by
  have := claim_2_6_deriv2_box (f := fun x => -f x) hS hne (fun i x hx => (hd i x hx).neg)
    (fun i j hij x hx => by
      rw [partialDeriv_neg]
      exact (hd2 hij x hx).neg)
  rw [DecreasingDiffPiOn, this]
  simp only [partialDeriv_neg, Left.nonneg_neg_iff]

/-- Positive mixed second partial derivatives on a box give strictly increasing differences. -/
theorem strictIncreasingDiffPiOn_of_deriv2_pos {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j))
    (h : ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S, 0 < partialDeriv (partialDeriv f i) j x) :
    StrictIncreasingDiffPiOn f (Set.univ.pi S) := by
  rw [strictIncreasingDiffPiOn_box_iff]
  intro i j hij x hx a ha a' ha' haa b hb b' hb' hbb
  have e : ∀ a b, deriv (fun c => f (Function.update (Function.update x i c) j b)) a =
      partialDeriv f i (Function.update (Function.update x i a) j b) := by
    intro a b
    rw [Function.update_comm hij, partialDeriv_update]
    simp only [Function.update_comm hij]
  refine strictIncreasingDiffOn_of_deriv_param (f := fun a b =>
      f (Function.update (Function.update x i a) j b)) (T := S j) (hS i) ?_ ?_
      haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
  · intro a ha b hb
    have := hd i _ (update_mem_box (update_mem_box hx hb) ha)
    simpa [Function.update_comm hij] using this
  · intro a ha
    simp only [e]
    have hxa := update_mem_box hx ha
    refine strictMonoOn_of_deriv_pos (hS j) (fun b hb => ?_) fun b hb => ?_
    · have := hd2 hij _ (update_mem_box hxa hb)
      simp only [Function.update_idem, Function.update_self] at this
      exact this.continuousAt.continuousWithinAt
    · rw [← partialDeriv_update (partialDeriv f i) j]
      exact h hij _ (update_mem_box hxa (interior_subset hb))

/-- **First-derivative criterion** (Topkis, p. 42): a differentiable function on `ℝⁿ` has
increasing differences if and only if `∂f/∂xᵢ` is increasing in `xⱼ` for all distinct `i`, `j`. -/
theorem claim_2_6_deriv {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) : IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x,
      Monotone fun b => fderiv ℝ f (Function.update x j b) (Pi.single i 1) := by
  rw [← box_univ, claim_2_6_deriv_box (fun _ => convex_univ) (by simp)
    fun i x _ => differentiableAt_update (hf x)]
  simp [partialDeriv_eq_fderiv (hf _), monotoneOn_univ]

/-- A twice continuously differentiable function meets the hypotheses of the second-derivative
criteria. -/
theorem differentiableAt_partialDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (h : ContDiffAt ℝ 2 f x) (i : ι) : DifferentiableAt ℝ (partialDeriv f i) x := by
  have h1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  exact partialDeriv_eq_fderiv hy

/-- **Second-derivative criterion** (Topkis, p. 42): a twice differentiable function on `ℝⁿ` has
increasing differences if and only if `∂²f/∂xᵢ∂xⱼ ≥ 0` for all distinct `i`, `j`. Differentiability
of the derivative is enough; it need not be continuous. -/
theorem claim_2_6_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f)) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x,
      0 ≤ partialDeriv (partialDeriv f i) j x := by
  cases nonempty_fintype ι
  have h : ∀ i, Differentiable ℝ (partialDeriv f i) := by
    intro i
    have : partialDeriv f i = fun y => fderiv ℝ f y (Pi.single i 1) :=
      funext fun y => partialDeriv_eq_fderiv (hf y)
    rw [this]
    exact hf2.clm_apply (differentiable_const _)
  rw [← box_univ, claim_2_6_deriv2_box (fun _ => convex_univ) (by simp)
    (fun i x _ => differentiableAt_update (hf x)) fun i j _ x _ => differentiableAt_update (h i x)]
  simp

/-- The second-derivative criterion for supermodular functions on a box in `ℝⁿ` (Topkis, p. 44):
a condition on the mixed second partial derivatives. -/
theorem claim_2_6_supermodular_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    SupermodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      0 ≤ partialDeriv (partialDeriv f i) j x :=
  corollary_2_6_1_box.trans (claim_2_6_deriv2_box hS hne hd hd2)

/-- The second-derivative criterion for submodular functions on a box in `ℝⁿ`. -/
theorem claim_2_6_submodular_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hd : ∀ i, ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    SubmodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ Set.univ.pi S,
      partialDeriv (partialDeriv f i) j x ≤ 0 :=
  corollary_2_6_1_box_submodular.trans (claim_2_6_deriv2_box_decreasing hS hne hd hd2)

/-! ### Derivatives in the interior only -/

/-- If `f` is continuous on a box and has increasing differences on the interior of the box, then it
has increasing differences on the whole box. -/
theorem increasingDiffPiOn_of_interior {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hf : ContinuousOn f (Set.univ.pi S))
    (h : IncreasingDiffPiOn f (Set.univ.pi fun i => interior (S i))) :
    IncreasingDiffPiOn f (Set.univ.pi S) := by
  choose c hc using hne
  rw [increasingDiffPiOn_box_iff] at h ⊢
  intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
  -- move every point a little towards `c`
  set m : ℝ → ι → ℝ → ℝ := fun ε k w => (1 - ε) * w + ε * c k with hm
  have hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ∀ w ∈ S k, m ε k w ∈ interior (S k) := by
    intro ε hε k w hw
    have := (hS k).combo_self_interior_mem_interior hw (hc k) (a := 1 - ε) (b := ε)
      (by linarith [hε.2]) hε.1 (by ring)
    simpa [hm] using this
  have hmono : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ∀ v w, v ≤ w → m ε k v ≤ m ε k w := by
    intro ε hε k v w hvw
    have := mul_le_mul_of_nonneg_left hvw (by linarith [hε.2] : (0 : ℝ) ≤ 1 - ε)
    simp only [hm]
    linarith
  have hup : ∀ ε, ∀ p q, (fun k => m ε k (Function.update (Function.update z i p) j q k)) =
      Function.update (Function.update (fun k => m ε k (z k)) i (m ε i p)) j (m ε j q) := by
    intro ε p q
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  have hlim : ∀ w ∈ Set.univ.pi S, Filter.Tendsto (fun ε => f fun k => m ε k (w k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f w)) := by
    intro w hw
    refine (hf w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hcont : Continuous fun ε : ℝ => fun k => m ε k (w k) := by
        refine continuous_pi fun k => ?_
        simp only [hm]
        fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hm] using this
    · filter_upwards [hev] with ε hε k _
      exact interior_subset (hmem ε hε k _ (hw k trivial))
  have p1 := update_mem_box (update_mem_box hz ha) hb
  have p2 := update_mem_box (update_mem_box hz ha) hb'
  have p3 := update_mem_box (update_mem_box hz ha') hb
  have p4 := update_mem_box (update_mem_box hz ha') hb'
  refine le_of_tendsto_of_tendsto ((hlim _ p2).sub (hlim _ p1)) ((hlim _ p4).sub (hlim _ p3)) ?_
  filter_upwards [hev] with ε hε
  simp only [hup]
  exact h hij _ (fun k _ => hmem ε hε k _ (hz k trivial)) _ (hmem ε hε i a ha) _
    (hmem ε hε i a' ha') (hmono ε hε i _ _ haa) _ (hmem ε hε j b hb) _ (hmem ε hε j b' hb')
    (hmono ε hε j _ _ hbb)

/-- The second-derivative criterion with the derivatives only in the interior: `f` is continuous on
the box and has the partial derivatives at interior points. -/
theorem claim_2_6_deriv2_interior {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {S : ι → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hne : ∀ i, (interior (S i)).Nonempty)
    (hf : ContinuousOn f (Set.univ.pi S))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi fun i => interior (S i),
      DifferentiableAt ℝ (fun a => f (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi fun i => interior (S i),
      DifferentiableAt ℝ (fun b => partialDeriv f i (Function.update x j b)) (x j)) :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      ∀ x ∈ Set.univ.pi fun i => interior (S i), 0 ≤ partialDeriv (partialDeriv f i) j x := by
  rw [← claim_2_6_deriv2_box (fun i => (hS i).interior) (by simpa using hne) hd hd2]
  exact ⟨fun h => h.mono (Set.pi_mono fun _ _ => interior_subset),
    increasingDiffPiOn_of_interior hS hne hf⟩

end Topkis.SupermodularFunctions
