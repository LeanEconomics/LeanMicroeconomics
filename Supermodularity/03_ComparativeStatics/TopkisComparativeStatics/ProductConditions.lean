/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.DerivativeCriteria

/-!
# The sufficient conditions on products of chains

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 76-77: what the conditions of
Theorems 2.8.1 and 2.8.2 on the objective function say when the decision variable and the parameter
are vectors.

* `claim_2_8_product_conditions_iff`: the conditions of Theorem 2.8.1 hold exactly when each pair of
  components of `x`, and each component of `x` with each component of `t`, has increasing
  differences.
* `claim_2_8_derivatives_theorem_2_8_1`, `claim_2_8_derivatives_theorem_2_8_2`: sufficient
  conditions by the signs of second partial derivatives.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- A real function on a finite product that is increasing in each coordinate is increasing. -/
theorem conditions_monotoneOn_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {A : ∀ i, Set (X i)} {g : (∀ i, X i) → ℝ}
    (h : ∀ i, ∀ x ∈ Set.univ.pi A, MonotoneOn (fun a => g (Function.update x i a)) (A i)) :
    MonotoneOn g (Set.univ.pi A) := by
  have := Fintype.ofFinite ι
  intro x hx y hy hxy
  have key : ∀ s : Finset ι, g x ≤ g (s.piecewise y x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hz := piecewise_mem_box hy hx s
      have h1 := h i _ hz (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) (hxy i)
      have h2 : Function.update (s.piecewise y x) i (x i) = s.piecewise y x := by
        rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
      dsimp only at h1
      rw [h2] at h1
      rw [Finset.piecewise_insert]
      exact ih.trans h1
  simpa using key Finset.univ

/-- Increasing differences in `(x, t)` on a product of finite products are increasing differences of
each component of `x` with each component of `t`. -/
theorem conditions_increasingDiff_box_iff {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {X : ι → Type*} {Y : κ → Type*} [∀ i, Preorder (X i)] [∀ j, Preorder (Y j)]
    {f : (∀ i, X i) → (∀ j, Y j) → ℝ} {A : ∀ i, Set (X i)} {B : ∀ j, Set (Y j)} :
    IncreasingDiffOn f (Set.univ.pi A ×ˢ Set.univ.pi B) ↔
      ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B, IncreasingDiffOn
        (fun a b => f (Function.update x i a) (Function.update t j b)) (A i ×ˢ B j) := by
  constructor
  · intro h i j x hx t ht a a' b b' haa hbb h1 h2 h3 h4
    exact h (Function.update_mono haa) (Function.update_mono hbb)
      ⟨update_mem_box hx h1.1, update_mem_box ht h1.2⟩
      ⟨update_mem_box hx h2.1, update_mem_box ht h2.2⟩
      ⟨update_mem_box hx h3.1, update_mem_box ht h3.2⟩
      ⟨update_mem_box hx h4.1, update_mem_box ht h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    refine conditions_monotoneOn_box (g := fun z => f z t - f z s)
      (fun i z hz a ha a' ha' haa => ?_) h1.1 h2.1 hxy
    have h5 := conditions_monotoneOn_box (A := B)
      (g := fun r => f (Function.update z i a') r - f (Function.update z i a) r)
      (fun j r hr b hb b' hb' hbb => ?_) h1.2 h3.2 hst
    · dsimp only at h5 ⊢
      linarith
    · have h6 := h i j z hz r hr haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
      dsimp only at h6 ⊢
      linarith

/-- When `X` and `T` are product sets, the conditions of Theorem 2.8.1 on the objective function
hold exactly when each pair of components of the decision variable `x` are complements and each
component of `x` is complementary with each component of the parameter `t` (Topkis, p. 76). Nothing
is required of pairs of components of `t`. -/
theorem claim_2_8_product_conditions_iff {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {X : ι → Type*} {Y : κ → Type*} [∀ i, LinearOrder (X i)]
    [∀ j, Preorder (Y j)] {f : (∀ i, X i) → (∀ j, Y j) → ℝ} {A : ∀ i, Set (X i)}
    {B : ∀ j, Set (Y j)} :
    ((∀ t ∈ Set.univ.pi B, SupermodularOn (fun x => f x t) (Set.univ.pi A)) ∧
      IncreasingDiffOn f (Set.univ.pi A ×ˢ Set.univ.pi B)) ↔
    (∀ t ∈ Set.univ.pi B, IncreasingDiffPiOn (fun x => f x t) (Set.univ.pi A)) ∧
      ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B, IncreasingDiffOn
        (fun a b => f (Function.update x i a) (Function.update t j b)) (A i ×ˢ B j) :=
  and_congr (forall₂_congr fun _ _ => corollary_2_6_1_box) conditions_increasingDiff_box_iff

/-! ### Second partial derivatives -/

/-- A convex set of real numbers with two distinct points has an interior point. -/
theorem conditions_interior_nonempty {A : Set ℝ} (hA : Convex ℝ A) {a b : ℝ} (ha : a ∈ A)
    (hb : b ∈ A) (hab : a < b) : (interior A).Nonempty := by
  have h : Set.Ioo a b ⊆ interior A :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans (hA.ordConnected.out ha hb)) isOpen_Ioo
  exact (Set.nonempty_Ioo.2 hab).mono h

/-- A function of two real variables with a nonnegative mixed second derivative on a product of
convex sets has increasing differences there; the convex sets may be single points. -/
theorem conditions_increasingDiff_of_deriv2 {g : ℝ → ℝ → ℝ} {A B : Set ℝ} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hd : ∀ a ∈ A, ∀ b ∈ B, DifferentiableAt ℝ (fun x => g x b) a)
    (hd2 : ∀ a ∈ A, ∀ b ∈ B, DifferentiableAt ℝ (fun s => deriv (fun x => g x s) a) b)
    (h : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ deriv (fun s => deriv (fun x => g x s) a) b) :
    IncreasingDiffOn g (A ×ˢ B) := by
  intro x y s t hxy hst h1 h2 h3 h4
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  exact (increasingDiffOn_iff_deriv2 hA (conditions_interior_nonempty hA h1.1 h2.1 hxy') hB
    (conditions_interior_nonempty hB h1.2 h3.2 hst') hd hd2).2 h hxy hst h1 h2 h3 h4

/-- A function on a finite product of convex sets of real numbers whose mixed second partial
derivatives are nonnegative is supermodular. The convex sets may be single points. -/
theorem conditions_supermodular_of_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {A : ι → Set ℝ} (hA : ∀ i, Convex ℝ (A i))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi A, DifferentiableAt ℝ (fun a => g (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv g i (Function.update x j b)) (x j))
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi A, 0 ≤ partialDeriv (partialDeriv g i) j x) :
    SupermodularOn g (Set.univ.pi A) := by
  refine corollary_2_6_1_box.2 (increasingDiffPiOn_box_iff.2 fun i j hij z hz => ?_)
  have hmem : ∀ a ∈ A i, ∀ b ∈ A j,
      Function.update (Function.update z i a) j b ∈ Set.univ.pi A :=
    fun a ha b hb => update_mem_box (update_mem_box hz ha) hb
  have hup : ∀ a b c, Function.update (Function.update (Function.update z i a) j b) i c =
      Function.update (Function.update z i c) j b := fun a b c => by
    rw [Function.update_comm hij.symm, Function.update_idem]
  have hval : ∀ a b, Function.update (Function.update z i a) j b i = a := fun a b => by
    simp [hij]
  have hder : ∀ a b, deriv (fun c => g (Function.update (Function.update z i c) j b)) a =
      partialDeriv g i (Function.update (Function.update z i a) j b) := fun a b => by
    simp only [partialDeriv, hup, hval]
  have key : IncreasingDiffOn (fun a b => g (Function.update (Function.update z i a) j b))
      (A i ×ˢ A j) := by
    refine conditions_increasingDiff_of_deriv2 (hA i) (hA j) (fun a ha b hb => ?_)
      (fun a ha b hb => ?_) fun a ha b hb => ?_
    · have h1 := hd i _ (hmem a ha b hb)
      simpa only [hup, hval] using h1
    · have h1 := hd2 hij _ (hmem a ha b hb)
      simpa only [hder, Function.update_idem, Function.update_self] using h1
    · have h1 := h hij _ (hmem a ha b hb)
      rw [partialDeriv] at h1
      simpa only [hder, Function.update_idem, Function.update_self] using h1
  intro a ha a' ha' haa b hb b' hb' hbb
  exact key haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩

/-- The conditions of Theorem 2.8.1 from second partial derivatives (Topkis, p. 77). Let `X × T` be
contained in a product of convex sets of real numbers on which `f` has the partial derivatives
below. If `∂²f/∂xᵢ∂xₖ ≥ 0` for `i ≠ k` and `∂²f/∂xᵢ∂tⱼ ≥ 0` for all `i` and `j`, then `f x t` is
supermodular in `x` on `X` and has increasing differences on `X × T`. -/
theorem claim_2_8_derivatives_theorem_2_8_1 {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {f : (ι → ℝ) → (κ → ℝ) → ℝ} {A : ι → Set ℝ} {B : κ → Set ℝ}
    {X : Set (ι → ℝ)} {T : Set (κ → ℝ)} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (hX : X ⊆ Set.univ.pi A) (hT : T ⊆ Set.univ.pi B)
    (hd : ∀ t ∈ Set.univ.pi B, ∀ i, ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun a => f (Function.update x i a) t) (x i))
    (hxx : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x t) i (Function.update x k b)) (x k))
    (hxt : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x (Function.update t j b)) i x) (t j))
    (h1 : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      0 ≤ partialDeriv (partialDeriv (fun x => f x t) i) k x)
    (h2 : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (fun t => partialDeriv (fun x => f x t) i x) j t) :
    (∀ t ∈ T, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ T) := by
  constructor
  · exact fun t ht => (conditions_supermodular_of_deriv2 hA (hd t (hT ht)) (hxx t (hT ht))
      (h1 t (hT ht))).mono hX
  · refine IncreasingDiffOn.mono ?_ (Set.prod_mono hX hT)
    refine conditions_increasingDiff_box_iff.2 fun i j x hx t ht => ?_
    have hder : ∀ a s, deriv (fun c => f (Function.update x i c) s) a =
        partialDeriv (fun x => f x s) i (Function.update x i a) := fun a s =>
      (partialDeriv_update (fun x => f x s) i x a).symm
    refine conditions_increasingDiff_of_deriv2 (hA i) (hB j) (fun a ha b hb => ?_)
      (fun a ha b hb => ?_) fun a ha b hb => ?_
    · have h3 := hd _ (update_mem_box ht hb) i _ (update_mem_box hx ha)
      simpa only [Function.update_idem, Function.update_self] using h3
    · have h3 := hxt i j _ (update_mem_box hx ha) _ (update_mem_box ht hb)
      simpa only [hder, Function.update_idem, Function.update_self] using h3
    · have h3 := h2 i j _ (update_mem_box hx ha) _ (update_mem_box ht hb)
      rw [partialDeriv] at h3
      simpa only [hder, Function.update_idem, Function.update_self] using h3

/-- The conditions of Theorem 2.8.2 from second partial derivatives (Topkis, p. 77). If, in addition
to the conditions for Theorem 2.8.1, `∂²f/∂tⱼ∂tₖ ≥ 0` for `j ≠ k`, then `f x t` is supermodular in
`(x, t)` on every subset `S` of the product. -/
theorem claim_2_8_derivatives_theorem_2_8_2 {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {f : (ι → ℝ) → (κ → ℝ) → ℝ} {A : ι → Set ℝ} {B : κ → Set ℝ}
    {S : Set ((ι → ℝ) × (κ → ℝ))} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (hS : S ⊆ Set.univ.pi A ×ˢ Set.univ.pi B)
    (hd : ∀ t ∈ Set.univ.pi B, ∀ i, ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun a => f (Function.update x i a) t) (x i))
    (hxx : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x t) i (Function.update x k b)) (x k))
    (hxt : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x (Function.update t j b)) i x) (t j))
    (hd' : ∀ x ∈ Set.univ.pi A, ∀ j, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => f x (Function.update t j b)) (t j))
    (htt : ∀ x ∈ Set.univ.pi A, ∀ ⦃j k⦄, j ≠ k → ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (f x) j (Function.update t k b)) (t k))
    (h1 : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      0 ≤ partialDeriv (partialDeriv (fun x => f x t) i) k x)
    (h2 : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (fun t => partialDeriv (fun x => f x t) i x) j t)
    (h3 : ∀ x ∈ Set.univ.pi A, ∀ ⦃j k⦄, j ≠ k → ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (partialDeriv (f x) j) k t) :
    SupermodularOn (fun p : (ι → ℝ) × (κ → ℝ) => f p.1 p.2) S := by
  obtain ⟨h4, h5⟩ := claim_2_8_derivatives_theorem_2_8_1 hA hB Set.Subset.rfl Set.Subset.rfl hd hxx
    hxt h1 h2
  exact (theorem_2_6_2_prod (isSublattice_box fun i => example_2_2_5_a (A i))
    (isSublattice_box fun j => example_2_2_5_a (B j)) h5 h4 fun x hx =>
      conditions_supermodular_of_deriv2 hB (hd' x hx) (htt x hx) (h3 x hx)).mono hS

end Topkis.ComparativeStatics
