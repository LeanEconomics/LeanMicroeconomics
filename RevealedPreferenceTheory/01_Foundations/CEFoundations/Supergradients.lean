/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Supergradients of concave functions

Chambers and Echenique, *Revealed Preference Theory*, §1.4, pp. 11-12: supergradients and the
superdifferential, Proposition 1.11 (a concave function has a supergradient at every interior point
of its domain; the book omits the proof), and the superdifferential of a concave function at a point
of differentiability. Supplements used later: a function with supergradients everywhere is concave,
and supergradients of monotone functions are nonnegative.

A function `u : X → ℝ` is a function on the whole space of which only the values on `X` matter.
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ]

/-- `p` is a supergradient of `u : X → ℝ` at `x`, p. 11. -/
def IsSupergradient (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (x p : κ → ℝ) : Prop :=
  ∀ y ∈ X, u y ≤ u x + p ⬝ᵥ (y - x)

/-- The superdifferential of `u : X → ℝ` at `x`: the set of its supergradients, p. 12. -/
def superdifferential (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (x : κ → ℝ) : Set (κ → ℝ) :=
  {p | IsSupergradient X u x p}

variable {X : Set (κ → ℝ)} {u : (κ → ℝ) → ℝ}

/-- A linear functional on Euclidean space is the inner product with the vector of its values at the
unit vectors. -/
theorem linear_eq_dotProduct [DecidableEq κ] (f : (κ → ℝ) →ₗ[ℝ] ℝ) (v : κ → ℝ) :
    f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [this, smul_eq_mul, mul_comm]

/-- **Proposition 1.11** (Chambers-Echenique, p. 11): a concave function on a convex `X ⊆ ℝⁿ` has a
supergradient at every interior point of `X`. -/
theorem proposition_1_11 (hu : ConcaveOn ℝ X u) {x : κ → ℝ} (hx : x ∈ interior X) :
    ∃ p : κ → ℝ, ∀ y ∈ X, u y ≤ u x + p ⬝ᵥ (y - x) := by
  classical
  have hcont : ContinuousOn u (interior X) := hu.continuousOn_interior
  have hint : ConcaveOn ℝ (interior X) u := hu.subset interior_subset hu.1.interior
  let H : Set ((κ → ℝ) × ℝ) := {q | q.1 ∈ interior X ∧ q.2 < u q.1}
  have hHc : Convex ℝ H := hint.convex_strict_hypograph
  have hHo : IsOpen H := by
    have h1 : ContinuousOn (fun q : (κ → ℝ) × ℝ => u q.1 - q.2) (interior X ×ˢ Set.univ) :=
      (hcont.comp continuousOn_fst fun q hq => hq.1).sub continuousOn_snd
    have h2 := h1.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ)
      (isOpen_Ioi (a := (0 : ℝ)))
    convert h2 using 1
    ext q
    simp [H]
  have hnot : (x, u x) ∉ H := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hHc hHo hnot
  let g : (κ → ℝ) →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ LinearMap.inl ℝ (κ → ℝ) ℝ
  let c : ℝ := f (0, 1)
  have hsplit : ∀ (y : κ → ℝ) (t : ℝ), f (y, t) = g y + c * t := by
    intro y t
    have : (y, t) = (y, (0 : ℝ)) + t • ((0 : κ → ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc : 0 < c := by
    have := hf (x, u x - 1) ⟨hx, by simp⟩
    rw [hsplit, hsplit] at this
    linarith
  have hin : ∀ y ∈ interior X, c * u y ≤ c * u x - g (y - x) := by
    intro y hy
    rw [map_sub]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hf (y, u y - ε / c) ⟨hy, by simp [div_pos hε hc]⟩
    rw [hsplit, hsplit, mul_sub, mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hall : ∀ y ∈ X, c * u y ≤ c * u x - g (y - x) := by
    intro y hy
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior X :=
      hu.1.combo_interior_self_mem_interior hx hy (by norm_num) (by norm_num) (by norm_num)
    have h1 := hin _ hm
    have h2 := hu.2 (interior_subset hx) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h3 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) := by module
    rw [h3, map_smul] at h1
    simp only [smul_eq_mul] at h1 h2
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  refine ⟨fun i => -(c⁻¹ * g (Pi.single i 1)), fun y hy => ?_⟩
  have h1 := hall y hy
  have h2 : (fun i => -(c⁻¹ * g (Pi.single i 1))) ⬝ᵥ (y - x) = -(c⁻¹ * g (y - x)) := by
    rw [linear_eq_dotProduct g (y - x)]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc).le
  rw [mul_sub, inv_mul_cancel_left₀ hc.ne', inv_mul_cancel_left₀ hc.ne'] at h3
  linarith

/-- Proposition 1.11 in terms of the superdifferential, p. 12. -/
theorem superdifferential_nonempty (hu : ConcaveOn ℝ X u) {x : κ → ℝ} (hx : x ∈ interior X) :
    (superdifferential X u x).Nonempty := proposition_1_11 hu hx

/-- At an interior point where `u` is differentiable, a supergradient can only be the gradient. -/
theorem supergradient_eq_gradient [DecidableEq κ] {x p : κ → ℝ} (hx : x ∈ interior X)
    (hd : DifferentiableAt ℝ u x) (hp : IsSupergradient X u x p) :
    p = fun i => fderiv ℝ u x (Pi.single i 1) := by
  let l : (κ → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (rowFunctional p)
  have hl : ∀ v, l v = p ⬝ᵥ v := fun v => rfl
  have hmax : IsLocalMax (fun y => u y - l y) x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    have := hp y hy
    rw [dotProduct_sub] at this
    rw [hl, hl]
    linarith
  have h0 := hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub l.hasFDerivAt)
  funext i
  have := congrArg (fun f : (κ → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) h0
  simp only [sub_apply, zero_apply, hl] at this
  rw [sub_eq_zero.1 this]
  simp

/-- When a concave `u` is differentiable at an interior point `x`, its superdifferential at `x` is
`{∇u(x)}`, p. 12. The gradient is the vector of partial derivatives. -/
theorem claim_1_4_superdifferential_differentiable [DecidableEq κ] (hu : ConcaveOn ℝ X u)
    {x : κ → ℝ} (hx : x ∈ interior X) (hd : DifferentiableAt ℝ u x) :
    superdifferential X u x = {fun i => fderiv ℝ u x (Pi.single i 1)} := by
  obtain ⟨p, hp⟩ := superdifferential_nonempty hu hx
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun q hq => supergradient_eq_gradient hx hd hq⟩
  rw [← supergradient_eq_gradient hx hd hp]
  exact hp

/-- The interior assumption is needed: at the end point `0` of `[0, ∞)` the zero function has the
gradient `0`, but also the supergradient `1`. -/
theorem claim_1_4_superdifferential_boundary :
    ∃ (X : Set (Fin 1 → ℝ)) (u : (Fin 1 → ℝ) → ℝ), ConcaveOn ℝ X u ∧ (0 : Fin 1 → ℝ) ∈ X ∧
      DifferentiableAt ℝ u 0 ∧ (0 : Fin 1 → ℝ) ∈ superdifferential X u 0 ∧
        (1 : Fin 1 → ℝ) ∈ superdifferential X u 0 := by
  refine ⟨Set.Ici 0, fun _ => 0, concaveOn_const 0 (convex_Ici 0), Set.self_mem_Ici,
    differentiableAt_const 0, fun y _ => by simp, fun y hy => ?_⟩
  have := hy 0
  simpa [dotProduct] using this

/-- The superdifferential correspondence is cyclically monotone; with Corollary 1.10 this is
Rockafellar's characterisation quoted on p. 13. -/
theorem claim_1_4_superdifferential_cyclicallyMonotone (X : Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) :
    CyclicallyMonotone X (superdifferential X u) :=
  cyclicallyMonotone_of_supergradient (u := u) fun x _ y hy z hz => by
    have := hz y hy
    linarith

/-- Rockafellar's characterisation (p. 13) on a convex set: a correspondence with nonempty values is
cyclically monotone iff its values are supergradients of one concave function. -/
theorem claim_1_4_rockafellar {ρ : (κ → ℝ) → Set (κ → ℝ)} (hX : X.Nonempty) (hconv : Convex ℝ X)
    (hne : ∀ x ∈ X, (ρ x).Nonempty) : CyclicallyMonotone X ρ ↔
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧ ∀ x ∈ X, ρ x ⊆ superdifferential X u x := by
  refine ((corollary_1_10 hX hconv (Or.inl hne)).out 1 2 rfl rfl).trans ?_
  refine exists_congr fun u => and_congr_right fun _ => ⟨fun h x hx z hz y hy => ?_,
    fun h x hx y hy z hz => ?_⟩
  · have := h x hx y hy z hz
    linarith
  · have := h x hx hz y hy
    linarith

/-- A function on a convex set with a supergradient at every point is concave. -/
theorem concaveOn_of_supergradients (hX : Convex ℝ X)
    (h : ∀ x ∈ X, ∃ p, IsSupergradient X u x p) : ConcaveOn ℝ X u := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨p, hp⟩ := h _ (hX hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hp x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hp y hy) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  generalize u (a • x + b • y) = w at h1 h2 ⊢
  generalize p ⬝ᵥ x = s at h1 h2
  generalize p ⬝ᵥ y = t at h1 h2
  obtain rfl : b = 1 - a := by linarith
  linarith

/-- On an open convex set, concavity is the same as having a supergradient at every point. -/
theorem concaveOn_iff_supergradients (hX : Convex ℝ X) (ho : IsOpen X) :
    ConcaveOn ℝ X u ↔ ∀ x ∈ X, ∃ p, IsSupergradient X u x p :=
  ⟨fun hu x hx => proposition_1_11 hu (by rwa [ho.interior_eq]), concaveOn_of_supergradients hX⟩

/-- Supergradients of a weakly increasing function on an upward closed set are nonnegative. -/
theorem supergradient_nonneg (hX : IsUpperSet X) {x p : κ → ℝ} (hx : x ∈ X)
    (hu : ∀ y ∈ X, x ≤ y → u x ≤ u y) (hp : IsSupergradient X u x p) (i : κ) : 0 ≤ p i := by
  classical
  have hle : x ≤ x + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have h1 := hu _ (hX hle hx) hle
  have h2 := hp _ (hX hle hx)
  simp only [add_sub_cancel_left, dotProduct_single, mul_one] at h2
  linarith

/-- Supergradients of a strictly increasing function on an upward closed set are positive. -/
theorem supergradient_pos (hX : IsUpperSet X) {x p : κ → ℝ} (hx : x ∈ X)
    (hu : ∀ y ∈ X, x < y → u x < u y) (hp : IsSupergradient X u x p) (i : κ) : 0 < p i := by
  classical
  have hlt : x < x + Pi.single i 1 := lt_add_of_pos_right _ (Pi.single_pos.2 zero_lt_one)
  have h1 := hu _ (hX hlt.le hx) hlt
  have h2 := hp _ (hX hlt.le hx)
  simp only [add_sub_cancel_left, dotProduct_single, mul_one] at h2
  linarith

end CE.Foundations
