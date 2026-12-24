/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.DerivativeCriteria
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strictly increasing optimal selections

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 79-80: Theorem 2.8.5 (Amir), which
strengthens the hypotheses of Theorem 2.8.4 so that a component of the optimal solution increases
strictly.

The general statement `theorem_2_8_5_within` uses a derivative of `f x t` in `x` within the convex
set `X`, so that `f` need not be defined outside `X`; `theorem_2_8_5` is the statement with partial
derivatives. That `X` is a sublattice is not needed.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- Directional derivatives are ordered as the increments of two functions along a segment. -/
theorem strict_derivative_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → ℝ}
    {g' h' : E →L[ℝ] ℝ} {X : Set E} {x y e : E} {ε' : ℝ} (hε : 0 < ε')
    (hg : HasFDerivWithinAt g g' X x) (hh : HasFDerivWithinAt h h' X y)
    (hx : ∀ ε ∈ Set.Icc 0 ε', x + ε • e ∈ X) (hy : ∀ ε ∈ Set.Icc 0 ε', y + ε • e ∈ X)
    (hle : ∀ ε ∈ Set.Icc 0 ε', g (x + ε • e) - g x ≤ h (y + ε • e) - h y) : g' e ≤ h' e := by
  have ray : ∀ z : E, HasDerivWithinAt (fun ε : ℝ => z + ε • e) e (Set.Icc 0 ε') 0 := fun z => by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z).hasDerivWithinAt
  have h0 : ∀ z : E, z + (0 : ℝ) • e = z := fun z => by simp
  have d1 := HasFDerivWithinAt.comp_hasDerivWithinAt (l := g) (0 : ℝ)
    (by rw [h0]; exact hg) (ray x) hx
  have d2 := HasFDerivWithinAt.comp_hasDerivWithinAt (l := h) (0 : ℝ)
    (by rw [h0]; exact hh) (ray y) hy
  have d := hasDerivWithinAt_iff_tendsto_slope.1 (d2.sub d1)
  have hset : Set.Icc (0 : ℝ) ε' \ {0} = Set.Ioc 0 ε' := Set.Icc_sdiff_left
  rw [hset, nhdsWithin_Ioc_eq_nhdsGT hε] at d
  have hpos : 0 ≤ h' e - g' e := by
    refine ge_of_tendsto d ?_
    filter_upwards [Ioc_mem_nhdsGT hε] with ε h1
    have h2 := hle ε ⟨h1.1.le, h1.2⟩
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [h1.1])
    simp only [Pi.sub_apply, Function.comp_apply, h0]
    linarith
  linarith

/-- A maximum along a segment that starts at the maximizer has a derivative that is not positive. -/
theorem strict_derivative_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {X : Set E} {x e : E} {ε' : ℝ} (hε : 0 < ε')
    (hg : HasFDerivWithinAt g g' X x) (hx : ∀ ε ∈ Set.Icc 0 ε', x + ε • e ∈ X)
    (hle : ∀ ε ∈ Set.Icc 0 ε', g (x + ε • e) ≤ g x) : g' e ≤ 0 := by
  have h := strict_derivative_le hε hg (hasFDerivWithinAt_const (0 : ℝ) x X) hx hx
    fun ε h1 => by linarith [hle ε h1]
  simpa using h

/-- If the partial derivatives of `f x t` in the components of `x` are strictly increasing in `t` on
a convex set `X`, then `f` has strictly increasing differences on `X × D` (Topkis, proof of Theorem
2.8.5, p. 79). -/
theorem claim_2_8_strictIncreasingDiff_of_derivative {ι τ : Type*} [Finite ι] [DecidableEq ι]
    [Preorder τ] {f : (ι → ℝ) → τ → ℝ} {f' : (ι → ℝ) → τ → ((ι → ℝ) →L[ℝ] ℝ)} {X : Set (ι → ℝ)}
    {D : Set τ} (hX : Convex ℝ X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, HasFDerivWithinAt (fun x => f x t) (f' x t) X x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => f' x t (Pi.single i 1)) D) :
    StrictIncreasingDiffOn f (X ×ˢ D) := by
  have := Fintype.ofFinite ι
  rintro x y s t hxy hst ⟨hx, hs⟩ ⟨hy, -⟩ ⟨-, ht⟩ -
  dsimp only at hx hy hs ht
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
  have hseg : Set.MapsTo (fun r : ℝ => x + r • (y - x)) (Set.Icc 0 1) X :=
    fun r hr => hX.add_smul_sub_mem hx hy hr
  have ray : ∀ r : ℝ, HasDerivWithinAt (fun r : ℝ => x + r • (y - x)) (y - x) (Set.Icc 0 1) r :=
    fun r => by simpa using (((hasDerivAt_id r).smul_const (y - x)).const_add x).hasDerivWithinAt
  have hder : ∀ q ∈ D, ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      ((fun x => f x q) ∘ fun r : ℝ => x + r • (y - x)) (f' (x + r • (y - x)) q (y - x))
      (Set.Icc 0 1) r := fun q hq r hr =>
    (hd q hq _ (hseg hr)).comp_hasDerivWithinAt r (ray r) hseg
  have hexp : ∀ L : (ι → ℝ) →L[ℝ] ℝ, L (y - x) = ∑ j, (y j - x j) * L (Pi.single j 1) := by
    intro L
    conv_lhs => rw [← Finset.univ_sum_single (y - x), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (Pi.single j ((y - x) j) : ι → ℝ) = (y j - x j) • Pi.single j (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one, Pi.sub_apply]
    rw [h1, map_smul, smul_eq_mul]
  have hpos : ∀ r ∈ interior (Set.Icc (0 : ℝ) 1),
      0 < f' (x + r • (y - x)) t (y - x) - f' (x + r • (y - x)) s (y - x) := by
    intro r hr
    have hz := hseg (interior_subset hr)
    rw [hexp, hexp, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have h1 := hmono j _ hz hs ht hst
      have h2 := hle j
      dsimp only at h1
      nlinarith
    · have h1 := hmono i _ hz hs ht hst
      dsimp only at h1
      nlinarith
  have hmain := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1)
    (f := fun r => f (x + r • (y - x)) t - f (x + r • (y - x)) s)
    (fun r hr => ((hder t ht r hr).sub (hder s hs r hr)).continuousWithinAt)
    (fun r hr => ((hder t ht r (interior_subset hr)).sub
      (hder s hs r (interior_subset hr))).mono interior_subset) hpos
  have h1 := hmain (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa using h1

/-- **Theorem 2.8.5** with derivatives within `X` (Topkis, p. 79). Let `X ⊆ ℝⁿ` be convex, let
`S t ⊆ X` be increasing in `t`, let `f x t` be differentiable and supermodular in `x` on `X`, and
let each partial derivative in `x` be strictly increasing in `t`. If `s < t`, `x` and `y` are
maximizers for `s` and `t`, and `x + ε uⁱ ∈ S s` for all small `|ε|` (or `y + ε uⁱ ∈ S t` for all
small `|ε|`), then `x < y` and `x i < y i`. -/
theorem theorem_2_8_5_within {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {f' : (ι → ℝ) → τ → ((ι → ℝ) →L[ℝ] ℝ)} {S : τ → Set (ι → ℝ)}
    {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X) (hS : IncreasingCorrOn S D)
    (hSX : ∀ t ∈ D, S t ⊆ X) (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, HasFDerivWithinAt (fun x => f x t) (f' x t) X x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => f' x t (Pi.single i 1)) D)
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : ι → ℝ}
    (hx : x ∈ optimalSolutions f S s) (hy : y ∈ optimalSolutions f S t) {i : ι}
    (hi : (∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x + ε • Pi.single i 1 ∈ S s) ∨
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → y + ε • Pi.single i 1 ∈ S t) :
    x < y ∧ x i < y i := by
  have := Fintype.ofFinite ι
  have hxy : x ≤ y := theorem_2_8_4 hS hSX hf
    (claim_2_8_strictIncreasingDiff_of_derivative hX hd hmono) hs ht hst hx hy
  suffices h : x i < y i from ⟨Pi.lt_def.2 ⟨hxy, i, h⟩, h⟩
  by_contra hcon
  have heq : x i = y i := le_antisymm (hxy i) (not_lt.1 hcon)
  have hxX := hSX s hs hx.1
  have hyX := hSX t ht hy.1
  have hst' := hmono i y hyX hs ht hst
  have hst'' := hmono i x hxX hs ht hst
  dsimp only at hst' hst''
  rcases hi with ⟨ε', hε, h⟩ | ⟨ε', hε, h⟩
  · -- moving `x` up in coordinate `i` moves `y` up by the same amount
    have hup : ∀ ε ∈ Set.Icc 0 ε', x + ε • Pi.single i 1 ∈ S s := fun ε h1 =>
      h ε (by rw [abs_of_nonneg h1.1]; exact h1.2)
    have hdown : ∀ ε ∈ Set.Icc 0 ε', x + ε • -Pi.single i 1 ∈ S s := fun ε h1 => by
      have h2 := h (-ε) (by rw [abs_neg, abs_of_nonneg h1.1]; exact h1.2)
      rwa [neg_smul, ← smul_neg] at h2
    have hsup : ∀ ε ∈ Set.Icc 0 ε', (x + ε • Pi.single i 1) ⊔ y = y + ε • Pi.single i 1 := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hinf : ∀ ε ∈ Set.Icc 0 ε', (x + ε • Pi.single i 1) ⊓ y = x := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hyup : ∀ ε ∈ Set.Icc 0 ε', y + ε • Pi.single i 1 ∈ S t := fun ε h1 =>
      hsup ε h1 ▸ (hS hs ht hst.le (hup ε h1) hy.1).2
    have h1 : f' x s (-Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd s hs x hxX)
      (fun ε h1 => hSX s hs (hdown ε h1)) fun ε h1 => hx.2 _ (hdown ε h1)
    have h2 : f' x s (Pi.single i 1) ≤ f' y s (Pi.single i 1) :=
      strict_derivative_le hε (hd s hs x hxX) (hd s hs y hyX)
        (fun ε h1 => hSX s hs (hup ε h1)) (fun ε h1 => hSX t ht (hyup ε h1)) fun ε h1 => by
          have h3 := hf s hs (hSX s hs (hup ε h1)) hyX
          rw [hsup ε h1, hinf ε h1] at h3
          linarith
    have h3 : f' y t (Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd t ht y hyX)
      (fun ε h1 => hSX t ht (hyup ε h1)) fun ε h1 => hy.2 _ (hyup ε h1)
    rw [map_neg] at h1
    linarith
  · -- moving `y` down in coordinate `i` moves `x` down by the same amount
    have hup : ∀ ε ∈ Set.Icc 0 ε', y + ε • Pi.single i 1 ∈ S t := fun ε h1 =>
      h ε (by rw [abs_of_nonneg h1.1]; exact h1.2)
    have hdown : ∀ ε ∈ Set.Icc 0 ε', y + ε • -Pi.single i 1 ∈ S t := fun ε h1 => by
      have h2 := h (-ε) (by rw [abs_neg, abs_of_nonneg h1.1]; exact h1.2)
      rwa [neg_smul, ← smul_neg] at h2
    have hinf : ∀ ε ∈ Set.Icc 0 ε', x ⊓ (y + ε • -Pi.single i 1) = x + ε • -Pi.single i 1 := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hsup : ∀ ε ∈ Set.Icc 0 ε', x ⊔ (y + ε • -Pi.single i 1) = y := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hxdown : ∀ ε ∈ Set.Icc 0 ε', x + ε • -Pi.single i 1 ∈ S s := fun ε h1 =>
      hinf ε h1 ▸ (hS hs ht hst.le hx.1 (hdown ε h1)).1
    have h1 : f' y t (Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd t ht y hyX)
      (fun ε h1 => hSX t ht (hup ε h1)) fun ε h1 => hy.2 _ (hup ε h1)
    have h2 : f' y s (-Pi.single i 1) ≤ f' x s (-Pi.single i 1) :=
      strict_derivative_le hε (hd s hs y hyX) (hd s hs x hxX)
        (fun ε h1 => hSX t ht (hdown ε h1)) (fun ε h1 => hSX s hs (hxdown ε h1)) fun ε h1 => by
          have h3 := hf s hs hxX (hSX t ht (hdown ε h1))
          rw [hsup ε h1, hinf ε h1] at h3
          linarith
    have h3 : f' x s (-Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd s hs x hxX)
      (fun ε h1 => hSX s hs (hxdown ε h1)) fun ε h1 => hx.2 _ (hxdown ε h1)
    rw [map_neg, map_neg] at h2
    rw [map_neg] at h3
    linarith

/-- **Theorem 2.8.5** (Topkis, p. 79; Amir). Let `X ⊆ ℝⁿ` be convex, let `S t ⊆ X` be increasing in
`t`, let `f x t` be differentiable and supermodular in `x` on `X`, and let `∂f(x, t)/∂xᵢ` be
strictly increasing in `t` for each `i` and `x ∈ X`. If `s < t`, `x` and `y` are maximizers for `s`
and `t`, and `x + ε uⁱ ∈ S s` for all small `|ε|` (or `y + ε uⁱ ∈ S t` for all small `|ε|`), then
`x < y` and `x i < y i`. -/
theorem theorem_2_8_5 {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {S : τ → Set (ι → ℝ)} {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hS : IncreasingCorrOn S D) (hSX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, DifferentiableAt ℝ (fun x => f x t) x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => partialDeriv (fun x => f x t) i x) D)
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : ι → ℝ}
    (hx : x ∈ optimalSolutions f S s) (hy : y ∈ optimalSolutions f S t) {i : ι}
    (hi : (∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x + ε • Pi.single i 1 ∈ S s) ∨
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → y + ε • Pi.single i 1 ∈ S t) :
    x < y ∧ x i < y i := by
  refine theorem_2_8_5_within (f' := fun x t => fderiv ℝ (fun x => f x t) x) hX hS hSX hf
    (fun t ht x hx => (hd t ht x hx).hasFDerivAt.hasFDerivWithinAt) (fun i x hx => ?_) hs ht hst
    hx hy hi
  intro s hs t ht hst
  have h1 := hmono i x hx hs ht hst
  simp only [partialDeriv_eq_fderiv (hd s hs x hx), partialDeriv_eq_fderiv (hd t ht x hx)] at h1
  exact h1

/-- Under the hypotheses of Theorem 2.8.5, a selection of maximizers that can be moved a little in
both directions of the `i`-th coordinate within the feasible set has a strictly increasing `i`-th
coordinate, on the parameters for which there is a maximizer (Topkis, p. 79). -/
theorem theorem_2_8_5_selection {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {S : τ → Set (ι → ℝ)} {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hS : IncreasingCorrOn S D) (hSX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, DifferentiableAt ℝ (fun x => f x t) x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => partialDeriv (fun x => f x t) i x) D)
    {x : τ → ι → ℝ}
    (hx : ∀ t ∈ D, (optimalSolutions f S t).Nonempty → x t ∈ optimalSolutions f S t) {i : ι}
    (hi : ∀ t ∈ solvableSet f S D,
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x t + ε • Pi.single i 1 ∈ S t) :
    StrictMonoOn x (solvableSet f S D) ∧ StrictMonoOn (fun t => x t i) (solvableSet f S D) := by
  have h : ∀ s ∈ solvableSet f S D, ∀ t ∈ solvableSet f S D, s < t → x s < x t ∧ x s i < x t i :=
    fun s hs t ht hst => theorem_2_8_5 hX hS hSX hf hd hmono hs.1 ht.1 hst (hx s hs.1 hs.2)
      (hx t ht.1 ht.2) (Or.inl (hi s hs))
  exact ⟨fun s hs t ht hst => (h s hs t ht hst).1, fun s hs t ht hst => (h s hs t ht hst).2⟩

end Topkis.ComparativeStatics
