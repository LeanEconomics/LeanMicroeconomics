/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Function

/-!
# A revealed preference test for the Cournot model

Chambers and Echenique, *Revealed Preference Theory*, Section 12.1.1 (pp. 177-178). Quantities
`qᵢᵏ` and prices `pᵏ` are observed. The book claims that the data are Cournot rationalizable iff
there are numbers `δᵢᵏ` with `(δⱼᵏ - pᵏ) / qⱼᵏ = (δᵢᵏ - pᵏ) / qᵢᵏ < 0` (display (12.3)) and a
monotonicity condition in the quantities.

* The book defines rationalizability with one inverse demand function for all observations. Then
  the test is necessary (`claim_12_1_cournot_necessary`) but not sufficient
  (`claim_12_1_cournot_printed_false`). Demand must be allowed to vary with the observation.
* The printed monotonicity condition "`qᵢᵏ < qᵢˡ` implies `δᵢᵏ < δⱼᵏ`" has a wrong index and is
  not necessary (`claim_12_1_cournot_index_printed_false`); it must compare `δᵢᵏ` with `δᵢˡ`. For
  the existence of the numbers it does not matter whether that comparison is weak or strict
  (`claim_12_1_cournot_strict_iff_weak`).
* With demand varying, prices that are nonnegative functions of output, and nondecreasing costs,
  the test with `δᵢᵏ ≥ 0` is exact (`claim_12_1_cournot`). If the inverse demand functions may
  take negative values, the test without a sign condition is exact for convex costs
  (`claim_12_1_cournot_real_prices`). For nonnegative prices and convex costs that may decrease,
  the test without a sign condition is not sufficient (`claim_12_1_cournot_sign_needed`).

Observed quantities are assumed to be positive, as (12.3) divides by them, and inverse demand has
a negative derivative, as the book uses in (12.3).
-/

namespace CE.EmpiricalContent

open CE.Foundations

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- An inverse demand function on `ℝ₊` (p. 177): smooth and decreasing, with a negative
derivative. -/
structure IsInverseDemand (P : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ici 0)
  anti : StrictAntiOn P (Set.Ici 0)
  deriv_neg : ∀ Q, 0 < Q → deriv P Q < 0

/-- A cost function on `ℝ₊` (p. 177): convex, with `c(0) = 0`. -/
structure IsConvexCost (c : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Ici 0) c
  zero : c 0 = 0

/-- `q i` maximizes the profit of firm `i` over all quantities `y ≥ 0`, given the quantities of
the other firms (p. 177). -/
def MaximizesProfit (c : ℝ → ℝ) (P : ℝ → ℝ) (q : ι → ℝ) (i : ι) : Prop :=
  ∀ y, 0 ≤ y → y * P (∑ j, Function.update q i y j) - c y ≤ q i * P (∑ j, q j) - c (q i)

/-- The data are **Cournot rationalizable** as defined on p. 177: convex cost functions and one
inverse demand function with nonnegative prices. -/
def CournotRationalizable (q : K → ι → ℝ) (p : K → ℝ) : Prop :=
  ∃ (c : ι → ℝ → ℝ) (P : ℝ → ℝ), (∀ i, IsConvexCost (c i)) ∧ IsInverseDemand P ∧
    (∀ Q, 0 ≤ Q → 0 ≤ P Q) ∧ ∀ k, P (∑ j, q k j) = p k ∧ ∀ i, MaximizesProfit (c i) P (q k) i

/-- The same with an inverse demand function for every observation. The conditions `CostOK` on
costs and `PriceOK` on inverse demand functions are added to those of p. 177. -/
def CournotVarying (CostOK PriceOK : (ℝ → ℝ) → Prop) (q : K → ι → ℝ) (p : K → ℝ) : Prop :=
  ∃ (c : ι → ℝ → ℝ) (P : K → ℝ → ℝ), (∀ i, IsConvexCost (c i) ∧ CostOK (c i)) ∧
    (∀ k, IsInverseDemand (P k) ∧ PriceOK (P k)) ∧
      ∀ k, P k (∑ j, q k j) = p k ∧ ∀ i, MaximizesProfit (c i) (P k) (q k) i

/-- Prices are nonnegative. -/
def NonnegPrice (P : ℝ → ℝ) : Prop := ∀ Q, 0 ≤ Q → 0 ≤ P Q

/-- Costs do not decrease with output. -/
def MonotoneCost (c : ℝ → ℝ) : Prop := MonotoneOn c (Set.Ici 0)

/-- Display (12.3), p. 178. -/
def MarginalCostEquations (q : K → ι → ℝ) (p : K → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ k i j, (δ k j - p k) / q k j = (δ k i - p k) / q k i ∧ (δ k i - p k) / q k i < 0

/-- Marginal costs are weakly increasing in the quantities of the firm. -/
def MarginalCostMonotone (q : K → ι → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ i k l, q k i < q l i → δ k i ≤ δ l i

/-- Marginal costs are strictly increasing in the quantities of the firm. -/
def MarginalCostStrict (q : K → ι → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ i k l, q k i < q l i → δ k i < δ l i

omit [Fintype ι] [DecidableEq ι] in
/-- The solutions of (12.3) are `δᵢᵏ = pᵏ - sᵏ qᵢᵏ` with `sᵏ > 0`, the slopes of demand. -/
theorem marginalCost_slopes {q : K → ι → ℝ} {p : K → ℝ} {δ : K → ι → ℝ}
    (hq : ∀ k i, 0 < q k i) (h : MarginalCostEquations q p δ) :
    ∃ s : K → ℝ, (∀ k, 0 < s k) ∧ ∀ k i, δ k i = p k - s k * q k i := by
  have : ∀ k, ∃ s : ℝ, 0 < s ∧ ∀ i, δ k i = p k - s * q k i := by
    intro k
    rcases isEmpty_or_nonempty ι with he | ⟨⟨i₀⟩⟩
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · refine ⟨-((δ k i₀ - p k) / q k i₀), neg_pos.2 (h k i₀ i₀).2, fun i => ?_⟩
      have h1 := (h k i₀ i).1
      rw [← h1]
      have := (hq k i).ne'
      field_simp
      ring
  choose s h1 h2 using this
  exact ⟨s, h1, h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem marginalCost_of_slopes {q : K → ι → ℝ} {p : K → ℝ} (hq : ∀ k i, 0 < q k i) {s : K → ℝ}
    (hs : ∀ k, 0 < s k) : MarginalCostEquations q p fun k i => p k - s k * q k i := by
  have : ∀ k i, (p k - s k * q k i - p k) / q k i = -s k := by
    intro k i
    have := (hq k i).ne'
    field_simp
    ring
  exact fun k i j => ⟨by rw [this, this], by rw [this]; exact neg_neg_of_pos (hs k)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- For the existence of the numbers `δᵢᵏ` it does not matter whether marginal costs are required
to be weakly or strictly increasing: all slopes of demand can be lowered a little. -/
theorem claim_12_1_cournot_strict_iff_weak [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) :
    (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ) ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostStrict q δ := by
  constructor
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ k, ε < s k := by
      rcases isEmpty_or_nonempty K with he | hne
      · exact ⟨1, one_pos, fun k => he.elim k⟩
      · obtain ⟨k₀, hk₀⟩ := Finite.exists_min s
        exact ⟨s k₀ / 2, half_pos (hs k₀), fun k => (half_lt_self (hs k₀)).trans_le (hk₀ k)⟩
    refine ⟨_, marginalCost_of_slopes hq (s := fun k => s k - ε) fun k => sub_pos.2 (hεs k),
      fun i k l hkl => ?_⟩
    have h3 := h2 i k l hkl
    rw [hδ, hδ] at h3
    nlinarith
  · rintro ⟨δ, h1, h2⟩
    exact ⟨δ, h1, fun i k l h => (h2 i k l h).le⟩

omit [DecidableEq ι] in
theorem update_total [DecidableEq ι] (q : ι → ℝ) (i : ι) (y : ℝ) :
    ∑ j, Function.update q i y j = ∑ j, q j + (y - q i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ q (Finset.mem_univ i)]
  ring

/-! ### Necessity -/

/-- The first-order condition (p. 178): at a profit-maximizing quantity `q i > 0`, the number
`δ = qᵢ P'(Q) + P(Q)` is a subgradient of the convex cost function at `q i`. -/
theorem cournot_subgradient {c P : ℝ → ℝ} {q : ι → ℝ} {i : ι} (hc : IsConvexCost c)
    (hq : ∀ j, 0 < q j) (hP : IsInverseDemand P) (h : MaximizesProfit c P q i) {y : ℝ}
    (hy : 0 ≤ y) :
    c (q i) + (q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i) ≤ c y := by
  have hQ : 0 < ∑ j, q j := Finset.sum_pos (fun j _ => hq j) ⟨i, Finset.mem_univ i⟩
  have hdP : HasDerivAt P (deriv P (∑ j, q j)) (∑ j, q j) :=
    ((hP.smooth.contDiffAt (Ici_mem_nhds hQ)).differentiableAt (by simp)).hasDerivAt
  -- revenue along the segment from `q i` to `y`
  let R : ℝ → ℝ := fun θ => (q i + θ * (y - q i)) * P (∑ j, q j + θ * (y - q i))
  have hR : HasDerivAt R ((q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => q i + θ * (y - q i)) (y - q i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - q i)).const_add (q i)
    have h2 : HasDerivAt (fun θ : ℝ => ∑ j, q j + θ * (y - q i)) (y - q i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - q i)).const_add (∑ j, q j)
    have h3 : HasDerivAt (fun θ : ℝ => P (∑ j, q j + θ * (y - q i)))
        (deriv P (∑ j, q j) * (y - q i)) 0 := by
      have hdP' : HasDerivAt P (deriv P (∑ j, q j)) (∑ j, q j + 0 * (y - q i)) := by
        simpa using hdP
      exact hdP'.comp (0 : ℝ) h2
    have h4 := h1.mul h3
    convert h4 using 1
    simp only [zero_mul, add_zero]
    ring
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hR).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun θ (hθ : θ ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hθ : θ ≠ 0)))
  have hle : (q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i) ≤ c y - c (q i) := by
    refine le_of_tendsto hslope ?_
    have hev : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT one_pos
    refine Filter.mem_of_superset hev fun θ hθ => ?_
    have hθ0 : 0 < θ := hθ.1
    have hpt : 0 ≤ q i + θ * (y - q i) := by
      have : q i + θ * (y - q i) = (1 - θ) * q i + θ * y := by ring
      rw [this]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) (hq i).le) (mul_nonneg hθ0.le hy)
    have h1 := h _ hpt
    rw [update_total] at h1
    have h2 : c (q i + θ * (y - q i)) ≤ (1 - θ) * c (q i) + θ * c y := by
      have := hc.convex.2 (Set.mem_Ici.2 (hq i).le) (Set.mem_Ici.2 hy) (sub_nonneg.2 hθ.2)
        hθ0.le (by ring)
      simp only [smul_eq_mul] at this
      have h5 : (1 - θ) * q i + θ * y = q i + θ * (y - q i) := by ring
      rwa [h5] at this
    change slope R 0 θ ≤ _
    rw [slope_def_field, sub_zero, div_le_iff₀ hθ0]
    have e1 : R 0 = q i * P (∑ j, q j) := by simp [R]
    have e2 : R θ = (q i + θ * (y - q i)) * P (∑ j, q j + θ * (y - q i)) := rfl
    rw [e1, e2]
    have e3 : ∑ j, q j + (q i + θ * (y - q i) - q i) = ∑ j, q j + θ * (y - q i) := by ring
    rw [e3] at h1
    linarith
  linarith

/-- The necessity of the test with weakly increasing marginal costs (p. 178), for demand that may
vary with the observation. If costs do not decrease the numbers are nonnegative. -/
theorem cournot_necessity {CostOK PriceOK : (ℝ → ℝ) → Prop} {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) (h : CournotVarying CostOK PriceOK q p) :
    ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ ∧
      ((∀ c, CostOK c → MonotoneCost c) → ∀ k i, 0 ≤ δ k i) := by
  obtain ⟨c, P, hc, hP, h⟩ := h
  let s : K → ℝ := fun k => -deriv (P k) (∑ j, q k j)
  have hδ : ∀ k i y, 0 ≤ y → c i (q k i) + (p k - s k * q k i) * (y - q k i) ≤ c i y := by
    intro k i y hy
    have := cournot_subgradient (hc i).1 (hq k) (hP k).1 ((h k).2 i) hy
    rw [(h k).1] at this
    calc _ = c i (q k i) + (q k i * deriv (P k) (∑ j, q k j) + p k) * (y - q k i) := by
          simp only [s]
          ring
      _ ≤ _ := this
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨fun _ _ => 0, fun _ i => he.elim i, fun i => he.elim i, fun _ _ i => he.elim i⟩
  have hs : ∀ k, 0 < s k := fun k =>
    neg_pos.2 ((hP k).1.deriv_neg _ (Finset.sum_pos (fun j _ => hq k j) Finset.univ_nonempty))
  refine ⟨_, marginalCost_of_slopes hq hs, fun i k l hkl => ?_, fun hm k i => ?_⟩
  · have h1 := hδ k i (q l i) (hq l i).le
    have h2 := hδ l i (q k i) (hq k i).le
    nlinarith
  · have h1 := hδ k i 0 le_rfl
    have h2 := hm _ (hc i).2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hq k i).le) (hq k i).le
    by_contra hn
    nlinarith [hq k i, not_le.1 hn]

/-- With one inverse demand function, as in the definition on p. 177, the test is necessary. -/
theorem claim_12_1_cournot_necessary {q : K → ι → ℝ} {p : K → ℝ} (hq : ∀ k i, 0 < q k i)
    (h : CournotRationalizable q p) :
    ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ := by
  obtain ⟨c, P, hc, hP, h0, h⟩ := h
  obtain ⟨δ, h1, h2, -⟩ := cournot_necessity (CostOK := fun _ => True) (PriceOK := NonnegPrice) hq
    ⟨c, fun _ => P, fun i => ⟨hc i, trivial⟩, fun _ => ⟨hP, h0⟩, h⟩
  exact ⟨δ, h1, h2⟩

/-! ### Cost functions from marginal costs -/

/-- Finitely many weakly increasing marginal costs are subgradients of a convex function. -/
theorem exists_cost_values [Finite K] (q δ : K → ℝ) (h : ∀ k l, q k < q l → δ k ≤ δ l) :
    ∃ U : K → ℝ, ∀ k l, U k + δ k * (q l - q k) ≤ U l := by
  rcases isEmpty_or_nonempty K with he | hne
  · exact ⟨fun _ => 0, fun k => he.elim k⟩
  let ρ : (Unit → ℝ) → Set (Unit → ℝ) := fun x => {z | ∃ k, x = (fun _ => q k) ∧ z = fun _ => -δ k}
  have hcm : CyclicallyMonotone Set.univ ρ := by
    rw [claim_1_4_one_dimension]
    rintro _ - _ - _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
    simp only [dotProduct, Finset.univ_unique, Pi.sub_apply, Finset.sum_singleton]
    rcases lt_trichotomy (q k) (q l) with h1 | h1 | h1
    · nlinarith [h k l h1]
    · rw [h1]
      simp
    · nlinarith [h l k h1]
  have hfin : {x ∈ (Set.univ : Set (Unit → ℝ)) | (ρ x).Nonempty}.Finite := by
    refine (Set.finite_range fun k => (fun _ => q k : Unit → ℝ)).subset ?_
    rintro x ⟨-, z, k, rfl, -⟩
    exact ⟨k, rfl⟩
  have hfin2 : (⋃ x ∈ (Set.univ : Set (Unit → ℝ)), ρ x).Finite := by
    refine (Set.finite_range fun k => (fun _ => -δ k : Unit → ℝ)).subset ?_
    intro z hz
    simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hz
    obtain ⟨x, k, -, rfl⟩ := hz
    exact ⟨k, rfl⟩
  have hne2 : (⋃ x ∈ (Set.univ : Set (Unit → ℝ)), ρ x).Nonempty := by
    obtain ⟨k⟩ := hne
    refine ⟨fun _ => -δ k, ?_⟩
    simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun _ => q k, k, rfl, rfl⟩
  obtain ⟨u, hu⟩ := ((theorem_1_9 Set.univ_nonempty (Or.inr ⟨hfin, hne2, hfin2⟩)).out 1 2).1 hcm
  refine ⟨fun k => -u fun _ => q k, fun k l => ?_⟩
  have := hu (fun _ => q k) trivial (fun _ => q l) trivial (fun _ => -δ k) ⟨k, rfl, rfl⟩
  simp only [dotProduct, Finset.univ_unique, Pi.sub_apply, Finset.sum_singleton] at this
  linarith

/-- A convex cost function with prescribed subgradients at the observed quantities. It is
nondecreasing if they are nonnegative. -/
theorem exists_cost_function [Finite K] (q δ : K → ℝ) (h : ∀ k l, q k < q l → δ k ≤ δ l) :
    ∃ c : ℝ → ℝ, IsConvexCost c ∧ (∀ k y, c (q k) + δ k * (y - q k) ≤ c y) ∧
      ((∀ k, 0 ≤ δ k) → MonotoneCost c) := by
  rcases isEmpty_or_nonempty K with he | hne
  · exact ⟨fun _ => 0, ⟨convexOn_const 0 (convex_Ici 0), rfl⟩, fun k => he.elim k,
      fun _ => monotoneOn_const⟩
  have := Fintype.ofFinite K
  obtain ⟨U, hU⟩ := exists_cost_values q δ h
  have hK : (Finset.univ : Finset K).Nonempty := Finset.univ_nonempty
  let g : ℝ → ℝ := fun y => Finset.univ.sup' hK fun k => U k + δ k * (y - q k)
  have hle : ∀ k y, U k + δ k * (y - q k) ≤ g y := fun k y =>
    Finset.le_sup' (fun k => U k + δ k * (y - q k)) (Finset.mem_univ k)
  have hg : ∀ k, g (q k) = U k := fun k => le_antisymm
    (Finset.sup'_le hK _ fun l _ => hU l k) (by simpa using hle k (q k))
  refine ⟨fun y => g y - g 0, ⟨⟨convex_Ici 0, ?_⟩, sub_self _⟩, fun k y => ?_, fun hδ => ?_⟩
  · intro a _ b _ s t hs ht hst
    have : g (s • a + t • b) ≤ s * g a + t * g b := by
      refine Finset.sup'_le hK _ fun k _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hle k a) hs
      have h2 := mul_le_mul_of_nonneg_left (hle k b) ht
      have h3 : U k + δ k * (s • a + t • b - q k) =
          s * (U k + δ k * (a - q k)) + t * (U k + δ k * (b - q k)) := by
        have : t = 1 - s := by linarith
        subst this
        simp only [smul_eq_mul]
        ring
      rw [h3]
      exact add_le_add h1 h2
    simp only [smul_eq_mul] at this ⊢
    have h4 : s * (g a - g 0) + t * (g b - g 0) = s * g a + t * g b - (s + t) * g 0 := by ring
    rw [h4, hst, one_mul]
    linarith
  · have h1 := hle k y
    have h2 := hg k
    change g (q k) - g 0 + δ k * (y - q k) ≤ g y - g 0
    linarith
  · intro a _ b _ hab
    refine sub_le_sub_right (Finset.sup'_le hK _ fun k _ => ?_) _
    refine le_trans ?_ (hle k b)
    have := mul_le_mul_of_nonneg_left hab (hδ k)
    linarith

/-! ### Inverse demand functions -/

/-- Linear inverse demand through an observation makes the observed quantity optimal. -/
theorem linear_demand {p s Q : ℝ} (hs : 0 < s) :
    IsInverseDemand (fun Z => p - s * (Z - Q)) ∧ ∀ y z : ℝ,
      y * (p - s * (y - z)) ≤ z * p + (p - s * z) * (y - z) := by
  refine ⟨⟨by fun_prop, fun a _ b _ hab => ?_, fun Z _ => ?_⟩, fun y z => ?_⟩
  · change p - s * (b - Q) < p - s * (a - Q)
    nlinarith
  · have : HasDerivAt (fun Z => p - s * (Z - Q)) (-s) Z := by
      simpa using (((hasDerivAt_id Z).sub_const Q).const_mul s).const_sub p
    rw [this.deriv]
    linarith
  · nlinarith [mul_nonneg hs.le (sq_nonneg (y - z))]

/-- Exponential inverse demand through an observation is positive everywhere, and makes the
observed quantity `z` optimal if the marginal revenue `p - s z` is nonnegative. -/
theorem exponential_demand {p s Q : ℝ} (hs : 0 < s) (hp : 0 < p) :
    IsInverseDemand (fun Z => p * Real.exp (-(s / p * (Z - Q)))) ∧
      (∀ Z, 0 < p * Real.exp (-(s / p * (Z - Q)))) ∧
        ∀ y z : ℝ, 0 ≤ y → 0 < z → 0 ≤ p - s * z →
          y * (p * Real.exp (-(s / p * (y - z)))) ≤ z * p + (p - s * z) * (y - z) := by
  have hsp : 0 < s / p := div_pos hs hp
  refine ⟨⟨by fun_prop, fun a _ b _ hab => ?_, fun Z _ => ?_⟩, fun Z => by positivity,
    fun y z hy hz hz' => ?_⟩
  · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg ?_)) hp
    exact mul_lt_mul_of_pos_left (by linarith) hsp
  · have h1 : HasDerivAt (fun Z => -(s / p * (Z - Q))) (-(s / p)) Z := by
      have h2 := (((hasDerivAt_id Z).sub_const Q).const_mul (s / p)).neg
      rw [mul_one] at h2
      exact h2
    rw [(h1.exp.const_mul p).deriv]
    have := mul_pos hp (mul_pos (Real.exp_pos (-(s / p * (Z - Q)))) hsp)
    linarith
  · rcases hy.eq_or_lt with rfl | hy
    · rw [zero_mul]
      nlinarith [mul_pos hs (mul_pos hz hz)]
    · -- `1 + t ≤ exp t` for `t = (s / p) (y - z) > -1`
      have hsz : s * z ≤ p := by linarith
      have h1 : 0 < p + s * (y - z) := by nlinarith [mul_pos hs hy]
      have h2 := Real.add_one_le_exp (s / p * (y - z))
      have h3 : p + s * (y - z) ≤ p * Real.exp (s / p * (y - z)) := by
        calc p + s * (y - z) = p * (s / p * (y - z) + 1) := by
              field_simp
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hp.le
      rw [Real.exp_neg, ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _)]
      have h4 : z * p + (p - s * z) * (y - z) = y * p - s * z * (y - z) := by ring
      rw [h4]
      -- it suffices to compare with the lower bound of the exponential
      have h5 : 0 ≤ y * p - s * z * (y - z) := by nlinarith [mul_pos hs (mul_pos hz hz)]
      have h6 : y * p * p ≤ (y * p - s * z * (y - z)) * (p + s * (y - z)) := by
        have : (y * p - s * z * (y - z)) * (p + s * (y - z)) - y * p * p =
            s * (y - z) ^ 2 * (p - s * z) := by ring
        have h7 : 0 ≤ s * (y - z) ^ 2 * (p - s * z) :=
          mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) hz'
        linarith
      have h8 := mul_le_mul_of_nonneg_left h3 h5
      have h9 : y * p * p ≤ (y * p - s * z * (y - z)) * Real.exp (s / p * (y - z)) * p := by
        linarith
      exact le_of_mul_le_mul_right h9 hp

/-! ### The corrected test -/

/-- **The Cournot test** (pp. 177-178), corrected: data with positive quantities are
rationalizable by convex nondecreasing cost functions with `cᵢ(0) = 0` and smooth, decreasing,
nonnegative inverse demand functions that may differ across observations iff there are numbers
`δᵢᵏ ≥ 0` that satisfy (12.3) and `δᵢᵏ ≤ δᵢˡ` whenever `qᵢᵏ < qᵢˡ`. -/
theorem claim_12_1_cournot [Nonempty ι] [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) : CournotVarying MonotoneCost NonnegPrice q p ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ ∧ ∀ k i, 0 ≤ δ k i := by
  constructor
  · intro h
    obtain ⟨δ, h1, h2, h3⟩ := cournot_necessity hq h
    exact ⟨δ, h1, h2, h3 fun _ h => h⟩
  · rintro ⟨δ, h1, h2, h3⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    choose c hc hsub hmono using fun i => exists_cost_function (fun k => q k i) (fun k => δ k i)
      fun k l => h2 i k l
    have hp : ∀ k, 0 < p k := by
      intro k
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := h3 k i
      rw [hδ] at this
      nlinarith [mul_pos (hs k) (hq k i)]
    refine ⟨c, fun k Z => p k * Real.exp (-(s k / p k * (Z - ∑ j, q k j))),
      fun i => ⟨hc i, hmono i fun k => h3 k i⟩, fun k => ⟨(exponential_demand (hs k) (hp k)).1,
        fun Z _ => ((exponential_demand (hs k) (hp k)).2.1 Z).le⟩, fun k => ⟨by simp, ?_⟩⟩
    intro i y hy
    rw [update_total]
    have e : ∑ j, q k j + (y - q k i) - ∑ j, q k j = y - q k i := by ring
    have h4 := (exponential_demand (Q := 0) (hs k) (hp k)).2.2 y (q k i) hy (hq k i)
      (by rw [← hδ]; exact h3 k i)
    have h5 := hsub i k y
    rw [hδ] at h5
    simp only [e, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith

/-- The test without a sign condition on the numbers `δᵢᵏ`, as the book states it, is exact for
convex costs when the inverse demand functions, which may differ across observations, may take
negative values. -/
theorem claim_12_1_cournot_real_prices [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) :
    CournotVarying (fun _ => True) (fun _ => True) q p ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ := by
  constructor
  · intro h
    obtain ⟨δ, h1, h2, -⟩ := cournot_necessity hq h
    exact ⟨δ, h1, h2⟩
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    choose c hc hsub _ using fun i => exists_cost_function (fun k => q k i) (fun k => δ k i)
      fun k l => h2 i k l
    refine ⟨c, fun k Z => p k - s k * (Z - ∑ j, q k j), fun i => ⟨hc i, trivial⟩,
      fun k => ⟨(linear_demand (hs k)).1, trivial⟩, fun k => ⟨by simp, ?_⟩⟩
    intro i y hy
    rw [update_total]
    have e : ∑ j, q k j + (y - q k i) - ∑ j, q k j = y - q k i := by ring
    have h4 := (linear_demand (p := p k) (Q := 0) (hs k)).2 y (q k i)
    have h5 := hsub i k y
    rw [hδ] at h5
    simp only [e, sub_self, mul_zero, sub_zero]
    linarith

/-! ### Counterexamples to the printed claim -/

/-- **The Cournot claim is false as printed** (p. 178): one firm that sells one unit at the prices
`1` and `2` satisfies (12.3) and every version of the monotonicity condition, but one inverse
demand function cannot give two prices for the same quantity. -/
theorem claim_12_1_cournot_printed_false :
    ∃ (q : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ), (∀ k i, 0 < q k i) ∧
      (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostStrict q δ ∧ (∀ k i, 0 ≤ δ k i) ∧
        ∀ i j k l, q k i < q l i → δ k i < δ k j) ∧ ¬ CournotRationalizable q p := by
  refine ⟨fun _ _ => 1, ![1, 2], fun _ _ => one_pos, ⟨fun _ _ => 0, ?_, ?_, fun _ _ => le_rfl,
    fun _ _ _ _ h => absurd h (lt_irrefl _)⟩, ?_⟩
  · intro k i j
    fin_cases k <;> norm_num
  · exact fun _ _ _ h => absurd h (lt_irrefl _)
  · rintro ⟨c, P, -, -, -, h⟩
    have h0 := (h 0).1
    have h1 := (h 1).1
    rw [h0] at h1
    norm_num at h1

/-- The printed monotonicity condition (p. 178), "`qᵢᵏ < qᵢˡ` implies `δᵢᵏ < δⱼᵏ`", is not
necessary, even if it is only required for some firm `j`: two equal firms that produce `1` and
later `2` units each at the price `1` are rationalizable, and (12.3) makes `δ₁ᵏ = δ₂ᵏ`. -/
theorem claim_12_1_cournot_index_printed_false :
    ∃ (q : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ), (∀ k i, 0 < q k i) ∧
      CournotVarying MonotoneCost NonnegPrice q p ∧
        ¬ ∃ δ, MarginalCostEquations q p δ ∧
          ∀ i k l, q k i < q l i → ∃ j, δ k i < δ k j := by
  have hq : ∀ k i : Fin 2, 0 < (fun k _ => ![1, 2] k : Fin 2 → Fin 2 → ℝ) k i := by
    intro k i
    fin_cases k <;> norm_num
  refine ⟨fun k _ => ![1, 2] k, fun _ => 1, hq, (claim_12_1_cournot hq).2 ?_, ?_⟩
  · refine ⟨fun _ _ => 1 / 2, fun k i j => ⟨rfl, ?_⟩, fun _ _ _ _ => le_rfl,
      fun _ _ => by norm_num⟩
    fin_cases k <;> norm_num
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨j, hj⟩ := h2 0 0 1 (by norm_num)
    have h3 := (h1 0 0 j).1
    norm_num at h3
    linarith

/-- For nonnegative inverse demand and convex costs that may decrease, the test without the
condition `δᵢᵏ ≥ 0` is not sufficient, even when demand varies: two firms and three observations
with quantities `(1/2, 10)`, `(1, 11)`, `(2, 12)` and prices `1, 3, 1`. -/
theorem claim_12_1_cournot_sign_needed :
    ∃ (q : Fin 3 → Fin 2 → ℝ) (p : Fin 3 → ℝ), (∀ k i, 0 < q k i) ∧
      (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ) ∧
        ¬ CournotVarying (fun _ => True) NonnegPrice q p := by
  let q : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 10], ![1, 11], ![2, 12]]
  let p : Fin 3 → ℝ := ![1, 3, 1]
  have hq : ∀ k i, 0 < q k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num [q]
  refine ⟨q, p, hq, ⟨_, marginalCost_of_slopes hq (s := ![4, 3, 1 / 12]) ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i k l h
    revert h
    fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num [q, p]
  · rintro ⟨c, P, hc, hP, h⟩
    -- marginal revenues are subgradients
    have key : ∀ k i y, 0 ≤ y → c i (q k i) +
        (q k i * deriv (P k) (∑ j, q k j) + p k) * (y - q k i) ≤ c i y := by
      intro k i y hy
      have := cournot_subgradient (hc i).1 (hq k) (hP k).1 ((h k).2 i) hy
      rwa [(h k).1] at this
    have hQ : ∀ k, 0 < ∑ j, q k j := fun k =>
      Finset.sum_pos (fun j _ => hq k j) Finset.univ_nonempty
    have d1 := (hP 2).1.deriv_neg _ (hQ 2)
    have h1 := key 1 0 2 (by norm_num)
    have h2 := key 2 0 1 (by norm_num)
    have h3 := key 1 1 10 (by norm_num)
    have h4 := (h 0).2 1 11 (by norm_num)
    rw [(h 0).1, update_total] at h4
    have h5 := (hP 0).2 (∑ j, q 0 j + (11 - q 0 1)) (by
      have := hQ 0
      norm_num [q] at this ⊢)
    generalize deriv (P 1) (∑ j, q 1 j) = s1 at h1 h3
    generalize deriv (P 2) (∑ j, q 2 j) = s2 at h2 d1
    generalize P 0 (∑ j, q 0 j + (11 - q 0 1)) = r at h4 h5
    norm_num [q, p] at h1 h2 h3 h4
    linarith

end CE.EmpiricalContent
