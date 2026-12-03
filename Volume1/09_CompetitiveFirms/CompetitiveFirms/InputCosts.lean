/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.Cost
import CompetitiveFirms.ProductionProperties

/-!
# Input requirement sets and cost minimization

Kreps, Section 9.9, pp. 223–227. All fixed-output results below apply to an arbitrary
nonempty input requirement set in the nonnegative orthant, including nonconvex sets.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {n : ℕ}

/-- The nonnegative-input constraint used throughout Section 9.9. -/
def NonnegativeInputs (V : Set (Fin n → ℝ)) : Prop := V ⊆ {x | 0 ≤ x}

/-- Proposition 9.24a: feasible nonnegative inputs have nonnegative minimum cost. -/
theorem proposition_9_24_a {V : Set (Fin n → ℝ)} (hV : NonnegativeInputs V)
    (hne : V.Nonempty) {r : Fin n → ℝ} (hr : 0 ≤ r) : 0 ≤ supportFn V r := by
  apply le_csInf (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact dot_nonneg_of_nonneg hr (hV hx)

/-- At positive input prices, a bounded cost sublevel is compact for a closed input set. -/
theorem compact_cost_sublevel {V : Set (Fin n → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) {r : Fin n → ℝ} (hr : StrictlyPositive r) (M : ℝ) :
    IsCompact (V ∩ {x | r ⬝ᵥ x ≤ M}) := by
  let R : Fin n → ℝ := fun i => max 0 M / r i
  apply isCompact_Icc.of_isClosed_subset
    (s := Set.Icc (0 : Fin n → ℝ) R)
  · exact hcl.inter (isClosed_le (by fun_prop) continuous_const)
  · intro x hx
    refine ⟨hV hx.1, fun i => ?_⟩
    have hb : r i * x i ≤ r ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => r j * x j)
        (fun j _ => mul_nonneg (hr j).le (hV hx.1 j)) (Finset.mem_univ i)
    apply (le_div_iff₀ (hr i)).mpr
    have hcost : r ⬝ᵥ x ≤ M := hx.2
    calc x i * r i = r i * x i := mul_comm _ _
      _ ≤ r ⬝ᵥ x := hb
      _ ≤ M := hcost
      _ ≤ max 0 M := le_max_right _ _

/-- Proposition 9.24b: cost minimizers exist without compactness of the input set. -/
theorem proposition_9_24_b {V : Set (Fin n → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {r : Fin n → ℝ}
    (hr : StrictlyPositive r) : (supportArgmin V r).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hK := compact_cost_sublevel hcl hV hr (r ⬝ᵥ x₀)
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀, by change r ⬝ᵥ x₀ ≤ r ⬝ᵥ x₀; exact le_rfl⟩
    (by fun_prop : Continuous fun x => r ⬝ᵥ x).continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases h : r ⬝ᵥ y ≤ r ⬝ᵥ x₀
  · exact hmin ⟨hy, h⟩
  · exact hx.2.trans (not_le.mp h).le

/-- Proposition 9.24c: convex input requirements yield convex conditional factor demand. -/
theorem proposition_9_24_c {V : Set (Fin n → ℝ)} (hV : Convex ℝ V)
    (r : Fin n → ℝ) : Convex ℝ (supportArgmin V r) := vdemand_convex hV r

/-- Proposition 9.24d: cost is concave in nonnegative input prices. -/
theorem proposition_9_24_d {V : Set (Fin n → ℝ)} (hV : NonnegativeInputs V)
    (hne : V.Nonempty) : ConcaveOn ℝ {r : Fin n → ℝ | 0 ≤ r} (supportFn V) :=
  vcost_concaveOn hV hne

/-- Proposition 9.24e: cost is homogeneous of degree one in input prices. -/
theorem proposition_9_24_e (V : Set (Fin n → ℝ)) (r : Fin n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) : supportFn V (a • r) = a * supportFn V r :=
  vcost_smul V r ha

/-- The linear supporting-functional formulation of a cost supergradient. -/
def CostSupergradient (V : Set (Fin n → ℝ)) (r x : Fin n → ℝ) : Prop :=
  r ⬝ᵥ x = supportFn V r ∧
    ∀ q : Fin n → ℝ, StrictlyPositive q → supportFn V q ≤ q ⬝ᵥ x

/-- Proposition 9.24f: the feasible cost supergradients are exactly the minimizing inputs. -/
theorem proposition_9_24_f {V : Set (Fin n → ℝ)} (hV : NonnegativeInputs V)
    {r x : Fin n → ℝ} (hr : StrictlyPositive r) (hx : x ∈ V) :
    x ∈ supportArgmin V r ↔ CostSupergradient V r x := by
  constructor
  · intro h
    exact ⟨(supportFn_eq_of_mem_argmin h).symm,
      fun q hq => supportFn_le (bddBelow_of_subset_nonneg hV (fun i => (hq i).le)) hx⟩
  · rintro ⟨heq, _⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [heq]
    exact supportFn_le (bddBelow_of_subset_nonneg hV (fun i => (hr i).le)) hy

/-- Proposition 9.24j, singleton-to-derivative direction, with no convexity requirement. -/
theorem proposition_9_24_j {V : Set (Fin n → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) {r x : Fin n → ℝ} (hr : StrictlyPositive r)
    (hunique : supportArgmin V r = {x}) :
    HasFDerivAt (supportFn V) (dualityDotCLM x) r :=
  vcost_shephard hcl hV hr hunique

/-- Weak nesting of input requirement sets. -/
def WeakNesting {m : ℕ} (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ y y', y' ≤ y → V y ⊆ V y'

/-- Strong nesting includes a strictly smaller feasible input vector at lower output. -/
def StrongNesting {m : ℕ} (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  WeakNesting V ∧ ∀ y y', y' ≤ y → y' ≠ y → ∀ x ∈ V y,
    ∃ x' ∈ V y', x' ≤ x ∧ x' ≠ x

/-- Proposition 9.25, weak nesting: higher output costs weakly more. -/
theorem proposition_9_25_weak {m : ℕ} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hn : WeakNesting V)
    {y y' : Fin m → ℝ} (hy : y' ≤ y) (hne : (V y).Nonempty)
    {r : Fin n → ℝ} (hr : 0 ≤ r) : supportFn (V y') r ≤ supportFn (V y) r :=
  vcost_mono (hV y') (hn y y' hy) hne hr

/-- Proposition 9.25, strong nesting: strictly lower output strictly reduces cost. -/
theorem proposition_9_25_strong {m : ℕ} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hn : StrongNesting V)
    {y y' : Fin m → ℝ} (hy : y' ≤ y) (hyne : y' ≠ y)
    (hcl : IsClosed (V y)) (hne : (V y).Nonempty)
    {r : Fin n → ℝ} (hr : StrictlyPositive r) : supportFn (V y') r < supportFn (V y) r := by
  obtain ⟨x, hx⟩ := proposition_9_24_b hcl (hV y) hne hr
  obtain ⟨x', hx', hxx, hne'⟩ := hn.2 y y' hy hyne x hx.1
  have hpos := dot_pos_of_nonneg_ne_zero hr (sub_nonneg.mpr hxx)
    (sub_ne_zero.mpr (Ne.symm hne'))
  have hbound := supportFn_le (bddBelow_of_subset_nonneg (hV y') (fun i => (hr i).le)) hx'
  rw [supportFn_eq_of_mem_argmin hx]
  rw [dotProduct_sub] at hpos
  linarith

end Kreps.CompetitiveFirms
