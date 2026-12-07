import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Order.UpperLower
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/Basic.lean`.

# Production sets (MWG Section 5.B)

MWG, Chapter 5, Section 5.B, pp. 128-135. Production vectors are elements of `ℝ^L`
(`Fin L → ℝ`), with outputs positive and inputs negative; the order on `ℝ^L` is the
coordinatewise one, so `0 ≤ y` is `y ∈ ℝ^L_+`.

* Properties (i)-(xii) of production sets (pp. 130-134): `NoFreeLunch`, `InactionPossible`,
  `FreeDisposal`, `Irreversible`, `NonincreasingReturns`, `NondecreasingReturns`,
  `ConstantReturns`, `Additive`, `IsConvexCone`, with the set forms of (iii) and (v), and the
  relations among them stated in the text.
* **Proposition 5.B.1** (`proposition_5_B_1`) and **Proposition 5.B.2** (`proposition_5_B_2`).
* The transformation function and the marginal rate of transformation (pp. 128-129), the
  single-output production set of a production function (p. 129), the MRTS (p. 130).
* **Example 5.B.1**, **Exercise 5.B.1**, **Exercise 5.B.2**, **Exercise 5.B.3**, and the additive
  but nonconvex technology of Figure 5.B.8.

Departure: "nonincreasing returns imply inaction is possible" (p. 132) needs `Y` nonempty,
property (i) (`inaction_of_nonincreasingReturns`, with the empty set as counterexample).
-/

namespace Kreps.CompetitiveFirms

variable {L : ℕ}

/-- **Property (iii), no free lunch** (MWG, p. 130): `y ∈ Y` and `y ≥ 0` imply `y = 0`. -/
def NoFreeLunch (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, 0 ≤ y → y = 0

/-- **Property (iv), possibility of inaction** (MWG, p. 130): `0 ∈ Y`. -/
def InactionPossible (Y : Set (Fin L → ℝ)) : Prop := (0 : Fin L → ℝ) ∈ Y

/-- **Property (v), free disposal** (MWG, p. 131): `y ∈ Y` and `y' ≤ y` imply `y' ∈ Y`. -/
def FreeDisposal (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ y', y' ≤ y → y' ∈ Y

/-- **Property (vi), irreversibility** (MWG, p. 132): `y ∈ Y` and `y ≠ 0` imply `-y ∉ Y`. -/
def Irreversible (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, y ≠ 0 → -y ∉ Y

/-- **Property (vii), nonincreasing returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y` and
`α ∈ [0, 1]`. -/
def NonincreasingReturns (Y : Set (Fin L → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → α • y ∈ Y

/-- **Property (viii), nondecreasing returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y`
and `α ≥ 1`. -/
def NondecreasingReturns (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ α : ℝ, 1 ≤ α → α • y ∈ Y

/-- **Property (ix), constant returns to scale** (MWG, p. 132): `αy ∈ Y` for `y ∈ Y` and
`α ≥ 0`; `Y` is a cone. -/
def ConstantReturns (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α • y ∈ Y

/-- **Property (x), additivity or free entry** (MWG, p. 133): `Y + Y ⊆ Y`. -/
def Additive (Y : Set (Fin L → ℝ)) : Prop := ∀ y ∈ Y, ∀ y' ∈ Y, y + y' ∈ Y

/-- **Property (xii), convex cone** (MWG, p. 134): `αy + βy' ∈ Y` for `y, y' ∈ Y`,
`α, β ≥ 0`. (Property (xi) is Mathlib's `Convex ℝ Y`.) -/
def IsConvexCone (Y : Set (Fin L → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • y + β • y' ∈ Y

/-- **Property (iii)** (MWG, p. 130), geometric form: no free lunch iff `Y ∩ ℝ^L_+ ⊆ {0}`. -/
theorem noFreeLunch_iff (Y : Set (Fin L → ℝ)) :
    NoFreeLunch Y ↔ Y ∩ {y | 0 ≤ y} ⊆ {0} :=
  ⟨fun h y hy => h y hy.1 hy.2, fun h _ hy h0 => h ⟨hy, h0⟩⟩

open scoped Pointwise in
/-- **Property (v)** (MWG, p. 131), set form: free disposal iff `Y - ℝ^L_+ ⊆ Y`. -/
theorem freeDisposal_iff (Y : Set (Fin L → ℝ)) :
    FreeDisposal Y ↔ Y - {v | 0 ≤ v} ⊆ Y := by
  constructor
  · rintro h _ ⟨y, hy, v, hv, rfl⟩
    exact h y hy _ (sub_le_self y hv)
  · intro h y hy y' hy'
    have : y - (y - y') = y' := sub_sub_cancel y y'
    rw [← this]
    exact h ⟨y, hy, y - y', sub_nonneg.mpr hy', rfl⟩

/-- **Property (vii)** (MWG, p. 132): nonincreasing returns imply that inaction is possible,
for a nonempty `Y` (property (i)). -/
theorem inaction_of_nonincreasingReturns {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty)
    (h : NonincreasingReturns Y) : InactionPossible Y := by
  obtain ⟨y, hy⟩ := hne
  have := h y hy 0 le_rfl zero_le_one
  rwa [zero_smul] at this

/-- The empty production set has nonincreasing returns but not inaction: the remark on p. 132
needs property (i). -/
theorem nonincreasingReturns_empty :
    NonincreasingReturns (∅ : Set (Fin L → ℝ)) ∧ ¬ InactionPossible (∅ : Set (Fin L → ℝ)) :=
  ⟨fun _ hy => absurd hy (Set.notMem_empty _), Set.notMem_empty _⟩

/-- **Property (ix)** (MWG, p. 132): constant returns is the conjunction of (vii) and (viii). -/
theorem constantReturns_iff (Y : Set (Fin L → ℝ)) :
    ConstantReturns Y ↔ NonincreasingReturns Y ∧ NondecreasingReturns Y := by
  constructor
  · intro h
    exact ⟨fun y hy α h0 _ => h y hy α h0, fun y hy α h1 => h y hy α (by linarith)⟩
  · rintro ⟨h1, h2⟩ y hy α h0
    rcases le_total α 1 with hα | hα
    · exact h1 y hy α h0 hα
    · exact h2 y hy α hα

/-- **Property (x)** (MWG, p. 133): additivity implies `ky ∈ Y` for every positive integer `k`. -/
theorem additive_nsmul {Y : Set (Fin L → ℝ)} (h : Additive Y) {y : Fin L → ℝ} (hy : y ∈ Y) :
    ∀ k : ℕ, 0 < k → (k : ℝ) • y ∈ Y := by
  intro k hk
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simpa using hy
    · have := h _ (ih h0) y hy
      rwa [Nat.cast_succ, add_smul, one_smul]

/-- **Property (xi)** (MWG, p. 134): if `0 ∈ Y`, convexity implies nonincreasing returns. -/
theorem nonincreasingReturns_of_convex {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y)
    (h0 : InactionPossible Y) : NonincreasingReturns Y := by
  intro y hy α hα0 hα1
  have := hc hy h0 hα0 (by linarith : (0 : ℝ) ≤ 1 - α) (by ring)
  rwa [smul_zero, add_zero] at this

/-- **Property (xii)** (MWG, p. 134): a convex cone is exactly a convex set with constant
returns to scale. -/
theorem isConvexCone_iff (Y : Set (Fin L → ℝ)) :
    IsConvexCone Y ↔ Convex ℝ Y ∧ ConstantReturns Y := by
  constructor
  · intro h
    refine ⟨fun y hy y' hy' α β hα hβ _ => h y hy y' hy' α β hα hβ, fun y hy α hα => ?_⟩
    have := h y hy y hy α 0 hα le_rfl
    rwa [zero_smul, add_zero] at this
  · rintro ⟨hc, hcr⟩ y hy y' hy' α β hα hβ
    rcases (add_nonneg hα hβ).lt_or_eq with hpos | hzero
    · have hm := hc hy hy' (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le)
        (by field_simp)
      have := hcr _ hm (α + β) hpos.le
      have heq : (α + β) • ((α / (α + β)) • y + (β / (α + β)) • y') = α • y + β • y' := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne']
      rwa [heq] at this
    · have ha : α = 0 := by linarith
      have hb : β = 0 := by linarith
      subst ha hb
      have := hcr y hy 0 le_rfl
      simpa using this

/-- **Proposition 5.B.1** (MWG, p. 134). `Y` is additive and has nonincreasing returns to scale
if and only if it is a convex cone. -/
theorem proposition_5_B_1 (Y : Set (Fin L → ℝ)) :
    Additive Y ∧ NonincreasingReturns Y ↔ IsConvexCone Y := by
  constructor
  · rintro ⟨hadd, hnir⟩
    have key : ∀ y ∈ Y, ∀ α : ℝ, 0 ≤ α → α • y ∈ Y := by
      intro y hy α hα
      obtain ⟨k, hk⟩ := exists_nat_gt α
      have hk0 : (0 : ℝ) < k := lt_of_le_of_lt hα hk
      have hkpos : 0 < k := by exact_mod_cast hk0
      have h1 := hnir _ (additive_nsmul hadd hy k hkpos) (α / k) (div_nonneg hα hk0.le)
        ((div_le_one hk0).mpr hk.le)
      rwa [smul_smul, div_mul_cancel₀ _ hk0.ne'] at h1
    intro y hy y' hy' α β hα hβ
    exact hadd _ (key y hy α hα) _ (key y' hy' β hβ)
  · intro h
    refine ⟨fun y hy y' hy' => ?_, fun y hy α hα _ => ?_⟩
    · have := h y hy y' hy' 1 1 zero_le_one zero_le_one
      simpa using this
    · have := h y hy y hy α 0 hα le_rfl
      rwa [zero_smul, add_zero] at this

/-- The vector `(y, t) ∈ ℝ^{L+1}`. -/
def extendVec (y : Fin L → ℝ) (t : ℝ) : Fin (L + 1) → ℝ := Fin.snoc y t

theorem extendVec_smul (a : ℝ) (y : Fin L → ℝ) (t : ℝ) :
    a • extendVec y t = extendVec (a • y) (a * t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec]

theorem extendVec_add (y y' : Fin L → ℝ) (t t' : ℝ) :
    extendVec y t + extendVec y' t' = extendVec (y + y') (t + t') := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec]

theorem extendVec_inj {y y' : Fin L → ℝ} {t t' : ℝ} :
    extendVec y t = extendVec y' t' ↔ y = y' ∧ t = t' :=
  Fin.snoc_inj

/-- **Proposition 5.B.2** (MWG, p. 134), without the hypothesis `0 ∈ Y`, which the proof
(p. 135) does not use: for a convex `Y ⊆ ℝ^L` there is a constant returns, convex
`Y' ⊆ ℝ^{L+1}` with `Y = {y : (y, -1) ∈ Y'}`, namely `Y' = {α(y, -1) : y ∈ Y, α ≥ 0}`. -/
theorem proposition_5_B_2_general {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) :
    ∃ Y' : Set (Fin (L + 1) → ℝ), ConstantReturns Y' ∧ Convex ℝ Y' ∧
      Y = {y | extendVec y (-1) ∈ Y'} := by
  refine ⟨{v | ∃ y ∈ Y, ∃ α : ℝ, 0 ≤ α ∧ v = α • extendVec y (-1)}, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, α, hα, rfl⟩ β hβ
    exact ⟨y, hy, β * α, mul_nonneg hβ hα, by rw [smul_smul]⟩
  · rintro _ ⟨y, hy, α, hα, rfl⟩ _ ⟨y', hy', α', hα', rfl⟩ a b ha hb hab
    rcases (add_nonneg (mul_nonneg ha hα) (mul_nonneg hb hα')).lt_or_eq with hpos | hzero
    · set s := a * α + b * α'
      have hm := hc hy hy' (div_nonneg (mul_nonneg ha hα) hpos.le)
        (div_nonneg (mul_nonneg hb hα') hpos.le) (by rw [← add_div]; exact div_self hpos.ne')
      refine ⟨_, hm, s, hpos.le, ?_⟩
      rw [smul_smul, smul_smul, extendVec_smul, extendVec_smul, extendVec_add,
        extendVec_smul, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne']
      congr 1
      ring
    · have h1 : a * α = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hα']
      have h2 : b * α' = 0 := by linarith [mul_nonneg ha hα, mul_nonneg hb hα']
      refine ⟨y, hy, 0, le_rfl, ?_⟩
      rw [smul_smul, smul_smul, h1, h2]
      simp only [zero_smul, add_zero]
  · ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, 1, zero_le_one, by rw [one_smul]⟩
    · rintro ⟨y', hy', α, _, h⟩
      rw [extendVec_smul, extendVec_inj] at h
      have hα : α = 1 := by linarith [h.2]
      rw [h.1, hα, one_smul]
      exact hy'

/-- **Proposition 5.B.2** (MWG, p. 134), as printed, with `0 ∈ Y`. -/
theorem proposition_5_B_2 {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) (_h0 : (0 : Fin L → ℝ) ∈ Y) :
    ∃ Y' : Set (Fin (L + 1) → ℝ), ConstantReturns Y' ∧ Convex ℝ Y' ∧
      Y = {y | extendVec y (-1) ∈ Y'} :=
  proposition_5_B_2_general hc

/-- **Example 5.B.1** (MWG, p. 128). For `L = 5` and `y = (-5, 2, -6, 3, 0)`, goods 2 and 4 are
outputs (2 and 3 units), goods 1 and 3 are inputs (5 and 6 units), and good 5 is neither. -/
theorem example_5_B_1 :
    let y : Fin 5 → ℝ := ![-5, 2, -6, 3, 0]
    (0 < y 1 ∧ y 1 = 2) ∧ (0 < y 3 ∧ y 3 = 3) ∧ (y 0 < 0 ∧ -y 0 = 5) ∧
      (y 2 < 0 ∧ -y 2 = 6) ∧ y 4 = 0 := by
  norm_num

/-! ### The transformation function -/

/-- **Section 5.B** (MWG, p. 128). `F` is a transformation function for `Y`:
`Y = {y : F(y) ≤ 0}` and `F(y) = 0` exactly on the boundary of `Y`. -/
def IsTransformationFunction (F : (Fin L → ℝ) → ℝ) (Y : Set (Fin L → ℝ)) : Prop :=
  Y = {y | F y ≤ 0} ∧ ∀ y, F y = 0 ↔ y ∈ frontier Y

/-- The partial derivative `∂F(ȳ)/∂y_l`, read off the Fréchet derivative. -/
noncomputable def partialAt (F : (Fin L → ℝ) → ℝ) (y : Fin L → ℝ) (l : Fin L) : ℝ :=
  fderiv ℝ F y (Pi.single l 1)

/-- **Section 5.B** (MWG, p. 129). The marginal rate of transformation of good `l` for good `k`
at `ȳ`, `MRT_{lk}(ȳ) = (∂F(ȳ)/∂y_l)/(∂F(ȳ)/∂y_k)` (computed when `∂F(ȳ)/∂y_k ≠ 0`,
footnote 1). -/
noncomputable def MRT (F : (Fin L → ℝ) → ℝ) (y : Fin L → ℝ) (l k : Fin L) : ℝ :=
  partialAt F y l / partialAt F y k

/-- **Section 5.B** (MWG, p. 129), `∂F/∂y_k dy_k + ∂F/∂y_l dy_l = 0`. If `γ` is a curve on the
transformation frontier `F = 0` through `ȳ` that moves only goods `l ≠ k`, then
`F_k γ_k'(0) + F_l γ_l'(0) = 0`; hence `γ_k'(0) = -MRT_{lk}(ȳ) γ_l'(0)` when `F_k ≠ 0`: the slope
of the frontier is `-MRT`. -/
theorem mrt_slope {F : (Fin L → ℝ) → ℝ} {y : Fin L → ℝ} (hF : DifferentiableAt ℝ F y)
    {γ : ℝ → Fin L → ℝ} {γ' : Fin L → ℝ} (hγ : HasDerivAt γ γ' 0) (h0 : γ 0 = y)
    (hfront : ∀ t, F (γ t) = 0) {l k : Fin L} (hlk : l ≠ k)
    (hother : ∀ i, i ≠ l → i ≠ k → γ' i = 0) :
    partialAt F y k * γ' k + partialAt F y l * γ' l = 0 ∧
      (partialAt F y k ≠ 0 → γ' k = -MRT F y l k * γ' l) := by
  have hcomp : HasDerivAt (fun t => F (γ t)) (fderiv ℝ F y γ') 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F y) (γ 0) := by rw [h0]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hγ
  have hconst : HasDerivAt (fun t => F (γ t)) 0 0 := by
    have : (fun t => F (γ t)) = fun _ => (0 : ℝ) := funext hfront
    rw [this]
    exact hasDerivAt_const 0 0
  have hzero : fderiv ℝ F y γ' = 0 := hcomp.unique hconst
  have hdecomp : γ' = γ' k • Pi.single k 1 + γ' l • Pi.single l 1 := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hlk]
    · by_cases hil : i = l
      · subst hil
        simp [hik]
      · simp [hik, hil, hother i hil hik]
  have key : partialAt F y k * γ' k + partialAt F y l * γ' l = 0 := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    unfold partialAt
    linarith
  refine ⟨key, fun hk => ?_⟩
  unfold MRT
  field_simp
  linarith

/-- A transformation function exists for the half-plane `{y : y₁ + y₂ ≤ 0}` of `ℝ²`:
`F(y) = y₁ + y₂` (Figure 5.B.1's setting), so `IsTransformationFunction` is satisfiable. -/
theorem isTransformationFunction_halfPlane :
    IsTransformationFunction (fun y : Fin 2 → ℝ => y 0 + y 1) {y | y 0 + y 1 ≤ 0} := by
  refine ⟨rfl, fun y => ?_⟩
  have hcont : Continuous fun y : Fin 2 → ℝ => y 0 + y 1 := by fun_prop
  have hcl : IsClosed {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} := isClosed_le hcont continuous_const
  rw [frontier, hcl.closure_eq]
  constructor
  · intro hy
    refine ⟨show y 0 + y 1 ≤ 0 from hy.le, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds] at hint
    have hg : Continuous fun t : ℝ => y + t • (1 : Fin 2 → ℝ) := by fun_prop
    have hpre := hg.continuousAt (x := 0) (by simpa using hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have := hball hmem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] at this
    linarith
  · rintro ⟨hle, hnot⟩
    by_contra hne
    have hlt : y 0 + y 1 < 0 := lt_of_le_of_ne hle hne
    apply hnot
    have hopen : IsOpen {y : Fin 2 → ℝ | y 0 + y 1 < 0} := isOpen_lt hcont continuous_const
    exact interior_maximal (t := {y : Fin 2 → ℝ | y 0 + y 1 < 0})
      (fun z (hz : z 0 + z 1 < 0) => (le_of_lt hz : z 0 + z 1 ≤ 0)) hopen
      (show y 0 + y 1 < 0 from hlt)

/-! ### Single-output technologies -/

/-- The input vector `z = (-y₁, …, -y_{L-1})` of `y ∈ ℝ^{L}` with output in the last place. -/
def inputsOf {n : ℕ} (y : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => -y (Fin.castSucc i)

/-- **Section 5.B** (MWG, p. 129). The production set of a single-output technology with
production function `f` (output good `L`, free disposal of output):
`Y = {(-z, q) : q - f(z) ≤ 0, z ≥ 0}`. -/
def singleOutputSet {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | 0 ≤ inputsOf y ∧ y (Fin.last n) - f (inputsOf y) ≤ 0}

theorem inputsOf_extendVec {n : ℕ} (z : Fin n → ℝ) (q : ℝ) : inputsOf (extendVec (-z) q) = z := by
  funext i
  simp [inputsOf, extendVec]

theorem mem_singleOutputSet {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} {q : ℝ} :
    extendVec (-z) q ∈ singleOutputSet f ↔ 0 ≤ z ∧ q ≤ f z := by
  change 0 ≤ inputsOf (extendVec (-z) q) ∧
      extendVec (-z) q (Fin.last n) - f (inputsOf (extendVec (-z) q)) ≤ 0 ↔ _
  rw [inputsOf_extendVec, sub_nonpos]
  simp [extendVec]

theorem extendVec_inputsOf {n : ℕ} (y : Fin (n + 1) → ℝ) :
    extendVec (-inputsOf y) (y (Fin.last n)) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp [extendVec, inputsOf]

/-- The partial derivative `∂f(z̄)/∂z_l` of a production function. -/
noncomputable def partialF {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (l : Fin n) : ℝ :=
  fderiv ℝ f z (Pi.single l 1)

/-- **Section 5.B** (MWG, p. 130). The marginal rate of technical substitution of input `l` for
input `k` at `z̄`, `MRTS_{lk}(z̄) = (∂f(z̄)/∂z_l)/(∂f(z̄)/∂z_k)`. -/
noncomputable def MRTS {n : ℕ} (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (l k : Fin n) : ℝ :=
  partialF f z l / partialF f z k

/-- **Exercise 5.B.2** (MWG, p. 132). A single-output technology has constant returns to scale
if and only if its production function is homogeneous of degree one on `ℝ^{L-1}_+`. -/
theorem exercise_5_B_2 {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ConstantReturns (singleOutputSet f) ↔
      ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → f (α • z) = α * f z := by
  constructor
  · intro h z hz α hα
    have key : ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → α * f z ≤ f (α • z) := by
      intro z hz α hα
      have hm : extendVec (-z) (f z) ∈ singleOutputSet f := mem_singleOutputSet.mpr ⟨hz, le_rfl⟩
      have := h _ hm α hα.le
      rw [extendVec_smul, smul_neg] at this
      exact (mem_singleOutputSet.mp this).2
    apply le_antisymm
    · have hz' : 0 ≤ α • z := smul_nonneg hα.le hz
      have := key (α • z) hz' α⁻¹ (inv_pos.mpr hα)
      rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at this
      have h2 := mul_le_mul_of_nonneg_left this hα.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
    · exact key z hz α hα
  · intro h y hy α hα
    have hy' := hy
    rw [← extendVec_inputsOf y] at hy' ⊢
    obtain ⟨hz, hq⟩ := mem_singleOutputSet.mp hy'
    rw [extendVec_smul, smul_neg, mem_singleOutputSet]
    refine ⟨smul_nonneg hα hz, ?_⟩
    rcases hα.lt_or_eq with hpos | hzero
    · rw [h _ hz α hpos]
      exact mul_le_mul_of_nonneg_left hq hpos.le
    · subst hzero
      have h0 := h 0 le_rfl 2 two_pos
      rw [smul_zero] at h0
      rw [zero_smul, zero_mul]
      linarith

/-- **Exercise 5.B.3** (MWG, p. 134). A single-output production set is convex if and only if
the production function is concave on `ℝ^{L-1}_+`. -/
theorem exercise_5_B_3 {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Convex ℝ (singleOutputSet f) ↔ ConcaveOn ℝ {z : Fin n → ℝ | 0 ≤ z} f := by
  have hconv : Convex ℝ {z : Fin n → ℝ | 0 ≤ z} := fun x hx y hy a b ha hb _ =>
    show 0 ≤ a • x + b • y from add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  constructor
  · intro h
    refine ⟨hconv, fun z hz z' hz' a b ha hb hab => ?_⟩
    have hm := h (mem_singleOutputSet.mpr ⟨hz, le_rfl⟩)
      (mem_singleOutputSet.mpr ⟨hz', le_rfl⟩) ha hb hab
    rw [extendVec_smul, extendVec_smul, extendVec_add, smul_neg, smul_neg, ← neg_add,
      mem_singleOutputSet] at hm
    simpa [smul_eq_mul] using hm.2
  · intro h y hy y' hy' a b ha hb hab
    rw [← extendVec_inputsOf y] at hy
    rw [← extendVec_inputsOf y'] at hy'
    obtain ⟨hz, hq⟩ := mem_singleOutputSet.mp hy
    obtain ⟨hz', hq'⟩ := mem_singleOutputSet.mp hy'
    rw [← extendVec_inputsOf y, ← extendVec_inputsOf y', extendVec_smul, extendVec_smul,
      extendVec_add, smul_neg, smul_neg, ← neg_add, mem_singleOutputSet]
    refine ⟨hconv hz hz' ha hb hab, ?_⟩
    calc a * y (Fin.last n) + b * y' (Fin.last n) ≤ a * f (inputsOf y) + b * f (inputsOf y') :=
          add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left hq' hb)
      _ ≤ f (a • inputsOf y + b • inputsOf y') := by
          have := h.2 hz hz' ha hb hab
          simpa [smul_eq_mul] using this

/-- **Exercise 5.B.1** (MWG, p. 132), drawn as two sets in `ℝ²`. The half-plane
`{y : y₁ + y₂ ≤ 0}` violates irreversibility (it contains `(1, -1)` and `(-1, 1)`), and
`{y : y₁ ≤ 0, y₂ ≤ -y₁}` satisfies it. -/
theorem exercise_5_B_1 :
    ¬ Irreversible {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} ∧
      Irreversible {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ y 1 ≤ -y 0} := by
  constructor
  · intro h
    have hy : (![1, -1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} := by
      simp
    have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp at this
    apply h _ hy hne
    simp
  · rintro y ⟨h0, h1⟩ hne ⟨h0', h1'⟩
    simp only [Pi.neg_apply, neg_neg] at h0' h1'
    apply hne
    funext i
    fin_cases i <;> simp <;> linarith

/-- **Figure 5.B.8** (MWG, p. 133). The staircase technology in `ℝ²` (output in integer
amounts, each unit costing one unit of input) is additive but not convex. -/
theorem figure_5_B_8 :
    Additive {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} ∧
      ¬ Convex ℝ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} := by
  constructor
  · rintro y ⟨k, hk1, hk0⟩ y' ⟨k', hk1', hk0'⟩
    refine ⟨k + k', ?_, ?_⟩ <;> simp only [Pi.add_apply, Nat.cast_add] <;> linarith
  · intro h
    have ha : (![-1, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} :=
      ⟨1, by simp, by simp⟩
    have hb : (0 : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ k : ℕ, y 1 ≤ k ∧ y 0 ≤ -k} :=
      ⟨0, by simp, by simp⟩
    obtain ⟨k, hk1, hk0⟩ := h ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero] at hk1 hk0
    norm_num at hk1 hk0
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num at hk1
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean`.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.CompetitiveFirms.Consumer

variable {X : Type*}

/-- Every pair of alternatives can be compared, including an alternative with itself. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- Weak preference is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- The book's standing rationality assumption: complete and transitive preference. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Alternatives at least as good as every feasible alternative. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Preference induced by utility, oriented with the preferred alternative first. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- A utility represents exactly the given weak preference. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Strict preference is weak preference without its reverse. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference is weak preference in both directions. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- Utility-induced preferences satisfy the chapter's rationality assumption. -/
theorem utilityPref_rational (u : X → ℝ) : Rational (UtilityPref u) :=
  ⟨fun x y => le_total (u y) (u x), fun _ _ _ hxy hyz => hyz.trans hxy⟩

/-- The consumption domain includes every boundary bundle and the origin. -/
abbrev NonnegativeOrthant (k : ℕ) := {x : Fin k → ℝ // 0 ≤ x}

/-- Local insatiability uses the book's closed-ball inequality. -/
def LocallyInsatiable [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ Strict r y x

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- A convex combination as a point of its convex consumption domain. -/
def Mix (hS : Convex ℝ S) (x y : S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) : S :=
  ⟨a • x.val + (1 - a) • y.val,
    hS x.property y.property ha.1 (sub_nonneg.mpr ha.2) (by ring)⟩

/-- Internal convexity of a feasible menu agrees with closure under mixtures. -/
def ConvexMenu (hS : Convex ℝ S) (A : Set S) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a, ∀ ha : a ∈ Set.Icc 0 1, Mix hS x y a ha ∈ A

/-- Mixtures are weakly better than the worse endpoint. -/
def ConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, r x y → ∀ a, ∀ ha : a ∈ Set.Icc 0 1, r (Mix hS x y a ha) y

/-- Distinct endpoints give strictly better interior mixtures than the worse endpoint. -/
def StrictlyConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, x ≠ y → r x y → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    Strict r (Mix hS x y a ⟨ha.1.le, ha.2.le⟩) y

/-- Jensen's concavity inequality, on the actual consumption domain. -/
def ConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1,
    a * u x + (1 - a) * u y ≤ u (Mix hS x y a ha)

/-- The mixture's utility is at least the lesser endpoint utility. -/
def QuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1, min (u x) (u y) ≤ u (Mix hS x y a ha)

/-- Distinct endpoints give a strict utility improvement over the worse one. -/
def StrictlyQuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y, x ≠ y → u y ≤ u x → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    u y < u (Mix hS x y a ⟨ha.1.le, ha.2.le⟩)

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean`.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.CompetitiveFirms.Consumer

open scoped NNReal

/-- The strictly positive finite-dimensional price vectors of Section 3.1. -/
abbrev PositivePrices (k : ℕ) := {p : Fin k → ℝ // ∀ j, 0 < p j}

/-- The zero consumption bundle, feasible at every nonnegative income. -/
def ZeroBundle (k : ℕ) : NonnegativeOrthant k := ⟨0, le_rfl⟩

/-- Expenditure at constant unit prices, the finite scalar product `p · x`. -/
def Expenditure {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) : ℝ :=
  ∑ j, p.val j * x.val j

/-- The budget-feasible bundles at a strictly positive price vector and nonnegative income. -/
def BudgetSet {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  {x | Expenditure p x ≤ (y : ℝ)}

/-- The zero bundle costs nothing. -/
theorem expenditure_zero {k : ℕ} (p : PositivePrices k) :
    Expenditure p (ZeroBundle k) = 0 := by simp [Expenditure, ZeroBundle]

/-- Every feasible consumption expenditure is nonnegative. -/
theorem expenditure_nonneg {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) :
    0 ≤ Expenditure p x :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (p.property j).le (x.property j))

/-- Every nonnegative-income budget set is nonempty. -/
theorem budgetSet_nonempty {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    (BudgetSet p y).Nonempty := by
  refine ⟨ZeroBundle k, ?_⟩
  change Expenditure p (ZeroBundle k) ≤ (y : ℝ)
  rw [expenditure_zero]
  exact y.property

/-- Spending on one good cannot exceed the total nonnegative expenditure. -/
theorem commodity_expenditure_le {k : ℕ} (p : PositivePrices k)
    (x : NonnegativeOrthant k) (j : Fin k) : p.val j * x.val j ≤ Expenditure p x :=
  Finset.single_le_sum (fun i _ => mul_nonneg (p.property i).le (x.property i))
    (Finset.mem_univ j)

/-- Each budget-feasible coordinate is bounded by income divided by its price. -/
theorem budgetSet_coordinate_bound {k : ℕ} (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ BudgetSet p y) (j : Fin k) :
    x.val j ≤ (y : ℝ) / p.val j := by
  apply (le_div_iff₀ (p.property j)).mpr
  simpa only [mul_comm] using (commodity_expenditure_le p x j).trans hx

/-- At zero income the zero bundle is the only feasible consumption. -/
theorem budgetSet_zero {k : ℕ} (p : PositivePrices k) :
    BudgetSet p 0 = {ZeroBundle k} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    funext j
    apply le_antisymm
    · change x.val j ≤ 0
      simpa only [NNReal.coe_zero, zero_div] using budgetSet_coordinate_bound p 0 hx j
    · exact x.property j
  · rintro rfl
    change Expenditure p (ZeroBundle k) ≤ 0
    exact (expenditure_zero p).le

/-- Expenditure is continuous in the consumption bundle. -/
theorem expenditure_continuous {k : ℕ} (p : PositivePrices k) : Continuous (Expenditure p) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)

/-- Feasibility is a closed condition inside the nonnegative orthant. -/
theorem budgetSet_isClosed {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsClosed (BudgetSet p y) := isClosed_le (expenditure_continuous p) continuous_const

/-- Positive prices put the closed budget set inside a compact coordinate box. -/
theorem budgetSet_isCompact {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (BudgetSet p y) := by
  let b : Fin k → ℝ := fun j => (y : ℝ) / p.val j
  have hbox : IsCompact ((Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹'
      Set.Icc 0 b) :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  apply hbox.of_isClosed_subset (budgetSet_isClosed p y)
  intro x hx
  exact ⟨x.property, fun j => budgetSet_coordinate_bound p y hx j⟩

/-- Expenditure of a mixture is the corresponding mixture of expenditures. -/
theorem expenditure_mix {k : ℕ} (p : PositivePrices k) (x z : NonnegativeOrthant k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) =
      a * Expenditure p x + (1 - a) * Expenditure p z := by
  change (∑ j, p.val j * (a * x.val j + (1 - a) * z.val j)) = _
  calc
    _ = ∑ j, (a * (p.val j * x.val j) + (1 - a) * (p.val j * z.val j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

/-- Budget sets are convex, without any assumption on the consumer's utility. -/
theorem budgetSet_convex {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (BudgetSet p y) := by
  intro x hx z hz a ha
  have he := expenditure_mix p x z a ha
  change Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) ≤ (y : ℝ)
  rw [he]
  have hx' := mul_le_mul_of_nonneg_left hx ha.1
  have hz' := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha.2)
  linarith

/-- Multiply every commodity price by the same strictly positive factor. -/
def ScalePrices {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) : PositivePrices k :=
  ⟨fun j => a * p.val j, fun j => mul_pos ha (p.property j)⟩

/-- Scaling all unit prices scales expenditure by the same factor. -/
theorem expenditure_scalePrices {k : ℕ} (a : ℝ) (ha : 0 < a)
    (p : PositivePrices k) (x : NonnegativeOrthant k) :
    Expenditure (ScalePrices a ha p) x = a * Expenditure p x := by
  simp only [Expenditure, ScalePrices, mul_assoc, Finset.mul_sum]

/-- Simultaneous positive scaling of prices and income leaves the entire budget set unchanged. -/
theorem budgetSet_scale {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    BudgetSet (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = BudgetSet p y := by
  ext x
  change Expenditure (ScalePrices a ha p) x ≤ a * (y : ℝ) ↔ _
  rw [expenditure_scalePrices, mul_le_mul_iff_right₀ ha]
  rfl

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean`.

# Commodities and consumption sets

MWG, Sections 2.B and 2.C, pp. 17–20. A commodity vector is a point of `ℝ^L`, encoded as
`Fin L → ℝ`. The standard consumption set is the nonnegative orthant `ℝ^L_+`; it is convex
(p. 19). The six consumption sets drawn in Figures 2.C.1–2.C.6 are defined for `L = 2`
(good `0` is the horizontal axis, good `1` the vertical axis), and the text's claims on
p. 20 are proved: the sets of Figures 2.C.1, 2.C.4, 2.C.5 and 2.C.6 are convex, and those of
Figures 2.C.2 and 2.C.3 are not.

The orthant is bridged to Kreps' `NonnegativeOrthant` subtype (Kreps I, Chapter 3).
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+ = {x ∈ ℝ^L : x_ℓ ≥ 0}`. -/
def nonnegOrthant (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ l, 0 ≤ x l}

/-- Membership in `ℝ^L_+` is the pointwise order `0 ≤ x`. -/
theorem mem_nonnegOrthant_iff {L : ℕ} (x : Fin L → ℝ) : x ∈ nonnegOrthant L ↔ 0 ≤ x :=
  Iff.rfl

/-- Bridge: MWG's `ℝ^L_+` is exactly the carrier of Kreps' `NonnegativeOrthant L`. -/
theorem range_val_nonnegativeOrthant (L : ℕ) :
    Set.range (Subtype.val : Kreps.CompetitiveFirms.Consumer.NonnegativeOrthant L → Fin L → ℝ) =
      nonnegOrthant L := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- **Footnote 2** (MWG, p. 19). The `ℓ`th entry of `αx + (1-α)x'` is `αx_ℓ + (1-α)x'_ℓ`. -/
theorem convexCombination_apply {L : ℕ} (x x' : Fin L → ℝ) (a : ℝ) (l : Fin L) :
    (a • x + (1 - a) • x') l = a * x l + (1 - a) * x' l := by
  simp [smul_eq_mul]

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+` is convex. -/
theorem convex_nonnegOrthant (L : ℕ) : Convex ℝ (nonnegOrthant L) := by
  intro x hx y hy a b ha hb _ l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

/-- **Figure 2.C.1** (MWG, p. 19). Bread (good `0`) and leisure (good `1`): both nonnegative
and at most 24 hours of leisure. -/
def figure_2_C_1_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Figure 2.C.2** (MWG, p. 19). Good `0` divisible, good `1` in nonnegative integer
amounts. -/
def figure_2_C_2_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ ∃ n : ℕ, x 1 = n}

/-- **Figure 2.C.3** (MWG, p. 19). Bread in Washington or bread in New York at noon, but not
both: one of the two coordinates is zero. -/
def figure_2_C_3_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 = 0 ∨ x 1 = 0)}

/-- **Figure 2.C.4** (MWG, p. 19). Survival needs: at least four slices of bread in total. -/
def figure_2_C_4_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 4 ≤ x 0 + x 1}

/-- **Figure 2.C.5** (MWG, p. 20). At most 16 hours of work, so leisure lies in `[8, 24]`. -/
def figure_2_C_5_set : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 8 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Figure 2.C.6** (MWG, p. 20). The consumption set `ℝ²_+`. -/
def figure_2_C_6_set : Set (Fin 2 → ℝ) := nonnegOrthant 2

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.1 is convex. -/
theorem convex_figure_2_C_1 : Convex ℝ figure_2_C_1_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_1_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.4 is convex. -/
theorem convex_figure_2_C_4 : Convex ℝ figure_2_C_4_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_4_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.5 is convex. -/
theorem convex_figure_2_C_5 : Convex ℝ figure_2_C_5_set := by
  intro x hx y hy a b ha hb hab
  simp only [figure_2_C_5_set, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.6 is convex. -/
theorem convex_figure_2_C_6 : Convex ℝ figure_2_C_6_set := convex_nonnegOrthant 2

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.2 is not convex: the
midpoint of `(0,0)` and `(0,1)` has half a unit of the indivisible good. -/
theorem not_convex_figure_2_C_2 : ¬ Convex ℝ figure_2_C_2_set := by
  intro h
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ figure_2_C_2_set := ⟨le_rfl, 0, by simp⟩
  have h1 : (![0, 1] : Fin 2 → ℝ) ∈ figure_2_C_2_set := ⟨le_rfl, 1, by simp⟩
  have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨_, n, hn⟩ := hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hn
  norm_num at hn
  rcases Nat.lt_or_ge n 1 with h' | h'
  · have : n = 0 := by omega
    subst this
    norm_num at hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h'
    linarith

/-- **Section 2.C** (MWG, p. 20). The consumption set of Figure 2.C.3 is not convex: the
midpoint of `(1,0)` and `(0,1)` consumes both goods. -/
theorem not_convex_figure_2_C_3 : ¬ Convex ℝ figure_2_C_3_set := by
  intro h
  have h0 : (![1, 0] : Fin 2 → ℝ) ∈ figure_2_C_3_set := by
    refine ⟨by simp, by simp, Or.inr (by simp)⟩
  have h1 : (![0, 1] : Fin 2 → ℝ) ∈ figure_2_C_3_set := by
    refine ⟨by simp, by simp, Or.inl (by simp)⟩
  have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨_, _, hm⟩ := hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  norm_num at hm

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean`.

# Competitive budgets

MWG, Section 2.D, pp. 20–23, and Exercises 2.D.1–2.D.4 (p. 36). The Walrasian budget set
`B_{p,w} = {x ∈ ℝ^L_+ : p·x ≤ w}` (Definition 2.D.1), the budget hyperplane and its
orthogonality to `p` (Figure 2.D.3), the effect of a price fall (Figure 2.D.2), the
degenerate zero-wealth budget, and convexity of `B_{p,w}`. The budget set over a general
consumption set `X` is convex when `X` is (Exercise 2.D.3(b)) and need not be otherwise
(Exercise 2.D.3(a)); the overtime-and-tax budget set of Figure 2.D.4 is not convex
(Exercise 2.D.4). The lifetime budget of Exercise 2.D.1 and the consumption–leisure budget
of Exercise 2.D.2 are shown to be Walrasian budget sets.

Prices are strictly positive (`p ≫ 0`, p. 20) whenever a result needs it. The set is bridged
to Kreps' `BudgetSet` at positive prices.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Section 2.D** (MWG, p. 20). A price vector is strictly positive, `p ≫ 0`. -/
def StrictlyPositive {L : ℕ} (p : Fin L → ℝ) : Prop := ∀ l, 0 < p l

/-- **Definition 2.D.1** (MWG, p. 21). The Walrasian (competitive) budget set
`B_{p,w} = {x ∈ ℝ^L_+ : p·x ≤ w}`. -/
def budgetSet {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ p ⬝ᵥ x ≤ w}

/-- **Definition 2.D.1** (MWG, p. 21), unfolded. -/
theorem definition_2_D_1 {L : ℕ} (p : Fin L → ℝ) (w : ℝ) (x : Fin L → ℝ) :
    x ∈ budgetSet p w ↔ (∀ l, 0 ≤ x l) ∧ ∑ l, p l * x l ≤ w := Iff.rfl

/-- **Section 2.D** (MWG, p. 21). The budget hyperplane `{x ∈ ℝ^L : p·x = w}`. -/
def budgetHyperplane {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) := {x | p ⬝ᵥ x = w}

/-- Bridge to Kreps I, Chapter 3: at strictly positive prices and nonnegative income, the
carrier of Kreps' `BudgetSet` is MWG's Walrasian budget set. -/
theorem image_val_krepsBudgetSet {L : ℕ} (p : Kreps.CompetitiveFirms.Consumer.PositivePrices L)
    (y : NNReal) :
    Subtype.val '' Kreps.CompetitiveFirms.Consumer.BudgetSet p y = budgetSet p.val (y : ℝ) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, hz⟩
  · rintro ⟨hx, hb⟩
    exact ⟨⟨x, hx⟩, hb, rfl⟩

/-- **Section 2.D** (MWG, p. 21). With `w = 0` and `p ≫ 0` the consumer can afford only
`x = 0`. -/
theorem budgetSet_zero_wealth {L : ℕ} {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    budgetSet p 0 = {0} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have hsum : ∀ l ∈ Finset.univ, 0 ≤ p l * x l := fun l _ => mul_nonneg (hp l).le (hx l)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hsum).mp
      (le_antisymm hb (Finset.sum_nonneg hsum))
    funext l
    have := hz l (Finset.mem_univ l)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hp l).ne'
    · simpa using h
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨fun _ => le_rfl, by simp⟩

/-- **Figure 2.D.3** (MWG, p. 22). The price vector is orthogonal to every displacement
`Δx = x' - x̄` within the budget hyperplane: `p·Δx = 0`. -/
theorem budgetHyperplane_orthogonal {L : ℕ} {p : Fin L → ℝ} {w : ℝ} {x x' : Fin L → ℝ}
    (hx : x ∈ budgetHyperplane p w) (hx' : x' ∈ budgetHyperplane p w) :
    p ⬝ᵥ (x' - x) = 0 := by
  have h1 : p ⬝ᵥ x = w := hx
  have h2 : p ⬝ᵥ x' = w := hx'
  rw [dotProduct_sub, h1, h2, sub_self]

/-- **Figure 2.D.1** (MWG, p. 21). For `L = 2` the budget line is
`x₂ = w/p₂ - (p₁/p₂) x₁`, with slope `-(p₁/p₂)`. -/
theorem budgetLine_two_goods {p : Fin 2 → ℝ} (hp : StrictlyPositive p) (w : ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ budgetHyperplane p w ↔ x 1 = w / p 1 - (p 0 / p 1) * x 0 := by
  have h1 := (hp 1).ne'
  change p ⬝ᵥ x = w ↔ _
  simp only [dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Figure 2.D.2** (MWG, p. 21). A fall in the price of good 2 (with `p₁` and `w` fixed)
enlarges the budget set. -/
theorem budgetSet_subset_of_price_fall {p : Fin 2 → ℝ} {w q : ℝ} (hq : q ≤ p 1) :
    budgetSet p w ⊆ budgetSet ![p 0, q] w := by
  rintro x ⟨hx, hb⟩
  refine ⟨hx, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb ⊢
  nlinarith [hx 1]

/-- **Figure 2.D.2** (MWG, p. 21). With `w > 0` and a strict fall `p̄₂ < p₂`, the budget set
grows strictly: the new vertex `(0, w/p̄₂)` was not affordable before. -/
theorem budgetSet_ssubset_of_price_fall {p : Fin 2 → ℝ} {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q)
    (hq : q < p 1) : budgetSet p w ⊂ budgetSet ![p 0, q] w := by
  refine ⟨budgetSet_subset_of_price_fall hq.le, fun hsub => ?_⟩
  have hmem : (![0, w / q] : Fin 2 → ℝ) ∈ budgetSet ![p 0, q] w := by
    refine ⟨fun l => ?_, ?_⟩
    · fin_cases l
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        positivity
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      simp
  obtain ⟨_, hb⟩ := hsub hmem
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_add] at hb
  have : q * w < p 1 * w := mul_lt_mul_of_pos_right hq hw
  rw [mul_div_assoc', div_le_iff₀ hq0] at hb
  linarith

/-- **Figure 2.D.2** (MWG, p. 21). The new budget line is steeper: `p₁/p₂ < p₁/p̄₂`. -/
theorem budgetLine_steeper {p : Fin 2 → ℝ} (hp : StrictlyPositive p) {q : ℝ} (hq0 : 0 < q)
    (hq : q < p 1) : p 0 / p 1 < p 0 / q :=
  div_lt_div_of_pos_left (hp 0) hq0 hq

/-- **Section 2.D** (MWG, p. 22). The Walrasian budget set is convex (for every `p`, `w`). -/
theorem convex_budgetSet {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Convex ℝ (budgetSet p w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_nonnegOrthant L hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w + b * w := add_le_add h1 h2
    _ = w := by rw [← add_mul, hab, one_mul]

/-- **Exercise 2.D.3** (MWG, p. 36). The budget set over a general consumption set `X`,
`B_{p,w} = {x ∈ X : p·x ≤ w}`. -/
def budgetSetOn {L : ℕ} (X : Set (Fin L → ℝ)) (p : Fin L → ℝ) (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ X ∧ p ⬝ᵥ x ≤ w}

/-- With `X = ℝ^L_+`, the general budget set is the Walrasian budget set. -/
theorem budgetSetOn_nonnegOrthant {L : ℕ} (p : Fin L → ℝ) (w : ℝ) :
    budgetSetOn (nonnegOrthant L) p w = budgetSet p w := rfl

/-- **Exercise 2.D.3(b)** (MWG, p. 36). If the consumption set `X` is convex, so is
`B_{p,w}`. -/
theorem exercise_2_D_3b {L : ℕ} {X : Set (Fin L → ℝ)} (hX : Convex ℝ X) (p : Fin L → ℝ)
    (w : ℝ) : Convex ℝ (budgetSetOn X p w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w + b * w := add_le_add h1 h2
    _ = w := by rw [← add_mul, hab, one_mul]

/-- **Exercise 2.D.3(a)** (MWG, p. 36). With the consumption set of Figure 2.C.3 and
`(p, w) ≫ 0`, the budget set is not convex. -/
theorem exercise_2_D_3a {p : Fin 2 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    ¬ Convex ℝ (budgetSetOn figure_2_C_3_set p w) := by
  intro h
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  have hA : (![w / p 0, 0] : Fin 2 → ℝ) ∈ budgetSetOn figure_2_C_3_set p w := by
    refine ⟨⟨by simp only [Matrix.cons_val_zero]; exact div_nonneg hw.le (hp 0).le,
      by simp, Or.inr (by simp)⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    simp
  have hB : (![0, w / p 1] : Fin 2 → ℝ) ∈ budgetSetOn figure_2_C_3_set p w := by
    refine ⟨⟨by simp, by simp only [Matrix.cons_val_one]; exact div_nonneg hw.le (hp 1).le,
      Or.inl (by simp)⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    simp
  obtain ⟨⟨_, _, hm⟩, _⟩ := h hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  rcases hm with hm | hm
  · have : 0 < w / p 0 := div_pos hw (hp 0)
    linarith
  · have : 0 < w / p 1 := div_pos hw (hp 1)
    linarith

/-- **Figure 2.D.4** (MWG, p. 22). Pre-tax labour income with `ℓ` hours of leisure: wage `s`
for the first 8 hours of work and overtime wage `s'` beyond. -/
noncomputable def figure_2_D_4_income (s s' leisure : ℝ) : ℝ :=
  if 16 ≤ leisure then s * (24 - leisure) else 8 * s + s' * (16 - leisure)

/-- **Figure 2.D.4** (MWG, p. 22). Affordable consumption (price 1): labour income above
`M` is taxed at rate `t`. -/
noncomputable def figure_2_D_4_consumption (s s' t M leisure : ℝ) : ℝ :=
  min (figure_2_D_4_income s s' leisure)
    (M + (1 - t) * (figure_2_D_4_income s s' leisure - M))

/-- **Figure 2.D.4** (MWG, p. 22). The budget set in (consumption, leisure) space:
coordinate `0` is consumption, coordinate `1` is leisure hours. -/
def figure_2_D_4_set (s s' t M : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ figure_2_D_4_consumption s s' t M (x 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ 24}

/-- **Exercise 2.D.4** (MWG, p. 36). The budget set of Figure 2.D.4 (wages `0 < s < s'`, a
tax rate `t ≥ 0` on labour income above `M > 8s`) is not convex: the overtime kink at
16 hours of leisure is convex toward the origin. -/
theorem exercise_2_D_4 {s s' t M : ℝ} (hs : 0 < s) (hss : s < s') (ht0 : 0 ≤ t)
    (hM : 8 * s < M) : ¬ Convex ℝ (figure_2_D_4_set s s' t M) := by
  intro h
  have hs' : 0 < s' := hs.trans hss
  set e : ℝ := min 1 ((M - 8 * s) / s') with he
  have he0 : 0 < e := lt_min one_pos (div_pos (by linarith) hs')
  have he1 : e ≤ 1 := min_le_left _ _
  have heM : s' * e ≤ M - 8 * s := by
    have : e ≤ (M - 8 * s) / s' := min_le_right _ _
    rw [le_div_iff₀ hs'] at this
    linarith
  -- the corner with no work
  have hA : (![0, 24] : Fin 2 → ℝ) ∈ figure_2_D_4_set s s' t M := by
    refine ⟨by simp, ?_, by simp, by simp⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, figure_2_D_4_consumption,
      figure_2_D_4_income]
    norm_num
    nlinarith
  -- a point with a little overtime and untaxed income
  have hyB : figure_2_D_4_income s s' (16 - e) = 8 * s + s' * e := by
    simp only [figure_2_D_4_income]
    split_ifs with hc
    · linarith
    · ring
  have hcB : figure_2_D_4_consumption s s' t M (16 - e) = 8 * s + s' * e := by
    simp only [figure_2_D_4_consumption, hyB]
    apply min_eq_left
    nlinarith
  have hB : (![8 * s + s' * e, 16 - e] : Fin 2 → ℝ) ∈ figure_2_D_4_set s s' t M := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcB] <;> nlinarith
  obtain ⟨_, hm, _, _⟩ := h hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hm
  have hle : figure_2_D_4_consumption s s' t M (1 / 2 * 24 + 1 / 2 * (16 - e)) ≤
      s * (24 - (1 / 2 * 24 + 1 / 2 * (16 - e))) := by
    simp only [figure_2_D_4_consumption, figure_2_D_4_income]
    split_ifs with hc
    · exact min_le_left _ _
    · exfalso
      apply hc
      linarith
  nlinarith

/-- **Exercise 2.D.1** (MWG, p. 36). A consumer living two periods, with wealth `w` at
birth, who can save or borrow `σ` at interest rate `r > -1`: the lifetime budget set is the
Walrasian budget set at present-value prices `(p₁, p₂/(1+r))`. -/
theorem exercise_2_D_1 {p : Fin 2 → ℝ} {r w : ℝ} (hr : -1 < r) :
    {x : Fin 2 → ℝ | x ∈ nonnegOrthant 2 ∧ ∃ σ : ℝ, p 0 * x 0 + σ = w ∧
      p 1 * x 1 ≤ (1 + r) * σ} = budgetSet ![p 0, p 1 / (1 + r)] w := by
  have hr' : 0 < 1 + r := by linarith
  ext x
  simp only [budgetSet, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, σ, h1, h2⟩
    refine ⟨hx, ?_⟩
    have : p 1 * x 1 / (1 + r) ≤ σ := by rw [div_le_iff₀ hr']; linarith
    have h3 : p 1 / (1 + r) * x 1 = p 1 * x 1 / (1 + r) := by ring
    linarith
  · rintro ⟨hx, hb⟩
    refine ⟨hx, w - p 0 * x 0, by ring, ?_⟩
    have h3 : p 1 / (1 + r) * x 1 = p 1 * x 1 / (1 + r) := by ring
    rw [h3] at hb
    have : p 1 * x 1 / (1 + r) ≤ w - p 0 * x 0 := by linarith
    rw [div_le_iff₀ hr'] at this
    linarith

/-- **Exercise 2.D.2** (MWG, p. 36). Consumption good `x` at price `p` and leisure `h`, with
wage `s = 1`, 24 hours and no other wealth: `p·x ≤ 1·(24 - h)`, `0 ≤ h ≤ 24`. This is the
Walrasian budget set at prices `(p, 1)` and wealth 24 (the bound `h ≤ 24` is implied). -/
theorem exercise_2_D_2 {p : ℝ} (hp : 0 < p) :
    {x : Fin 2 → ℝ | x ∈ nonnegOrthant 2 ∧ x 1 ≤ 24 ∧ p * x 0 ≤ 1 * (24 - x 1)} =
      budgetSet ![p, 1] 24 := by
  ext x
  simp only [budgetSet, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, _, hb⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hb⟩
    have := mul_nonneg hp.le (hx 0)
    exact ⟨hx, by linarith, by linarith⟩

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean`.

# Walrasian demand: homogeneity, Walras' law and comparative-statics notation

MWG, Section 2.E, pp. 23–26, and Exercises 2.E.1 (p. 23) and 2.E.7 (p. 37).

* Walrasian demand correspondences and functions on the domain `p ≫ 0`, `w > 0`;
  homogeneity of degree zero (Definition 2.E.1) and Walras' law (Definition 2.E.2), with the
  single-valued case bridged to the singleton correspondence.
* `B_{αp,αw} = B_{p,w}` (p. 23); Walrasian budget sets determine `(p, w)` up to scale, so a
  homogeneous demand depends only on the budget set (the choice-structure remark, p. 24); no
  finite set (in particular no two- or three-element set) is a Walrasian budget set.
* Normalisations `p_ℓ = 1` and `w = 1` (p. 24).
* Notation for derivatives: a derivative `D` of `(p, w) ↦ x(p, w)` at `(p, w)` is a
  continuous linear map; `∂x_ℓ/∂p_k` and `∂x_ℓ/∂w` are its values at coordinate directions,
  `D_p x` and `D_w x` collect them (pp. 25–26), and `D(v, c) = D_p x · v + c D_w x`.
* Engel functions, wealth expansion paths, normal, inferior and Giffen goods (pp. 24–26).
* Exercise 2.E.1: the given demand is homogeneous of degree zero for every `β`, and satisfies
  Walras' law if and only if `β = 1`. Exercise 2.E.7.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Section 2.D–2.E** (MWG, pp. 21, 23). The price–wealth domain `p ≫ 0`, `w > 0`. -/
def PWDomain {L : ℕ} (p : Fin L → ℝ) (w : ℝ) : Prop := StrictlyPositive p ∧ 0 < w

/-- **Section 2.E** (MWG, p. 23). A Walrasian demand correspondence `x(p, w)`. -/
abbrev DemandCorrespondence (L : ℕ) := (Fin L → ℝ) → ℝ → Set (Fin L → ℝ)

/-- **Section 2.E** (MWG, p. 23). A single-valued Walrasian demand function `x(p, w)`. -/
abbrev DemandFunction (L : ℕ) := (Fin L → ℝ) → ℝ → Fin L → ℝ

/-- **Definition 2.E.1** (MWG, p. 23). The demand correspondence is homogeneous of degree zero:
`x(αp, αw) = x(p, w)` for all `p ≫ 0`, `w > 0`, `α > 0`. -/
def HomogeneousZeroCorr {L : ℕ} (x : DemandCorrespondence L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x (α • p) (α * w) = x p w

/-- **Definition 2.E.2** (MWG, p. 23). Walras' law: `p·x = w` for every `x ∈ x(p, w)`,
`p ≫ 0`, `w > 0`. -/
def WalrasLawCorr {L : ℕ} (x : DemandCorrespondence L) : Prop :=
  ∀ p w, PWDomain p w → ∀ y ∈ x p w, p ⬝ᵥ y = w

/-- **Definition 2.E.1** (MWG, p. 23) for a demand function. -/
def HomogeneousZero {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x (α • p) (α * w) = x p w

/-- **Definition 2.E.2** (MWG, p. 23) for a demand function. -/
def WalrasLaw {L : ℕ} (x : DemandFunction L) : Prop := ∀ p w, PWDomain p w → p ⬝ᵥ x p w = w

/-- The singleton correspondence of a demand function. -/
def toCorrespondence {L : ℕ} (x : DemandFunction L) : DemandCorrespondence L :=
  fun p w => {x p w}

/-- Homogeneity of a demand function is homogeneity of its singleton correspondence. -/
theorem homogeneousZero_iff_corr {L : ℕ} (x : DemandFunction L) :
    HomogeneousZero x ↔ HomogeneousZeroCorr (toCorrespondence x) := by
  constructor
  · intro h p w α hd ha
    simp only [toCorrespondence, h p w α hd ha]
  · intro h p w α hd ha
    have := h p w α hd ha
    simpa [toCorrespondence] using this

/-- Walras' law for a demand function is Walras' law for its singleton correspondence. -/
theorem walrasLaw_iff_corr {L : ℕ} (x : DemandFunction L) :
    WalrasLaw x ↔ WalrasLawCorr (toCorrespondence x) := by
  constructor
  · intro h p w hd y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact h p w hd
  · intro h p w hd
    exact h p w hd _ rfl

/-- Scaling preserves the domain. -/
theorem pwDomain_smul {L : ℕ} {p : Fin L → ℝ} {w α : ℝ} (hd : PWDomain p w) (ha : 0 < α) :
    PWDomain (α • p) (α * w) :=
  ⟨fun l => by simpa using mul_pos ha (hd.1 l), mul_pos ha hd.2⟩

/-- **Section 2.E** (MWG, p. 23). A proportional change in prices and wealth leaves the budget
set unchanged: `B_{αp,αw} = B_{p,w}` for `α > 0`. -/
theorem budgetSet_smul {L : ℕ} (p : Fin L → ℝ) (w : ℝ) {α : ℝ} (ha : 0 < α) :
    budgetSet (α • p) (α * w) = budgetSet p w := by
  ext y
  simp only [budgetSet, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hy, hb⟩
    exact ⟨hy, le_of_mul_le_mul_left hb ha⟩
  · rintro ⟨hy, hb⟩
    exact ⟨hy, mul_le_mul_of_nonneg_left hb ha.le⟩

/-- The vertex `(w/p_ℓ) e_ℓ` is a budget point. -/
theorem vertex_mem_budgetSet {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    Pi.single l (w / p l) ∈ budgetSet p w := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · subst hk
      simpa using div_nonneg hd.2.le (hd.1 k).le
    · simp [hk]
  · rw [dotProduct_single, mul_div_cancel₀ _ (hd.1 l).ne']

/-- Walrasian budget sets determine price–wealth pairs up to scale: `B_{p,w} = B_{p',w'}`
forces `(p', w') = (w'/w)(p, w)`. -/
theorem budgetSet_eq_imp_proportional {L : ℕ} {p p' : Fin L → ℝ} {w w' : ℝ}
    (hd : PWDomain p w) (hd' : PWDomain p' w') (h : budgetSet p w = budgetSet p' w') :
    p' = (w' / w) • p := by
  funext l
  have h1 : Pi.single l (w / p l) ∈ budgetSet p' w' := h ▸ vertex_mem_budgetSet hd l
  have h2 : Pi.single l (w' / p' l) ∈ budgetSet p w := h ▸ vertex_mem_budgetSet hd' l
  have b1 := h1.2
  have b2 := h2.2
  rw [dotProduct_single] at b1 b2
  have hp := hd.1 l
  have hp' := hd'.1 l
  have hw := hd.2
  have hw' := hd'.2
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', div_le_iff₀ hp] at b1
  rw [mul_div_assoc', div_le_iff₀ hp'] at b2
  field_simp
  linarith

/-- **Section 2.E** (MWG, p. 24). Under homogeneity of degree zero, demand depends only on the
budget set: `B_{p,w} = B_{p',w'}` implies `x(p, w) = x(p', w')`. Hence `(𝓑^W, x(·))` is a
choice structure. -/
theorem demand_depends_only_on_budget {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p p' : Fin L → ℝ} {w w' : ℝ} (hd : PWDomain p w) (hd' : PWDomain p' w')
    (h : budgetSet p w = budgetSet p' w') : x p w = x p' w' := by
  have hp := budgetSet_eq_imp_proportional hd hd' h
  have ha : 0 < w' / w := div_pos hd'.2 hd.2
  have hw : w' = (w' / w) * w := by field_simp [hd.2.ne']
  calc x p w = x ((w' / w) • p) ((w' / w) * w) := (hx p w _ hd ha).symm
    _ = x p' w' := by rw [← hp, ← hw]

/-- **Section 2.E** (MWG, p. 24). The family of Walrasian budget sets
`𝓑^W = {B_{p,w} : p ≫ 0, w > 0}`. -/
def walrasianBudgetFamily (L : ℕ) : Set (Set (Fin L → ℝ)) :=
  {B | ∃ p w, PWDomain p w ∧ B = budgetSet p w}

/-- With at least one good, every Walrasian budget set is infinite. -/
theorem budgetSet_infinite {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    (budgetSet p w).Infinite := by
  have hpos : 0 < w / p l := div_pos hd.2 (hd.1 l)
  let f : ℕ → Fin L → ℝ := fun n => Pi.single l ((1 / ((n : ℝ) + 1)) * (w / p l))
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrFun hab l
    simp only [f, Pi.single_eq_same] at this
    have h2 := mul_right_cancel₀ hpos.ne' this
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    field_simp at h2
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have hmem : ∀ n, f n ∈ budgetSet p w := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = l
      · subst hk
        simpa [f] using mul_nonneg ht0 hpos.le
      · simp [f, hk]
    · simp only [f]
      rw [dotProduct_single]
      have : p l * (1 / ((n : ℝ) + 1) * (w / p l)) = 1 / ((n : ℝ) + 1) * w := by
        field_simp [(hd.1 l).ne']
      rw [this]
      nlinarith [hd.2]
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- **Section 2.E** (MWG, p. 24). With at least one good, `𝓑^W` contains no finite set; in
particular no two- or three-element subset of `X` is a Walrasian budget set. -/
theorem finite_not_mem_walrasianBudgetFamily {L : ℕ} (l : Fin L) {B : Set (Fin L → ℝ)}
    (hB : B.Finite) : B ∉ walrasianBudgetFamily L := by
  rintro ⟨p, w, hd, rfl⟩
  exact budgetSet_infinite hd l hB

/-- **Section 2.E** (MWG, p. 24). Normalisation `p_ℓ = 1`: under homogeneity of degree zero,
`x(p, w) = x(p/p_ℓ, w/p_ℓ)`. -/
theorem normalize_price {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) :
    x ((p l)⁻¹ • p) (w / p l) = x p w ∧ ((p l)⁻¹ • p) l = 1 := by
  have hp := hd.1 l
  refine ⟨?_, by simp [hp.ne']⟩
  rw [div_eq_inv_mul]
  exact hx p w _ hd (inv_pos.mpr hp)

/-- **Section 2.E** (MWG, p. 24). Normalisation `w = 1`: `x(p, w) = x(p/w, 1)`. -/
theorem normalize_wealth {L : ℕ} {x : DemandFunction L} (hx : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) : x (w⁻¹ • p) 1 = x p w := by
  have := hx p w w⁻¹ hd (inv_pos.mpr hd.2)
  rwa [inv_mul_cancel₀ hd.2.ne'] at this

/-! ### Derivative notation -/

/-- **Section 2.E** (MWG, p. 26). The price effect `∂x_ℓ/∂p_k` read off a derivative `D` of
`(p, w) ↦ x(p, w)`. -/
def priceEffect {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (l k : Fin L) : ℝ :=
  D (Pi.single k 1, 0) l

/-- **Section 2.E** (MWG, p. 24). The wealth effect `∂x_ℓ/∂w` read off a derivative `D`. -/
def wealthEffect {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (l : Fin L) : ℝ :=
  D (0, 1) l

/-- **Section 2.E** (MWG, p. 26). The matrix `D_p x(p, w)` of price effects. -/
def priceJacobian {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun l k => priceEffect D l k

/-- **Section 2.E** (MWG, p. 25). The vector `D_w x(p, w)` of wealth effects. -/
def wealthJacobian {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) : Fin L → ℝ :=
  fun l => wealthEffect D l

/-- A direction `(v, c)` decomposes along the coordinate directions. -/
theorem prod_eq_sum_single {L : ℕ} (v : Fin L → ℝ) (c : ℝ) :
    ((v, c) : (Fin L → ℝ) × ℝ) =
      ∑ k, v k • ((Pi.single k 1, 0) : (Fin L → ℝ) × ℝ) + c • ((0, 1) : (Fin L → ℝ) × ℝ) := by
  ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero, add_zero]
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  · simp [Prod.snd_sum]

/-- The derivative in direction `(v, c)` is `D_p x · v + c · D_w x`, componentwise
`∑_k (∂x_ℓ/∂p_k) v_k + (∂x_ℓ/∂w) c`. -/
theorem deriv_apply_eq {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (v : Fin L → ℝ)
    (c : ℝ) (l : Fin L) :
    D (v, c) l = ∑ k, priceEffect D l k * v k + wealthEffect D l * c := by
  rw [prod_eq_sum_single v c, map_add, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    priceEffect, wealthEffect]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ring

/-- Matrix form: `D(v, c) = D_p x · v + c · D_w x`. -/
theorem deriv_apply_eq_mulVec {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (v : Fin L → ℝ) (c : ℝ) : D (v, c) = Matrix.mulVec (priceJacobian D) v + c • wealthJacobian D
 := by
  funext l
  rw [deriv_apply_eq]
  simp [Matrix.mulVec, dotProduct, priceJacobian, wealthJacobian, mul_comm]

/-! ### Comparative statics vocabulary -/

/-- **Section 2.E** (MWG, p. 24). The Engel function `w ↦ x(p̄, w)` at fixed prices. -/
def engelFunction {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) : ℝ → Fin L → ℝ :=
  fun w => x p w

/-- **Section 2.E** (MWG, p. 24). The wealth expansion path `E_p̄ = {x(p̄, w) : w > 0}`. -/
def wealthExpansionPath {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {y | ∃ w, 0 < w ∧ y = x p w}

/-- **Section 2.E** (MWG, p. 25). Good `ℓ` is normal at `(p, w)`: `∂x_ℓ/∂w ≥ 0`. -/
def NormalAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  0 ≤ wealthEffect (fderiv ℝ (Function.uncurry x) (p, w)) l

/-- **Section 2.E** (MWG, p. 25). Good `ℓ` is inferior at `(p, w)`: `∂x_ℓ/∂w < 0`. -/
def InferiorAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  wealthEffect (fderiv ℝ (Function.uncurry x) (p, w)) l < 0

/-- **Section 2.E** (MWG, p. 25). Demand is normal: every good is normal at every `(p, w)`. -/
def NormalDemand {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w, PWDomain p w → ∀ l, NormalAt x p w l

/-- **Section 2.E** (MWG, p. 26). Good `ℓ` is a Giffen good at `(p, w)`: `∂x_ℓ/∂p_ℓ > 0`. -/
def GiffenAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ) (l : Fin L) : Prop :=
  0 < priceEffect (fderiv ℝ (Function.uncurry x) (p, w)) l l

/-- A good is inferior exactly when it is not normal. -/
theorem inferiorAt_iff_not_normalAt {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ)
    (l : Fin L) : InferiorAt x p w l ↔ ¬ NormalAt x p w l := not_le.symm

/-- Reading the effects off a known derivative. -/
theorem priceEffect_fderiv {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    fderiv ℝ (Function.uncurry x) (p, w) = D := hD.fderiv

/-! ### Exercises -/

/-- **Exercise 2.E.1** (MWG, p. 23). The three-good demand function
`x₁ = p₂/(p₁+p₂+p₃) · w/p₁`, `x₂ = p₃/(p₁+p₂+p₃) · w/p₂`,
`x₃ = βp₁/(p₁+p₂+p₃) · w/p₃` (goods indexed `0, 1, 2`). -/
noncomputable def demand_2_E_1 (β : ℝ) : DemandFunction 3 := fun p w =>
  ![p 1 / (p 0 + p 1 + p 2) * (w / p 0), p 2 / (p 0 + p 1 + p 2) * (w / p 1),
    β * p 0 / (p 0 + p 1 + p 2) * (w / p 2)]

/-- **Exercise 2.E.1** (MWG, p. 23). The demand is homogeneous of degree zero for every `β`
(in particular for `β = 1` and for `β ∈ (0, 1)`). -/
theorem exercise_2_E_1_homogeneous (β : ℝ) : HomogeneousZero (demand_2_E_1 β) := by
  intro p w α hd ha
  have h0 := (hd.1 0).ne'
  have h1 := (hd.1 1).ne'
  have h2 := (hd.1 2).ne'
  have hP : p 0 + p 1 + p 2 ≠ 0 := by have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
  have hα := ha.ne'
  funext l
  fin_cases l <;> simp [demand_2_E_1] <;> field_simp

/-- Expenditure on the Exercise 2.E.1 demand: `p·x = w(p₂ + p₃ + βp₁)/(p₁+p₂+p₃)`. -/
theorem demand_2_E_1_expenditure (β : ℝ) {p : Fin 3 → ℝ} {w : ℝ} (hd : PWDomain p w) :
    p ⬝ᵥ demand_2_E_1 β p w = w * (p 1 + p 2 + β * p 0) / (p 0 + p 1 + p 2) := by
  have h0 := (hd.1 0).ne'
  have h1 := (hd.1 1).ne'
  have h2 := (hd.1 2).ne'
  have hP : p 0 + p 1 + p 2 ≠ 0 := by have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
  simp [dotProduct, Fin.sum_univ_three, demand_2_E_1]
  field_simp

/-- **Exercise 2.E.1** (MWG, p. 23). The demand satisfies Walras' law if and only if `β = 1`;
so it does for `β = 1` and does not for any `β ∈ (0, 1)`. -/
theorem exercise_2_E_1_walras_iff (β : ℝ) : WalrasLaw (demand_2_E_1 β) ↔ β = 1 := by
  constructor
  · intro h
    have hd : PWDomain (fun _ : Fin 3 => (1 : ℝ)) 1 := ⟨fun _ => one_pos, one_pos⟩
    have := h _ _ hd
    rw [demand_2_E_1_expenditure β hd] at this
    norm_num at this
    linarith
  · rintro rfl p w hd
    rw [demand_2_E_1_expenditure 1 hd]
    have hP : p 0 + p 1 + p 2 ≠ 0 := by
      have := hd.1 0; have := hd.1 1; have := hd.1 2; positivity
    field_simp
    ring

/-- **Exercise 2.E.7** (MWG, p. 37). In a two-good economy, Walras' law and
`x₁(p, w) = αw/p₁` force `x₂(p, w) = (1 - α)w/p₂`, and the demand is homogeneous of degree
zero. -/
theorem exercise_2_E_7 {x : DemandFunction 2} {α : ℝ} (hW : WalrasLaw x)
    (h1 : ∀ p w, PWDomain p w → x p w 0 = α * w / p 0) :
    (∀ p w, PWDomain p w → x p w 1 = (1 - α) * w / p 1) ∧ HomogeneousZero x := by
  have h2 : ∀ p w, PWDomain p w → x p w 1 = (1 - α) * w / p 1 := by
    intro p w hd
    have hw := hW p w hd
    simp only [dotProduct, Fin.sum_univ_two] at hw
    rw [h1 p w hd] at hw
    have hp0 := (hd.1 0).ne'
    have hp1 := (hd.1 1).ne'
    field_simp
    field_simp at hw
    linarith
  refine ⟨h2, fun p w a hd ha => ?_⟩
  have hd' := pwDomain_smul hd ha
  funext l
  fin_cases l
  · simp only [Fin.zero_eta]
    rw [h1 _ _ hd', h1 _ _ hd]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne', (hd.1 0).ne']
  · simp only [Fin.mk_one]
    rw [h2 _ _ hd', h2 _ _ hd]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne', (hd.1 1).ne']

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*}

/-- The complete collection of nonempty menus. -/
def FullMenus (X : Type*) : Set (Set X) := {A | A.Nonempty}

/-- A choice rule returns a set of acceptable alternatives from each menu. -/
abbrev ChoiceRule (X : Type*) := Set X → Set X

/-- Feasibility on an explicitly specified menu domain. -/
def FeasibleOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, c A ⊆ A

/-- Feasibility for the full-domain extension, including the empty menu. -/
def Feasible (c : ChoiceRule X) : Prop := ∀ A, c A ⊆ A

/-- **Definition 1.1a.** Choice is nonempty on every finite nonempty menu. -/
def FiniteNonempty (c : ChoiceRule X) : Prop :=
  ∀ A, A.Finite → A.Nonempty → (c A).Nonempty

/-- **Definition 1.1b.** Coherence with an explicit admissible-menu domain. -/
def CoherentOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, ∀ B ∈ menus, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B,
    x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1b.** Full-domain choice coherence. -/
def Coherent (c : ChoiceRule X) : Prop :=
  ∀ A B, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1c.** Every pair of alternatives can be compared. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- **Definition 1.1d.** The preference relation is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- Complete and transitive weak preference; indifference is allowed. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Equation (1.2): all alternatives at least as good as every menu member. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Equation (1.3): preference induced by a real-valued utility function. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- Equation (1.1): the full set of utility-maximizing alternatives. -/
def UtilityChoice (u : X → ℝ) : ChoiceRule X := PrefChoice (UtilityPref u)

/-- A numerical function represents preference, with the book's orientation. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Preference revealed by choice from pairs, including singleton pairs. -/
def Revealed (c : ChoiceRule X) (x y : X) : Prop := x ∈ c {x, y}

/-- Strict preference derived from weak preference. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference derived from weak preference. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- **Definition 1.6**, p. 7: the alternatives no better than `x`. -/
def NoBetterThan (r : X → X → Prop) (x : X) : Set X := {y | r x y}

/-- Complete preferences are reflexive. -/
theorem complete_refl {r : X → X → Prop} (hc : Complete r) (x : X) : r x x :=
  (hc x x).elim id id

/-- Choice generated by a preference relation is feasible. -/
theorem prefChoice_feasible (r : X → X → Prop) : Feasible (PrefChoice r) :=
  fun _ _ h => h.1

/-- A feasible full-domain choice selects nothing from the empty menu. -/
theorem feasible_empty {c : ChoiceRule X} (hc : Feasible c) : c ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hc ∅ hx

/-- Equal numerical representations give identical maximizing sets. -/
theorem represents_choice {u : X → ℝ} {r : X → X → Prop} (hu : Represents u r) :
    PrefChoice r = UtilityChoice u := by
  ext A x
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hx, fun y hy => (hu x y).mp (hr y hy)⟩
  · rintro ⟨hx, hu'⟩
    exact ⟨hx, fun y hy => (hu x y).mpr (hu' y hy)⟩

/-- The full-domain coherence condition is exactly coherence on nonempty menus. -/
theorem coherent_iff_on_full {c : ChoiceRule X} :
    Coherent c ↔ CoherentOn (FullMenus X) c := by
  constructor
  · intro h A _ B _ x hx y hy
    exact h A B x hx y hy
  · intro h A B x hx y hy
    exact h A ⟨x, hx.1⟩ B ⟨x, hx.2⟩ x hx y hy

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean`.

# Classical demand theory: the shared foundation

MWG, Sections 3.B-3.D, pp. 40-57. This module fixes the objects used throughout Chapter 3.

* The commodity space is `Fin L → ℝ` with the consumption set `X` a subset of it; the
  default consumption set is MWG Chapter 2's `nonnegOrthant L` (`ℝ^L_+`).
* A preference relation is a relation `r : (Fin L → ℝ) → (Fin L → ℝ) → Prop` (`r x y` reads
  `x ≿ y`). Every property is stated *on a consumption set* `X`, i.e. quantified over the
  bundles in `X` only, so one relation can be studied on `ℝ^L_+` or on the quasilinear domain
  `(-∞, ∞) × ℝ^{L-1}_+` (Definition 3.B.7). Strict preference and indifference are Kreps
  Chapter 2's `Strict` and `Indifferent` (they are the derived relations of MWG Chapter 1).
* Definitions 3.B.1-3.B.7 and 3.C.1: rationality, monotonicity, strong monotonicity, local
  nonsatiation (with the book's Euclidean distance, footnote 3), contour and indifference
  sets, convexity, strict convexity, homotheticity, quasilinearity and continuity.
* Section 3.D: the utility maximization problem on a consumption set, the Walrasian demand
  correspondence `x(p, w)` (from a utility or directly from a preference), and the indirect
  utility function `v(p, w) = sup {u(x) : x ∈ B_{p,w}}`.

Representation of a preference by a utility on a consumption set is `RepresentsOn`.
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference

variable {L : ℕ}

/-- **Footnote 3** (MWG, p. 42). The Euclidean distance `‖x - y‖ = (∑ (x_l - y_l)^2)^{1/2}`
between two commodity bundles. -/
noncomputable def euclidDist (x y : Fin L → ℝ) : ℝ := Real.sqrt (∑ l, (x l - y l) ^ 2)

/-- The Euclidean distance is nonnegative. -/
theorem euclidDist_nonneg (x y : Fin L → ℝ) : 0 ≤ euclidDist x y := Real.sqrt_nonneg _

/-- The Euclidean distance is symmetric. -/
theorem euclidDist_comm (x y : Fin L → ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Each coordinate difference is bounded by the Euclidean distance. -/
theorem abs_sub_le_euclidDist (x y : Fin L → ℝ) (l : Fin L) : |x l - y l| ≤ euclidDist x y := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun l => (x l - y l) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ l)

/-- The sup-norm distance of Mathlib's `Fin L → ℝ` is at most the Euclidean distance. -/
theorem dist_le_euclidDist (x y : Fin L → ℝ) : dist x y ≤ euclidDist x y := by
  rw [dist_pi_le_iff (euclidDist_nonneg x y)]
  intro l
  rw [Real.dist_eq]
  exact abs_sub_le_euclidDist x y l

/-- The Euclidean distance is at most `√L` times the sup-norm distance. -/
theorem euclidDist_le_sqrt_mul_dist (x y : Fin L → ℝ) :
    euclidDist x y ≤ Real.sqrt L * dist x y := by
  unfold euclidDist
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg L)]
  apply Real.sqrt_le_sqrt
  have h : ∀ l, (x l - y l) ^ 2 ≤ dist x y ^ 2 := by
    intro l
    rw [← sq_abs]
    have := dist_le_pi_dist x y l
    rw [Real.dist_eq] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∑ l, (x l - y l) ^ 2 ≤ ∑ _l : Fin L, dist x y ^ 2 := Finset.sum_le_sum fun l _ => h l
    _ = L * dist x y ^ 2 := by simp

/-- Translating a bundle by `c` in every coordinate moves it Euclidean distance `√L |c|`. -/
theorem euclidDist_add_const (x : Fin L → ℝ) (c : ℝ) :
    euclidDist (x + fun _ => c) x = Real.sqrt L * |c| := by
  unfold euclidDist
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg L)]
  congr 1
  simp

/-- A finite family of positive numbers has a common positive lower bound. -/
theorem exists_pos_le_of_pos (f : Fin L → ℝ) (hf : ∀ l, 0 < f l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l, ε ≤ f l := by
  classical
  refine ⟨(insert 1 (Finset.univ.image f)).min' (Finset.insert_nonempty _ _), ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
      exact hf l
  · intro l
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
      (Finset.mem_univ l)))

/-- **Definition 3.B.1** (MWG, p. 42). A preference relation is rational on the consumption set
`X` if it is complete and transitive on `X`. -/
def RationalOn (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z)

/-- The restriction of a relation on commodity vectors to the bundles of `X`. -/
def restrictPref (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    X → X → Prop := fun a b => r a.1 b.1

/-- A utility function `u` represents `r` on `X`: `x ≿ y ⟺ u(x) ≥ u(y)` for `x, y ∈ X`
(MWG, Definition 1.B.2, used on the consumption set throughout Chapter 3). -/
def RepresentsOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, r x y ↔ u y ≤ u x

/-- The preference relation represented by a utility function: `x ≿ y ⟺ u(x) ≥ u(y)`. -/
def utilityPref (u : (Fin L → ℝ) → ℝ) (x y : Fin L → ℝ) : Prop := u y ≤ u x

/-- **Definition 3.B.2** (MWG, p. 42). `≿` is monotone on `X` if `x ∈ X` and `y ≫ x` imply
`y ≻ x`. (The book also assumes free disposal of `X`; the definition asks for `y ∈ X`.) -/
def PrefMonotone (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ l, x l < y l) → Strict r y x

/-- **Definition 3.B.2** (MWG, p. 42). `≿` is strongly monotone on `X` if `y ≥ x` and `y ≠ x`
imply `y ≻ x`. -/
def PrefStronglyMonotone (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≤ y → y ≠ x → Strict r y x

/-- **Definition 3.B.3** (MWG, p. 42). `≿` is locally nonsatiated on `X` if for every `x ∈ X`
and `ε > 0` there is `y ∈ X` with `‖y - x‖ ≤ ε` (Euclidean distance) and `y ≻ x`. -/
def LocallyNonsatiated (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, euclidDist y x ≤ ε ∧ Strict r y x

/-- **Section 3.B** (MWG, p. 43). The upper contour set `{y ∈ X : y ≿ x}`. -/
def upperContour (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ r y x}

/-- **Section 3.B** (MWG, p. 43). The lower contour set `{y ∈ X : x ≿ y}`. -/
def lowerContour (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ r x y}

/-- **Section 3.B** (MWG, p. 43). The indifference set `{y ∈ X : y ∼ x}`. -/
def indifferenceSet (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop)
    (x : Fin L → ℝ) : Set (Fin L → ℝ) := {y | y ∈ X ∧ Indifferent r y x}

/-- **Definition 3.B.4** (MWG, p. 44). `≿` is convex on `X` if every upper contour set
`{y ∈ X : y ≿ x}`, `x ∈ X`, is convex. -/
def PrefConvex (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, Convex ℝ (upperContour X r x)

/-- **Definition 3.B.5** (MWG, p. 44). `≿` is strictly convex on `X` if `y ≿ x`, `z ≿ x` and
`y ≠ z` imply `αy + (1 - α)z ≻ x` for all `α ∈ (0, 1)`. -/
def PrefStrictlyConvex (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → y ≠ z → ∀ α : ℝ, 0 < α → α < 1 →
    Strict r (α • y + (1 - α) • z) x

/-- **Definition 3.B.6** (MWG, p. 45). `≿` is homothetic on `X` if `x ∼ y` implies
`αx ∼ αy` for every `α ≥ 0`. (The book defines homotheticity for monotone `≿` on `ℝ^L_+`;
monotonicity is a separate hypothesis wherever it is used.) -/
def Homothetic (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Indifferent r x y → ∀ α : ℝ, 0 ≤ α → Indifferent r (α • x) (α • y)

/-- **Definition 3.B.7** (MWG, p. 45). The quasilinear consumption set
`(-∞, ∞) × ℝ^{L-1}_+` with numeraire commodity `k`: every other coordinate is nonnegative
(footnote 5 allows any commodity as numeraire; the book's case is `k = 1`). -/
def quasilinearDomain (k : Fin L) : Set (Fin L → ℝ) := {x | ∀ l, l ≠ k → 0 ≤ x l}

/-- The unit vector `e_k`. -/
def unitVec (k : Fin L) : Fin L → ℝ := Pi.single k 1

/-- **Definition 3.B.7** (MWG, p. 45). `≿` on `(-∞, ∞) × ℝ^{L-1}_+` is quasilinear with
respect to commodity `k`: (i) `x ∼ y` implies `x + αe_k ∼ y + αe_k` for all `α ∈ ℝ`, and
(ii) good `k` is desirable, `x + αe_k ≻ x` for all `x` and `α > 0`. -/
def QuasilinearWrt (k : Fin L) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  (∀ x ∈ quasilinearDomain k, ∀ y ∈ quasilinearDomain k, Indifferent r x y →
      ∀ α : ℝ, Indifferent r (x + α • unitVec k) (y + α • unitVec k)) ∧
    ∀ x ∈ quasilinearDomain k, ∀ α : ℝ, 0 < α → Strict r (x + α • unitVec k) x

/-- **Definition 3.C.1** (MWG, p. 46). `≿` is continuous on `X` if it is preserved under
limits: whenever `xⁿ ≿ yⁿ` for all `n` with `xⁿ → x`, `yⁿ → y` (all in `X`), `x ≿ y`. -/
def PrefContinuous (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : Prop :=
  ∀ (xs ys : ℕ → Fin L → ℝ) (x y : Fin L → ℝ), (∀ n, xs n ∈ X) → (∀ n, ys n ∈ X) →
    x ∈ X → y ∈ X → (∀ n, r (xs n) (ys n)) →
    Filter.Tendsto xs Filter.atTop (nhds x) → Filter.Tendsto ys Filter.atTop (nhds y) → r x y

/-- **Section 3.D** (MWG, p. 50). The solution set of the utility maximization problem on the
consumption set `X`: `max u(x)` subject to `x ∈ X`, `p·x ≤ w`. -/
def walrasianDemandOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (w : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ budgetSetOn X p w ∧ ∀ y ∈ budgetSetOn X p w, u y ≤ u x}

/-- **Section 3.D** (MWG, p. 51). The Walrasian demand correspondence `x(p, w)`: the solution
set of the UMP `max_{x ≥ 0} u(x)` subject to `p·x ≤ w`. -/
def walrasianDemand (u : (Fin L → ℝ) → ℝ) : DemandCorrespondence L :=
  fun p w => walrasianDemandOn (nonnegOrthant L) u p w

/-- **Section 3.D** (MWG, p. 51). The Walrasian demand correspondence of a preference
relation: the `≿`-best elements of `B_{p,w}`. -/
def walrasianDemandPref (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) : DemandCorrespondence L :=
  fun p w => {x | x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, r x y}

/-- **Section 3.D** (MWG, p. 56). The value function of the UMP on `X`,
`sup {u(x) : x ∈ X, p·x ≤ w}`; it equals `u(x*)` at every solution `x*`. -/
noncomputable def indirectUtilityOn (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (p : Fin L → ℝ) (w : ℝ) : ℝ := sSup (u '' budgetSetOn X p w)

/-- **Section 3.D** (MWG, p. 56). The indirect utility function `v(p, w)`. -/
noncomputable def indirectUtility (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) : ℝ :=
  indirectUtilityOn (nonnegOrthant L) u p w

/-- Membership in the Walrasian demand correspondence, unfolded. -/
theorem mem_walrasianDemand_iff (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ)
    (x : Fin L → ℝ) :
    x ∈ walrasianDemand u p w ↔ x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, u y ≤ u x :=
  Iff.rfl

/-- The demand of a utility function is the demand of the preference it induces. -/
theorem walrasianDemand_eq_pref (u : (Fin L → ℝ) → ℝ) :
    walrasianDemand u = walrasianDemandPref (utilityPref u) := rfl

/-- If `u` represents `≿` on `ℝ^L_+`, the utility and preference demands coincide. -/
theorem walrasianDemand_eq_pref_of_represents {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (p : Fin L → ℝ) (w : ℝ) : walrasianDemand u p w = walrasianDemandPref r p w := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (hu x hx.1 y hy.1).mpr (hmax y hy)⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (hu x hx.1 y hy.1).mp (hmax y hy)⟩

/-- The indirect utility equals the utility of any demanded bundle. -/
theorem indirectUtilityOn_eq_of_mem {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemandOn X u p w) :
    indirectUtilityOn X u p w = u x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hx.2 y hy

/-- **Section 3.D** (MWG, p. 56). `v(p, w) = u(x*)` for any `x* ∈ x(p, w)`. -/
theorem indirectUtility_eq_of_mem {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} {w : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) : indirectUtility u p w = u x :=
  indirectUtilityOn_eq_of_mem hx

/-- Rationality on `X` is Kreps's rationality of the restricted relation. -/
theorem rationalOn_iff_rational (X : Set (Fin L → ℝ))
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    RationalOn X r ↔ Rational (restrictPref X r) := by
  constructor
  · rintro ⟨hc, ht⟩
    exact ⟨fun a b => hc a.1 a.2 b.1 b.2, fun a b c => ht a.1 a.2 b.1 b.2 c.1 c.2⟩
  · rintro ⟨hc, ht⟩
    exact ⟨fun x hx y hy => hc ⟨x, hx⟩ ⟨y, hy⟩,
      fun x hx y hy z hz => ht ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩⟩

/-- Representation on `X` is Kreps's representation of the restricted relation. -/
theorem representsOn_iff_represents (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    RepresentsOn X u r ↔ Represents (fun a : X => u a.1) (restrictPref X r) := by
  constructor
  · intro h a b
    exact h a.1 a.2 b.1 b.2
  · intro h x hx y hy
    exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- A relation represented by a utility on `X` is rational on `X`. -/
theorem RepresentsOn.rationalOn {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) : RationalOn X r := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy z hz hxy hyz => ?_⟩
  · rcases le_total (u y) (u x) with h | h
    · exact Or.inl ((hu x hx y hy).mpr h)
    · exact Or.inr ((hu y hy x hx).mpr h)
  · exact (hu x hx z hz).mpr (((hu y hy z hz).mp hyz).trans ((hu x hx y hy).mp hxy))

/-- Strict preference through a representation: `x ≻ y ⟺ u(x) > u(y)`. -/
theorem RepresentsOn.strict_iff {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {x y : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) : Strict r x y ↔ u y < u x := by
  rw [Strict, hu x hx y hy, hu y hy x hx, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Indifference through a representation: `x ∼ y ⟺ u(x) = u(y)`. -/
theorem RepresentsOn.indifferent_iff {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {x y : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) : Indifferent r x y ↔ u x = u y := by
  rw [Indifferent, hu x hx y hy, hu y hy x hx]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A utility function represents the preference it induces, on every consumption set. -/
theorem representsOn_utilityPref (X : Set (Fin L → ℝ)) (u : (Fin L → ℝ) → ℝ) :
    RepresentsOn X u (utilityPref u) := fun _ _ _ _ => Iff.rfl

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean`.

# Matrix notation for derivatives

MWG, Mathematical Appendix, Section M.A, pp. 926–927.

Vectors of `ℝ^N` are columns (`Fin N → ℝ`); the inner product is `x·y = ∑ xₙyₙ = xᵀy`, and
`x·A` means `xᵀA`. For a differentiable `f : ℝ^N → ℝ^M` the derivative at `x` is a continuous
linear map `f'`; its matrix `Df(x)` has `mn` entry `∂fₘ/∂xₙ` (`jacobian`). For `M = 1` the
gradient is `∇f(x) = [Df(x)]ᵀ`. Partial derivative matrices `D_x f(x, y)` restrict the
derivative to the `x`-variables. The Hessian is the derivative matrix of the gradient.

Proved: the chain rule (M.A.1) in matrix form, and the product rules (M.A.2)–(M.A.5), including
that (M.A.4) is a special case of (M.A.5) and that `g(x) Dh(x)` has rank at most one.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Section M.A** (MWG, p. 926). The inner product is `x·y = xᵀy`, the single entry of the
`1 × 1` matrix `xᵀ y`. -/
theorem dotProduct_eq_transpose_mul {N : ℕ} (x y : Fin N → ℝ) :
    x ⬝ᵥ y =
      (Matrix.transpose (Matrix.replicateCol Unit x) * Matrix.replicateCol Unit y) () () := by
  simp [Matrix.mul_apply, dotProduct]

/-- **Section M.A** (MWG, p. 926). `x·A` is `xᵀA`. -/
theorem vecMul_eq_transpose_mul {N M : ℕ} (x : Fin N → ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix.vecMul x A = fun m => (Matrix.transpose (Matrix.replicateCol Unit x) * A) () m := by
  funext m
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **Section M.A** (MWG, p. 926). The derivative matrix `Df(x)` of a linear map `f'`: the
`mn` entry is `∂fₘ/∂xₙ = f'(eₙ)ₘ`. -/
def jacobian {N M : ℕ} (f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun m n => f' (Pi.single n 1) m

/-- The derivative acts on a direction by multiplication with its matrix:
`f'(v) = Df(x) v`. -/
theorem jacobian_mulVec {N M : ℕ} (f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)) (v : Fin N → ℝ) :
    Matrix.mulVec (jacobian f') v = f' v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  funext m
  simp only [map_sum, Finset.sum_apply, jacobian, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : Pi.single n (v n) = v n • (Pi.single n (1 : ℝ) : Fin N → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Section M.A** (MWG, pp. 926–927). The gradient `∇f(x) ∈ ℝ^N` of a real-valued function,
the vector of partial derivatives `∂f/∂xₙ = f'(eₙ)`. -/
def gradientVec {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) : Fin N → ℝ := fun n => f' (Pi.single n 1)

/-- **Section M.A** (MWG, p. 927). For `M = 1`, `∇f(x) = [Df(x)]ᵀ`: the `1 × N` derivative
matrix of `x ↦ (f x)` is the transpose of the gradient column. -/
theorem gradient_eq_transpose_jacobian {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) :
    Matrix.replicateCol (Fin 1) (gradientVec f') =
      Matrix.transpose (jacobian (ContinuousLinearMap.pi fun _ : Fin 1 => f')) := by
  ext n u
  simp [gradientVec, jacobian]

/-- The gradient represents the derivative: `f'(v) = ∇f(x)·v`. -/
theorem fderiv_apply_eq_gradient_dot {N : ℕ} (f' : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    f' v = gradientVec f' ⬝ᵥ v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  simp only [map_sum, gradientVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : Pi.single n (v n) = v n • (Pi.single n (1 : ℝ) : Fin N → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- **Section M.A** (MWG, p. 927). For `f : ℝ^{N+K} → ℝ^M`, the partial derivative matrix
`D_x f(x, y)`: the `M × N` matrix of `∂fₘ/∂xₙ`. -/
def partialJacobianFst {N K M : ℕ} (f' : ((Fin N → ℝ) × (Fin K → ℝ)) →L[ℝ] (Fin M → ℝ)) :
    Matrix (Fin M) (Fin N) ℝ :=
  jacobian (f'.comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin K → ℝ)))

/-- `D_x f(x, y)` has `mn` entry `∂fₘ(x, y)/∂xₙ`: the derivative in direction `(eₙ, 0)`. -/
theorem partialJacobianFst_apply {N K M : ℕ}
    (f' : ((Fin N → ℝ) × (Fin K → ℝ)) →L[ℝ] (Fin M → ℝ)) (m : Fin M) (n : Fin N) :
    partialJacobianFst f' m n = f' (Pi.single n 1, 0) m := rfl

/-- **Section M.A** (MWG, p. 927). The Hessian `D²f(x) = D[∇f(x)]`: the derivative matrix of the
gradient map `y ↦ ∇f(y)`. -/
noncomputable def hessianMatrix {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  jacobian (fderiv ℝ (fun y => gradientVec (fderiv ℝ f y)) x)

/-- **Equation (M.A.1)** (MWG, p. 927), the chain rule: if `g : ℝ^S → ℝ^N` is differentiable at
`x` and `f : ℝ^N → ℝ^M` at `g(x)`, then `f ∘ g` is differentiable at `x` and
`D_x f(g(x)) = Df(g(x)) Dg(x)`. -/
theorem equation_M_A_1 {S N M : ℕ} {g : (Fin S → ℝ) → (Fin N → ℝ)}
    {f : (Fin N → ℝ) → (Fin M → ℝ)} {x : Fin S → ℝ} {g' : (Fin S → ℝ) →L[ℝ] (Fin N → ℝ)}
    {f' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)} (hg : HasFDerivAt g g' x) (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (f ∘ g) (f'.comp g') x ∧ jacobian (f'.comp g') = jacobian f' * jacobian g' := by
  refine ⟨hf.comp x hg, ?_⟩
  ext m s
  rw [Matrix.mul_apply]
  have := congrFun (jacobian_mulVec f' (g' (Pi.single s 1))) m
  simp only [jacobian, Matrix.of_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    at this ⊢
  rw [← this]
  simp [Matrix.mulVec, dotProduct]

/-- **Equation (M.A.2)** (MWG, p. 927), the product rule for `f = g h` with `g, h : ℝ^N → ℝ`:
`Df(x) = g(x) Dh(x) + h(x) Dg(x)`, equivalently `∇f(x) = g(x)∇h(x) + h(x)∇g(x)`. -/
theorem equation_M_A_2 {N : ℕ} {g h : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    {g' h' : (Fin N → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => g y * h y) (g x • h' + h x • g') x ∧
      gradientVec (g x • h' + h x • g') = g x • gradientVec h' + h x • gradientVec g' := by
  refine ⟨hg.fun_mul hh, ?_⟩
  funext n
  simp [gradientVec]

/-- **Equation (M.A.3)** (MWG, p. 927), the product rule for the inner product `f = g·h` of
`g, h : ℝ^N → ℝ^M`: `Df(x) = g(x)·Dh(x) + h(x)·Dg(x)`, where `h(x)·Dg(x) = [h(x)]ᵀDg(x)`. -/
theorem equation_M_A_3 {N M : ℕ} {g h : (Fin N → ℝ) → (Fin M → ℝ)} {x : Fin N → ℝ}
    {g' h' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)} (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    ∃ f' : (Fin N → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => g y ⬝ᵥ h y) f' x ∧
      gradientVec f' = Matrix.vecMul (g x) (jacobian h') + Matrix.vecMul (h x) (jacobian g') := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun y => g y m * h y m)
        (g x m • (ContinuousLinearMap.proj m).comp h' +
          h x m • (ContinuousLinearMap.proj m).comp g') x := by
    intro m _
    exact (hasFDerivAt_pi'.mp hg m).fun_mul (hasFDerivAt_pi'.mp hh m)
  refine ⟨_, HasFDerivAt.fun_sum hterm, ?_⟩
  funext n
  simp [gradientVec, Matrix.vecMul, dotProduct, jacobian, Finset.sum_add_distrib]

/-- **Equation (M.A.5)** (MWG, p. 927), the product rule for `f = h g` with `h : ℝ^N → ℝ` and
`g : ℝ^N → ℝ^M`: `Df(x) = h(x) Dg(x) + g(x) Dh(x)`, where `g(x) Dh(x)` is the `M × N` outer
product. -/
theorem equation_M_A_5 {N M : ℕ} {h : (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → (Fin M → ℝ)}
    {x : Fin N → ℝ} {h' : (Fin N → ℝ) →L[ℝ] ℝ} {g' : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)}
    (hh : HasFDerivAt h h' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => h y • g y) (h x • g' + h'.smulRight (g x)) x ∧
      jacobian (h x • g' + h'.smulRight (g x)) =
        h x • jacobian g' + Matrix.vecMulVec (g x) (gradientVec h') := by
  refine ⟨hh.fun_smul hg, ?_⟩
  ext m n
  simp [jacobian, gradientVec, Matrix.vecMulVec, mul_comm]

/-- **Section M.A** (MWG, p. 927). The outer product `g(x) Dh(x)` has rank at most one. -/
theorem rank_vecMulVec_le_one {N M : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ) :
    Matrix.rank (Matrix.vecMulVec a b) ≤ 1 := by
  rw [Matrix.vecMulVec_eq (Fin 1)]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- **Equation (M.A.4)** (MWG, p. 927), the product rule for `f = α g` with `α : ℝ → ℝ` and
`g : ℝ → ℝ^M`: `Df(x) = α(x) Dg(x) + α'(x) g(x)`. It is the special case `N = 1` of (M.A.5). -/
theorem equation_M_A_4 {M : ℕ} {α : ℝ → ℝ} {g : ℝ → (Fin M → ℝ)} {x α' : ℝ}
    {g' : Fin M → ℝ} (hα : HasDerivAt α α' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => α y • g y) (α x • g' + α' • g x) x :=
  hα.smul hg

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean`.

# Duality: a mathematical introduction

MWG, Section 3.F, pp. 63-67. Half-spaces and hyperplanes, the support function
`μ_K(p) = inf {p·x : x ∈ K}` (Definition 3.F.1) and the duality theorem (Proposition 3.F.1).

* The book lets `μ_K(p) = -∞`. `supportFnE` is that extended-real function; `supportFn` is its
  real-valued version (Lean's `sInf` of an unbounded set is `0`), equal to `supportFnE` where
  `p·x` is bounded below on `K` (`supportFnE_eq_coe`, `supportFnE_eq_bot`).
* A closed convex set is the intersection of the half-spaces containing it, and for any `K`
  that intersection is the closed convex hull (`exercise_3_F_1`, `halfspace_inter_eq_closure`).
  A nonconvex closed set has a point outside it that cannot be separated (`exercise_3_F_2`).
* `μ_K` is homogeneous of degree one and concave (`supportFn_smul`, `supportFn_concaveOn`).
* The duality theorem. "Differentiable at `p̄`" for the extended-real `μ_K` means finite near
  `p̄` and differentiable there (`SupportDifferentiableAt`). For a nonempty closed **convex**
  `K`, a unique minimizer `x̄` at `p̄` exists iff `μ_K` is differentiable at `p̄`, and then
  `∇μ_K(p̄) = x̄` (`proposition_3_F_1`). The direction "differentiable ⇒ unique minimizer" holds
  for every nonempty closed `K` (`duality_unique_of_differentiable`), as does footnote 14. The
  converse is false for nonconvex closed sets, although the book states the theorem for all
  closed sets (`proposition_3_F_1_nonconvex_counterexample`; correction B1).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Filter Topology

variable {L : ℕ}

/-- **Section 3.F** (MWG, p. 64). The half-space `{x ∈ ℝ^L : p·x ≥ c}` with normal `p`. -/
def halfSpace (p : Fin L → ℝ) (c : ℝ) : Set (Fin L → ℝ) := {x | c ≤ p ⬝ᵥ x}

/-- **Section 3.F** (MWG, p. 64). The hyperplane `{x ∈ ℝ^L : p·x = c}`, the boundary of
`halfSpace p c`. -/
def hyperplane (p : Fin L → ℝ) (c : ℝ) : Set (Fin L → ℝ) := {x | p ⬝ᵥ x = c}

/-- **Section 3.F** (MWG, p. 64). The normal `p` is orthogonal to the hyperplane:
`p·x = p·x' = c` implies `p·(x - x') = 0`. -/
theorem hyperplane_normal {p x x' : Fin L → ℝ} {c : ℝ} (hx : x ∈ hyperplane p c)
    (hx' : x' ∈ hyperplane p c) : p ⬝ᵥ (x - x') = 0 := by
  simp only [hyperplane, Set.mem_ofPred_eq] at hx hx'
  rw [dotProduct_sub, hx, hx', sub_self]

/-- **Section 3.F** (MWG, p. 64). Half-spaces are convex. -/
theorem convex_halfSpace (p : Fin L → ℝ) (c : ℝ) : Convex ℝ (halfSpace p c) := by
  intro x hx y hy a b ha hb hab
  simp only [halfSpace, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- **Section 3.F** (MWG, p. 64). Hyperplanes are convex. -/
theorem convex_hyperplane (p : Fin L → ℝ) (c : ℝ) : Convex ℝ (hyperplane p c) := by
  intro x hx y hy a b _ _ hab
  simp only [hyperplane, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  rw [hx, hy, ← add_mul, hab, one_mul]

/-- **Section 3.F** (MWG, p. 64). Half-spaces are closed. -/
theorem isClosed_halfSpace (p : Fin L → ℝ) (c : ℝ) : IsClosed (halfSpace p c) :=
  isClosed_le continuous_const (by fun_prop)

/-- **Section 3.F** (MWG, p. 63). The intersection of two convex sets is convex. -/
theorem convex_inter_section_3_F {K K' : Set (Fin L → ℝ)} (hK : Convex ℝ K)
    (hK' : Convex ℝ K') : Convex ℝ (K ∩ K') := hK.inter hK'

/-- The continuous linear functional `q ↦ g·q`, whose gradient is `g`. -/
def dualityDotCLM (g : Fin L → ℝ) : (Fin L → ℝ) →L[ℝ] ℝ :=
  ∑ l, g l • ContinuousLinearMap.proj l

/-- `dualityDotCLM g q = g·q`. -/
theorem dualityDotCLM_apply (g q : Fin L → ℝ) : dualityDotCLM g q = g ⬝ᵥ q := by
  simp [dualityDotCLM, dotProduct]

/-- The gradient of `q ↦ g·q` is `g`. -/
theorem gradientVec_dualityDotCLM (g : Fin L → ℝ) : gradientVec (dualityDotCLM g) = g := by
  funext l
  simp [gradientVec, dualityDotCLM_apply, dotProduct, Pi.single_apply]

/-- A continuous linear functional is `q ↦ g·q` for its gradient `g`. -/
theorem dualityDotCLM_gradientVec (f : (Fin L → ℝ) →L[ℝ] ℝ) :
    dualityDotCLM (gradientVec f) = f := by
  ext q
  rw [dualityDotCLM_apply, ← fderiv_apply_eq_gradient_dot]

/-- `q ↦ g·q` determines `g`. -/
theorem dualityDotCLM_injective {g g' : Fin L → ℝ} (h : dualityDotCLM g = dualityDotCLM g') :
    g = g' := by
  rw [← gradientVec_dualityDotCLM g, h, gradientVec_dualityDotCLM]

/-- `q ↦ g·q` has derivative `q ↦ g·q`. -/
theorem duality_hasFDerivAt_dot_left (g p : Fin L → ℝ) :
    HasFDerivAt (fun q => q ⬝ᵥ g) (dualityDotCLM g) p := by
  have : (fun q => q ⬝ᵥ g) = dualityDotCLM g := by
    funext q
    rw [dualityDotCLM_apply, dotProduct_comm]
  rw [this]
  exact (dualityDotCLM g).hasFDerivAt

/-- The dot product is bounded by `L` times the product of the sup norms. -/
theorem duality_abs_dotProduct_le (a b : Fin L → ℝ) : |a ⬝ᵥ b| ≤ L * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L, ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := norm_le_pi_norm a i
        have h2 := norm_le_pi_norm b i
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = L * (‖a‖ * ‖b‖) := by simp

/-- A continuous linear functional on `ℝ^L` is `x ↦ p·x` for some `p`. -/
theorem duality_exists_dot_of_clm (f : (Fin L → ℝ) →L[ℝ] ℝ) : ∃ p : Fin L → ℝ, ∀ x, f x = p ⬝ᵥ x :=
  ⟨gradientVec f, fun x => fderiv_apply_eq_gradient_dot f x⟩

/-- **Section 3.F** (MWG, p. 64), the separating hyperplane theorem in the form used there:
for a closed convex `K` and `x̄ ∉ K` there are `p` and `c` with `p·x̄ < c ≤ p·x` on `K`. -/
theorem separation_section_3_F {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    {x : Fin L → ℝ} (hx : x ∉ K) : ∃ p : Fin L → ℝ, ∃ c : ℝ, p ⬝ᵥ x < c ∧ ∀ y ∈ K, c ≤ p ⬝ᵥ y := by
  obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed hKc hK hx
  obtain ⟨p, hp⟩ := duality_exists_dot_of_clm f
  exact ⟨p, u, by rw [← hp]; exact hfx, fun y hy => by rw [← hp]; exact (hfK y hy).le⟩

/-- **Definition 3.F.1** (MWG, p. 64). The support function `μ_K(p) = inf {p·x : x ∈ K}`,
real-valued: it agrees with the book's extended-real `supportFnE` wherever `p·x` is bounded
below on `K`. -/
noncomputable def supportFn (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : ℝ :=
  sInf ((fun x => p ⬝ᵥ x) '' K)

/-- **Definition 3.F.1** (MWG, pp. 64-65). The support function with values in `[-∞, ∞]`:
`μ_K(p) = -∞` when `p·x` is unbounded below on `K` (p. 65). -/
noncomputable def supportFnE (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : EReal :=
  ⨅ x ∈ K, ((p ⬝ᵥ x : ℝ) : EReal)

/-- The minimizing set `{x ∈ K : p·x ≤ p·y for all y ∈ K}`. -/
def supportArgmin (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ K ∧ ∀ y ∈ K, p ⬝ᵥ x ≤ p ⬝ᵥ y}

/-- Where `p·x` is bounded below on a nonempty `K`, the two support functions agree. -/
theorem supportFnE_eq_coe {K : Set (Fin L → ℝ)} (hne : K.Nonempty) {p : Fin L → ℝ}
    (hb : BddBelow ((fun x => p ⬝ᵥ x) '' K)) : supportFnE K p = (supportFn K p : EReal) := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hr1' : supportFn K p < r := EReal.coe_lt_coe_iff.mp hr1
    have : r ≤ supportFn K p := by
      apply le_csInf (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      have h3 : (r : EReal) < (p ⬝ᵥ x : ℝ) := hr2.trans_le (iInf₂_le x hx)
      exact (EReal.coe_lt_coe_iff.mp h3).le
    linarith
  · refine le_iInf₂ fun x hx => ?_
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨x, hx, rfl⟩)

/-- **Section 3.F** (MWG, p. 65). Where `p·x` is unbounded below on `K`, `μ_K(p) = -∞`. -/
theorem supportFnE_eq_bot {K : Set (Fin L → ℝ)} {p : Fin L → ℝ}
    (hb : ¬ BddBelow ((fun x => p ⬝ᵥ x) '' K)) : supportFnE K p = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro r
  rw [not_bddBelow_iff] at hb
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hb r
  exact (iInf₂_le x hx).trans_lt (EReal.coe_lt_coe_iff.mpr hlt)

/-- `p·x̄ = μ_K(p)` (extended-real) with `x̄ ∈ K` exactly when `x̄` is a minimizer. -/
theorem eq_supportFnE_iff {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ} (hx : x ∈ K) :
    ((p ⬝ᵥ x : ℝ) : EReal) = supportFnE K p ↔ x ∈ supportArgmin K p := by
  constructor
  · intro h
    refine ⟨hx, fun y hy => ?_⟩
    have : ((p ⬝ᵥ x : ℝ) : EReal) ≤ (p ⬝ᵥ y : ℝ) := h ▸ iInf₂_le y hy
    exact EReal.coe_le_coe_iff.mp this
  · rintro ⟨-, hmin⟩
    exact le_antisymm (le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hmin y hy))
      (iInf₂_le x hx)

/-- A minimizer gives the value of the real support function. -/
theorem supportFn_eq_of_mem_argmin {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hx : x ∈ supportArgmin K p) : supportFn K p = p ⬝ᵥ x := by
  apply IsLeast.csInf_eq
  exact ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

/-- `μ_K(p) ≤ p·x` for `x ∈ K` when `p·x` is bounded below on `K`. -/
theorem supportFn_le {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hb : BddBelow ((fun x => p ⬝ᵥ x) '' K)) (hx : x ∈ K) : supportFn K p ≤ p ⬝ᵥ x :=
  csInf_le hb ⟨x, hx, rfl⟩

/-- A lower bound on `K` bounds the support function. -/
theorem le_supportFn {K : Set (Fin L → ℝ)} (hne : K.Nonempty) {p : Fin L → ℝ} {c : ℝ}
    (h : ∀ x ∈ K, c ≤ p ⬝ᵥ x) : c ≤ supportFn K p := by
  apply le_csInf (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

open scoped Pointwise in
/-- **Section 3.F** (MWG, p. 65). `μ_K` is homogeneous of degree one:
`μ_K(αp) = α μ_K(p)` for `α ≥ 0`. -/
theorem supportFn_smul (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    supportFn K (α • p) = α * supportFn K p := by
  unfold supportFn
  have h : (fun x => (α • p) ⬝ᵥ x) '' K = α • ((fun x => p ⬝ᵥ x) '' K) := by
    rw [← Set.image_smul, Set.image_image]
    simp only [smul_dotProduct]
  rw [h, Real.sInf_smul_of_nonneg hα, smul_eq_mul]

/-- The set of `p` at which `μ_K(p)` is finite is convex. -/
theorem convex_supportDomain (K : Set (Fin L → ℝ)) :
    Convex ℝ {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' K)} := by
  intro p hp p' hp' a b ha hb hab
  obtain ⟨m, hm⟩ := hp
  obtain ⟨m', hm'⟩ := hp'
  refine ⟨a * m + b * m', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hm ⟨x, hx, rfl⟩
  have h2 := hm' ⟨x, hx, rfl⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Section 3.F** (MWG, p. 65; Figure 3.F.3). The support function of a nonempty set is
concave on the convex set where it is finite: it is the lower envelope of the linear functions
`p ↦ p·x`, `x ∈ K`. (The book assumes the infimum attained; this is not needed.) -/
theorem supportFn_concaveOn {K : Set (Fin L → ℝ)} (hne : K.Nonempty) :
    ConcaveOn ℝ {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' K)} (supportFn K) := by
  refine ⟨convex_supportDomain K, fun p hp p' hp' a b ha hb hab => ?_⟩
  apply le_supportFn hne
  intro x hx
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (supportFn_le hp hx) ha)
    (mul_le_mul_of_nonneg_left (supportFn_le hp' hx) hb)

/-- **Section 3.F** (MWG, p. 65). For every `p`, `{x : p·x ≥ μ_K(p)}` contains `K`. -/
theorem subset_supportHalfSpace (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    K ⊆ {x | supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} :=
  fun x hx => show supportFnE K p ≤ _ from iInf₂_le x hx

/-- **Section 3.F** (MWG, pp. 64-65). For any `K ⊆ ℝ^L`, the intersection of the half-spaces
`{x : p·x ≥ μ_K(p)}` over all `p` is the closed convex hull of `K`, the smallest closed convex
set containing `K`. -/
theorem halfspace_inter_eq_closure (K : Set (Fin L → ℝ)) :
    {x | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} = closure (convexHull ℝ K) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxK
    obtain ⟨p, c, hpx, hc⟩ := separation_section_3_F isClosed_closure
      (convex_convexHull ℝ K).closure hxK
    have h1 : (c : EReal) ≤ supportFnE K p :=
      le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr
        (hc y (subset_closure (subset_convexHull ℝ K hy)))
    have h2 := h1.trans (hx p)
    exact absurd (EReal.coe_le_coe_iff.mp h2) (not_le.mpr hpx)
  · have hclosed : IsClosed {x : Fin L → ℝ | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun p => ?_
      exact isClosed_le continuous_const
        (continuous_coe_real_ereal.comp (continuous_const.dotProduct continuous_id))
    have hconv : Convex ℝ {x : Fin L → ℝ | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
      intro x hx y hy a b ha hb hab p
      have hx' := hx p
      have hy' := hy p
      change supportFnE K p ≤ _
      rcases K.eq_empty_or_nonempty with hK | hne
      · simp [supportFnE, hK] at hx'
      by_cases hbd : BddBelow ((fun x => p ⬝ᵥ x) '' K)
      · rw [supportFnE_eq_coe hne hbd] at hx' hy' ⊢
        have h1 := EReal.coe_le_coe_iff.mp hx'
        have h2 := EReal.coe_le_coe_iff.mp hy'
        apply EReal.coe_le_coe_iff.mpr
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hc : supportFn K p = a * supportFn K p + b * supportFn K p := by
          rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      · rw [supportFnE_eq_bot hbd]
        exact bot_le
    refine closure_minimal ?_ hclosed
    exact convexHull_min (fun x hx p => subset_supportHalfSpace K p hx) hconv

/-- **Exercise 3.F.1** (MWG, pp. 65, 99). A closed convex set `K ⊆ ℝ^L` equals the
intersection of the half-spaces that contain it: `K = {x : p·x ≥ μ_K(p) for every p}`. -/
theorem exercise_3_F_1 {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K) :
    K = {x | ∀ p, supportFnE K p ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
  rw [halfspace_inter_eq_closure, hKc.convexHull_eq, hK.closure_eq]

/-- **Exercise 3.F.1** (MWG, p. 99), in terms of half-spaces: for `L ≥ 1`, a closed convex
`K ⊆ ℝ^L` is the intersection of all half-spaces `{x : p·x ≥ c}`, `p ≠ 0`, that contain it.
(For `L = 0` there is no `p ≠ 0` and `K = ∅` is not such an intersection.) -/
theorem exercise_3_F_1_halfspaces (hL : 0 < L) {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hKc : Convex ℝ K) : K = ⋂₀ {H | ∃ p c, p ≠ 0 ∧ H = halfSpace p c ∧ K ⊆ H} := by
  apply Set.Subset.antisymm
  · intro x hx H ⟨p, c, _, hH, hKH⟩
    exact hKH hx
  · intro x hx
    by_contra hxK
    obtain ⟨p, c, hpx, hc⟩ := separation_section_3_F hK hKc hxK
    rcases K.eq_empty_or_nonempty with hK0 | ⟨y, hy⟩
    · subst hK0
      set e : Fin L → ℝ := Pi.single ⟨0, hL⟩ 1 with he_def
      have he : e ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hL⟩
        simp [e] at this
      have := hx (halfSpace e (e ⬝ᵥ x + 1)) ⟨e, _, he, rfl, Set.empty_subset _⟩
      simp only [halfSpace, Set.mem_ofPred_eq] at this
      linarith
    · have hp : p ≠ 0 := by
        rintro rfl
        have := hc y hy
        simp only [zero_dotProduct] at this hpx
        linarith
      have := hx (halfSpace p c) ⟨p, c, hp, rfl, fun y hy => hc y hy⟩
      exact absurd (show c ≤ p ⬝ᵥ x from this) (not_le.mpr hpx)

/-- **Exercise 3.F.2** (MWG, p. 99). If `K` is not convex (closed or not), some `x ∉ K`
cannot be separated from `K`: every half-space `{p·y ≥ c}` containing `K` also contains `x`. -/
theorem exercise_3_F_2 {K : Set (Fin L → ℝ)} (hKc : ¬ Convex ℝ K) :
    ∃ x ∉ K, ¬ ∃ p : Fin L → ℝ, ∃ c : ℝ, p ⬝ᵥ x < c ∧ ∀ y ∈ K, c ≤ p ⬝ᵥ y := by
  have hsub : K ⊆ closure (convexHull ℝ K) := subset_closure.trans' (subset_convexHull ℝ K)
  have hne : ¬ closure (convexHull ℝ K) ⊆ K := by
    intro h
    exact hKc ((Set.Subset.antisymm h hsub) ▸ (convex_convexHull ℝ K).closure)
  obtain ⟨x, hxC, hxK⟩ := Set.not_subset.mp hne
  refine ⟨x, hxK, ?_⟩
  rintro ⟨p, c, hpx, hc⟩
  rw [← halfspace_inter_eq_closure] at hxC
  have h1 : (c : EReal) ≤ supportFnE K p :=
    le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hc y hy)
  exact absurd (EReal.coe_le_coe_iff.mp (h1.trans (hxC p))) (not_le.mpr hpx)

/-- **Exercise 3.F.2** (MWG, p. 99), the graphic example: the separating hyperplane theorem
fails for the nonconvex closed set `K = {0, 2}` in `ℝ`: `1 ∉ K` cannot be separated. -/
theorem exercise_3_F_2_example :
    (1 : Fin 1 → ℝ) ∉ ({0, 2} : Set (Fin 1 → ℝ)) ∧
      ¬ ∃ p : Fin 1 → ℝ, ∃ c : ℝ, p ⬝ᵥ 1 < c ∧ ∀ y ∈ ({0, 2} : Set (Fin 1 → ℝ)),
        c ≤ p ⬝ᵥ y := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with h | h
    · have := congrFun h 0
      simp at this
    · have := congrFun (show (1 : Fin 1 → ℝ) = 2 from h) 0
      norm_num at this
  · rintro ⟨p, c, hp, hc⟩
    have h0 := hc 0 (by simp)
    have h2 := hc 2 (by simp)
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.one_apply, mul_one, Pi.zero_apply, mul_zero] at hp h0 h2
    have : (2 : Fin 1 → ℝ) 0 = 2 := rfl
    rw [this] at h2
    linarith

/-- **Proposition 3.F.1** (MWG, p. 66): the meaning of "`μ_K` is differentiable at `p̄`" for
the extended-real support function: it is finite near `p̄` and its real version is
differentiable at `p̄`. -/
def SupportDifferentiableAt (K : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Prop :=
  (∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) ∧ DifferentiableAt ℝ (supportFn K) p

/-- **Footnote 14** and the argument on p. 66 (MWG). If `μ_K` is finite near `p̄`, has
derivative `f'` at `p̄`, and `x̄` is a minimizer at `p̄`, then `f'` is `p ↦ x̄·p`, i.e.
`∇μ_K(p̄) = x̄`: `ξ(p) = p·x̄ - μ_K(p) ≥ 0` has a minimum at `p̄`. -/
theorem footnote_3_F_14 {K : Set (Fin L → ℝ)} {p x : Fin L → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) {f' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt (supportFn K) f' p) (hx : x ∈ supportArgmin K p) :
    f' = dualityDotCLM x := by
  have hmin : IsLocalMin (fun q => q ⬝ᵥ x - supportFn K q) p := by
    filter_upwards [hb] with q hq
    rw [supportFn_eq_of_mem_argmin hx, dotProduct_comm, sub_self]
    exact sub_nonneg.mpr (supportFn_le hq hx.1)
  have hd := (duality_hasFDerivAt_dot_left x p).sub hf
  have := hmin.hasFDerivAt_eq_zero hd
  exact (sub_eq_zero.mp this).symm

/-- If `μ_K` is finite near `p̄`, the near-minimizers of `p̄·x` on `K` are bounded. -/
theorem supportFn_bounded_sublevel {K : Set (Fin L → ℝ)}
    {p : Fin L → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' K)) (c : ℝ) :
    ∃ R : ℝ, ∀ y ∈ K, p ⬝ᵥ y ≤ c → ∀ l, |y l| ≤ R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hmem : ∀ (l : Fin L) (s : ℝ), |s| = 1 →
      BddBelow ((fun x => (p + (s * d) • Pi.single l 1) ⬝ᵥ x) '' K) := by
    intro l s hs
    apply hball
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs, hs,
      Real.norm_eq_abs, abs_of_pos hd0]
    have : ‖(Pi.single l 1 : Fin L → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases h : i = l
      · subst h; simp
      · simp [h]
    calc 1 * d * ‖(Pi.single l 1 : Fin L → ℝ)‖ ≤ 1 * d * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ < δ := by rw [hd]; linarith
  choose m hm using fun (l : Fin L) (s : {s : ℝ // |s| = 1}) => hmem l s.1 s.2
  have hm' : ∀ l (s : {s : ℝ // |s| = 1}) y, y ∈ K →
      m l s ≤ p ⬝ᵥ y + s.1 * d * y l := by
    intro l s y hy
    have := hm l s ⟨y, hy, rfl⟩
    simp only [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at this
    linarith
  let M : ℝ := ∑ l, (|m l ⟨1, by simp⟩| + |m l ⟨-1, by simp⟩|)
  refine ⟨(M + |c|) / d, fun y hy hyc l => ?_⟩
  have hsum := Finset.single_le_sum
    (f := fun l => |m l ⟨1, by simp⟩| + |m l ⟨-1, by simp⟩|)
    (fun _ _ => by positivity) (Finset.mem_univ l)
  have hM1 : |m l ⟨1, by simp⟩| ≤ M := by
    have h2 := abs_nonneg (m l ⟨-1, by simp⟩)
    linarith
  have hM2 : |m l ⟨-1, by simp⟩| ≤ M := by
    have h2 := abs_nonneg (m l ⟨1, by simp⟩)
    linarith
  have h1 := hm' l ⟨1, by simp⟩ y hy
  have h2 := hm' l ⟨-1, by simp⟩ y hy
  have hc1 := le_abs_self c
  have hm1 := neg_abs_le (m l ⟨1, by simp⟩)
  have hm2 := neg_abs_le (m l ⟨-1, by simp⟩)
  rw [le_div_iff₀ hd0]
  rcases abs_cases (y l) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> push_cast at h1 h2 <;> nlinarith

/-- **Proposition 3.F.1** (MWG, p. 66), "if" part of the uniqueness claim read in the
direction proved for every closed set: if `μ_K` is differentiable at `p̄` (finite nearby),
there is a unique minimizer `x̄ ∈ K` with `p̄·x̄ = μ_K(p̄)`, and `∇μ_K(p̄) = x̄`. -/
theorem duality_unique_of_differentiable {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {p : Fin L → ℝ} (hd : SupportDifferentiableAt K p) :
    ∃ x, x ∈ supportArgmin K p ∧ (∀ y ∈ supportArgmin K p, y = x) ∧
      fderiv ℝ (supportFn K) p = dualityDotCLM x := by
  obtain ⟨hb, hdiff⟩ := hd
  have hb0 : BddBelow ((fun x => p ⬝ᵥ x) '' K) := hb.self_of_nhds
  set c := supportFn K p + 1
  obtain ⟨R, hR⟩ := supportFn_bounded_sublevel hb c
  set S := K ∩ {y | p ⬝ᵥ y ≤ c}
  have hSc : IsCompact S := by
    apply (isCompact_closedBall (0 : Fin L → ℝ) (max R 0)).of_isClosed_subset
    · exact hK.inter (isClosed_le (by fun_prop) continuous_const)
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro l
      rw [Real.norm_eq_abs]
      exact (hR y hy.1 hy.2 l).trans (le_max_left _ _)
  have hSne : S.Nonempty := by
    have hlt : supportFn K p < c := by linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
    exact ⟨y, hy, hlt'.le⟩
  obtain ⟨x, hxS, hxmin⟩ :=
    hSc.exists_isMinOn hSne (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
  have hxarg : x ∈ supportArgmin K p := by
    refine ⟨hxS.1, fun y hy => ?_⟩
    by_cases hyc : p ⬝ᵥ y ≤ c
    · exact hxmin ⟨hy, hyc⟩
    · exact hxS.2.trans (not_le.mp hyc).le
  have hgrad : ∀ y ∈ supportArgmin K p, fderiv ℝ (supportFn K) p = dualityDotCLM y :=
    fun y hy => footnote_3_F_14 hb hdiff.hasFDerivAt hy
  refine ⟨x, hxarg, fun y hy => ?_, hgrad x hxarg⟩
  exact dualityDotCLM_injective ((hgrad y hy).symm.trans (hgrad x hxarg))

/-- The key estimate for the converse of the duality theorem: if `x̄` is the unique minimizer
of `p̄·x` on a closed convex `K`, then for every `ε > 0` and `p` near `p̄`,
`p·y ≥ p·x̄ - ε‖p - p̄‖` on `K`. -/
theorem duality_key_estimate {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    {p₀ x : Fin L → ℝ} (hx : x ∈ K) (huniq : ∀ y ∈ K, y ≠ x → p₀ ⬝ᵥ x < p₀ ⬝ᵥ y) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, p ⬝ᵥ x - ε * ‖p - p₀‖ ≤ p ⬝ᵥ y := by
  set c := ε / (L + 1) with hc
  have hc0 : 0 < c := by positivity
  have hLc : (L : ℝ) * c ≤ ε := by
    rw [hc, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set S := K ∩ Metric.sphere x c
  have hSc : IsCompact S := (isCompact_sphere x c).inter_left hK
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, m ≤ p₀ ⬝ᵥ (z - x) := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun z hz => by rw [hS] at hz; exact absurd hz (Set.notMem_empty z)⟩
    obtain ⟨z0, hz0, hzmin⟩ := hSc.exists_isMinOn hS
      (by fun_prop : Continuous fun z => p₀ ⬝ᵥ (z - x)).continuousOn
    have hne : z0 ≠ x := by
      intro h
      have := hz0.2
      rw [h, Metric.mem_sphere, dist_self] at this
      exact hc0.ne this
    refine ⟨p₀ ⬝ᵥ (z0 - x), ?_, fun z hz => hzmin hz⟩
    rw [dotProduct_sub, sub_pos]
    exact huniq z0 hz0.1 hne
  set δ := m / (L * c + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds p₀ hδ0] with p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  intro y hy
  have hsplit : p ⬝ᵥ (y - x) = p₀ ⬝ᵥ (y - x) + (p - p₀) ⬝ᵥ (y - x) := by
    rw [sub_dotProduct]; ring
  have hbound := duality_abs_dotProduct_le (p - p₀) (y - x)
  have hnp := norm_nonneg (p - p₀)
  suffices h : -(ε * ‖p - p₀‖) ≤ p ⬝ᵥ (y - x) by
    rw [dotProduct_sub] at h; linarith
  by_cases hyx : ‖y - x‖ ≤ c
  · have h0 : 0 ≤ p₀ ⬝ᵥ (y - x) := by
      by_cases hyx' : y = x
      · subst hyx'; simp
      · rw [dotProduct_sub, sub_nonneg]; exact (huniq y hy hyx').le
    have : (L : ℝ) * (‖p - p₀‖ * ‖y - x‖) ≤ ε * ‖p - p₀‖ := by
      calc (L : ℝ) * (‖p - p₀‖ * ‖y - x‖) ≤ L * (‖p - p₀‖ * c) := by
            gcongr
        _ = (L * c) * ‖p - p₀‖ := by ring
        _ ≤ ε * ‖p - p₀‖ := mul_le_mul_of_nonneg_right hLc hnp
    have := neg_abs_le ((p - p₀) ⬝ᵥ (y - x))
    linarith
  · rw [not_le] at hyx
    have hn0 : 0 < ‖y - x‖ := hc0.trans hyx
    set t := c / ‖y - x‖ with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hn0]; exact hyx.le
    have hz : x + t • (y - x) ∈ S := by
      refine ⟨hKc.add_smul_sub_mem hx hy ⟨ht0.le, ht1⟩, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, ht, div_mul_cancel₀ _ hn0.ne']
    have hmz := hm _ hz
    rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at hmz
    have hyx_eq : ‖y - x‖ = c / t := by rw [ht, div_div_cancel₀ hc0.ne']
    -- p₀·(y - x) ≥ m / t and |(p - p₀)·(y - x)| ≤ L ‖p - p₀‖ c / t < m / t
    have h1 : m ≤ t * (p₀ ⬝ᵥ (y - x)) := hmz
    have h2 : t * |(p - p₀) ⬝ᵥ (y - x)| ≤ L * ‖p - p₀‖ * c := by
      calc t * |(p - p₀) ⬝ᵥ (y - x)| ≤ t * (L * (‖p - p₀‖ * ‖y - x‖)) :=
            mul_le_mul_of_nonneg_left hbound ht0.le
        _ = L * ‖p - p₀‖ * (t * ‖y - x‖) := by ring
        _ = L * ‖p - p₀‖ * c := by rw [hyx_eq, mul_div_cancel₀ _ ht0.ne']
    have h3 : (L : ℝ) * ‖p - p₀‖ * c < m := by
      have : (L : ℝ) * c * ‖p - p₀‖ ≤ (L * c) * δ :=
        mul_le_mul_of_nonneg_left hp.le (by positivity)
      have h4 : (L : ℝ) * c * δ < m := by
        rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h5 : 0 ≤ t * (p ⬝ᵥ (y - x)) := by
      rw [hsplit, mul_add]
      have := neg_abs_le ((p - p₀) ⬝ᵥ (y - x))
      nlinarith
    have h6 : 0 ≤ p ⬝ᵥ (y - x) := nonneg_of_mul_nonneg_right (by linarith) ht0
    have : 0 ≤ ε * ‖p - p₀‖ := mul_nonneg hε.le hnp
    linarith

/-- **Proposition 3.F.1** (MWG, p. 66), "only if" part for a closed convex set: if `x̄` is the
unique minimizer at `p̄`, then `μ_K` is finite near `p̄` and differentiable at `p̄` with
`∇μ_K(p̄) = x̄`. -/
theorem duality_differentiable_of_unique {K : Set (Fin L → ℝ)} (hK : IsClosed K)
    (hKc : Convex ℝ K) {p₀ x : Fin L → ℝ} (hx : x ∈ supportArgmin K p₀)
    (huniq : ∀ y ∈ supportArgmin K p₀, y = x) :
    (∀ᶠ q in 𝓝 p₀, BddBelow ((fun x => q ⬝ᵥ x) '' K)) ∧
      HasFDerivAt (supportFn K) (dualityDotCLM x) p₀ := by
  have hstrict : ∀ y ∈ K, y ≠ x → p₀ ⬝ᵥ x < p₀ ⬝ᵥ y := by
    intro y hy hyx
    rcases (hx.2 y hy).lt_or_eq with h | h
    · exact h
    · exact absurd (huniq y ⟨hy, fun z hz => h ▸ hx.2 z hz⟩) hyx
  have hb : ∀ᶠ q in 𝓝 p₀, BddBelow ((fun x => q ⬝ᵥ x) '' K) := by
    filter_upwards [duality_key_estimate hK hKc hx.1 hstrict one_pos] with q hq
    exact ⟨q ⬝ᵥ x - 1 * ‖q - p₀‖, by rintro _ ⟨y, hy, rfl⟩; exact hq y hy⟩
  refine ⟨hb, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [duality_key_estimate hK hKc hx.1 hstrict hε, hb] with q hq hqb
  have hlo : q ⬝ᵥ x - ε * ‖q - p₀‖ ≤ supportFn K q := le_supportFn ⟨x, hx.1⟩ hq
  have hhi : supportFn K q ≤ q ⬝ᵥ x := supportFn_le hqb hx.1
  rw [supportFn_eq_of_mem_argmin hx, dualityDotCLM_apply, Real.norm_eq_abs, abs_le]
  have : x ⬝ᵥ (q - p₀) = q ⬝ᵥ x - p₀ ⬝ᵥ x := by
    rw [dotProduct_sub, dotProduct_comm x q, dotProduct_comm x p₀]
  rw [this]
  have := mul_nonneg hε.le (norm_nonneg (q - p₀))
  constructor <;> linarith

/-- **Proposition 3.F.1 (the duality theorem)** (MWG, p. 66), for a nonempty closed convex
`K ⊆ ℝ^L`: there is a unique `x̄ ∈ K` with `p̄·x̄ = μ_K(p̄)` if and only if `μ_K` is
differentiable at `p̄`; in that case `∇μ_K(p̄) = x̄`. -/
theorem proposition_3_F_1 {K : Set (Fin L → ℝ)} (hK : IsClosed K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) (p₀ : Fin L → ℝ) :
    ((∃! x, x ∈ K ∧ ((p₀ ⬝ᵥ x : ℝ) : EReal) = supportFnE K p₀) ↔
        SupportDifferentiableAt K p₀) ∧
      ∀ x, x ∈ K → ((p₀ ⬝ᵥ x : ℝ) : EReal) = supportFnE K p₀ →
        SupportDifferentiableAt K p₀ → gradientVec (fderiv ℝ (supportFn K) p₀) = x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, ⟨hxK, hx⟩, huniq⟩
    rw [eq_supportFnE_iff hxK] at hx
    obtain ⟨hb, hd⟩ := duality_differentiable_of_unique hK hKc hx fun y hy =>
      huniq y ⟨hy.1, (eq_supportFnE_iff hy.1).mpr hy⟩
    exact ⟨hb, hd.differentiableAt⟩
  · intro hd
    obtain ⟨x, hx, huniq, -⟩ := duality_unique_of_differentiable hK hne hd
    refine ⟨x, ⟨hx.1, (eq_supportFnE_iff hx.1).mpr hx⟩, fun y hy => ?_⟩
    exact huniq y ((eq_supportFnE_iff hy.1).mp hy.2)
  · intro x hxK hx hd
    rw [eq_supportFnE_iff hxK] at hx
    rw [footnote_3_F_14 hd.1 hd.2.hasFDerivAt hx, gradientVec_dualityDotCLM]

/-- The nonconvex closed set `{0} ∪ {x : x₂ = 1}` in `ℝ²` used in correction B1. -/
def dualityCounterexampleSet : Set (Fin 2 → ℝ) := {0} ∪ {x | x 1 = 1}

/-- **Proposition 3.F.1** (MWG, p. 66) fails for nonconvex closed sets (correction B1):
`K = {0} ∪ {x : x₂ = 1}` is nonempty and closed, `0` is the unique minimizer of `p̄·x` for
`p̄ = (0, 1)`, but `μ_K(p) = -∞` at `p = (δ, 1)` for every `δ > 0`, so `μ_K` is not
differentiable at `p̄`. -/
theorem proposition_3_F_1_nonconvex_counterexample :
    IsClosed dualityCounterexampleSet ∧ dualityCounterexampleSet.Nonempty ∧
      ¬ Convex ℝ dualityCounterexampleSet ∧
      (∃! x, x ∈ dualityCounterexampleSet ∧
        ((![0, 1] ⬝ᵥ x : ℝ) : EReal) = supportFnE dualityCounterexampleSet ![0, 1]) ∧
      ¬ SupportDifferentiableAt dualityCounterexampleSet ![0, 1] := by
  have hclosed : IsClosed dualityCounterexampleSet :=
    isClosed_singleton.union (isClosed_eq (continuous_apply 1) continuous_const)
  have hmem0 : (0 : Fin 2 → ℝ) ∈ dualityCounterexampleSet := Or.inl rfl
  have hval : ∀ x : Fin 2 → ℝ, (![0, 1] : Fin 2 → ℝ) ⬝ᵥ x = x 1 := by
    intro x; simp [dotProduct, Fin.sum_univ_two]
  have harg : ∀ x, x ∈ supportArgmin dualityCounterexampleSet ![0, 1] ↔ x = 0 := by
    intro x
    constructor
    · rintro ⟨hx, hmin⟩
      have := hmin 0 hmem0
      rw [hval, hval] at this
      rcases hx with hx | hx
      · exact hx
      · simp only [Set.mem_ofPred_eq] at hx
        simp at this; linarith
    · rintro rfl
      refine ⟨hmem0, fun y hy => ?_⟩
      rw [hval, hval]
      rcases hy with hy | hy
      · rw [Set.mem_singleton_iff] at hy; simp [hy]
      · simp only [Set.mem_ofPred_eq] at hy; simp [hy]
  refine ⟨hclosed, ⟨0, hmem0⟩, ?_, ?_, ?_⟩
  · intro hconv
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ dualityCounterexampleSet := Or.inr (by simp)
    have := hconv hmem0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rcases this with h | h
    · have := congrFun h 1; simp at this
    · simp only [Set.mem_ofPred_eq] at h; simp at h
  · refine ⟨0, ⟨hmem0, (eq_supportFnE_iff hmem0).mpr ((harg 0).mpr rfl)⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    exact (harg y).mp ((eq_supportFnE_iff hy).mp hy')
  · rintro ⟨hb, -⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
    have hp : dist (![δ / 2, 1] : Fin 2 → ℝ) ![0, 1] < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      fin_cases i
      · simp [abs_of_pos hδ]; linarith
      · simpa using hδ
    obtain ⟨b, hb'⟩ := hball hp
    have hmem : (![(b - 2) / (δ / 2), 1] : Fin 2 → ℝ) ∈ dualityCounterexampleSet :=
      Or.inr (by simp)
    have := hb' ⟨_, hmem, rfl⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean`.

# Preference relations: basic properties

MWG, Section 3.B, pp. 41-45, and Exercises 3.B.1-3.B.3 (pp. 43, 96).

* Exercise 3.B.1: strong monotonicity implies monotonicity, and monotonicity (with free
  disposal) implies local nonsatiation. Both need at least one commodity (`0 < L`): on
  `ℝ^0_+ = {0}` the indifferent relation is strongly monotone but neither monotone nor locally
  nonsatiated (`exercise_3_B_1_needs_commodity`).
* Local nonsatiation rules out thick indifference sets and, on `ℝ^L_+`, preferences for which
  every commodity is a bad (p. 43).
* Definition 3.B.4 in its pointwise form; the small-type remark that convexity forces a
  convex consumption set (true for complete preferences); strict convexity implies convexity;
  the half-half mixture of indifferent bundles is no worse than either (p. 44); Figure 3.B.4.
* Exercise 3.B.2: on `ℝ^L_+`, transitive, locally nonsatiated, weakly monotone preferences
  are monotone.
* Exercise 3.B.3: a convex, locally nonsatiated, non-monotone preference.
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference

variable {L : ℕ}

/-- A relation with `y ≿ z` and `z ≻ x` has `y ≻ x`, when it is transitive on the bundles. -/
theorem prefs_strict_of_weak_strict {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (ht : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z) {x y z : Fin L → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hyz : r y z) (hzx : Strict r z x) :
    Strict r y x :=
  ⟨ht y hy z hz x hx hyz hzx.1, fun hxy => hzx.2 (ht x hx y hy z hz hxy hyz)⟩

/-- **Exercise 3.B.1(a)** (MWG, pp. 43, 96). With at least one commodity, a strongly
monotone preference relation is monotone. -/
theorem exercise_3_B_1a (hL : 0 < L) {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : PrefStronglyMonotone X r) :
    PrefMonotone X r := by
  intro x hx y hy hxy
  refine h x hx y hy (fun l => (hxy l).le) ?_
  intro he
  have := hxy ⟨0, hL⟩
  rw [he] at this
  exact lt_irrefl _ this

/-- **Exercise 3.B.1(b)** (MWG, pp. 43, 96). With at least one commodity and a consumption set
closed under increases (the free-disposal assumption made for Definition 3.B.2), a monotone
preference relation is locally nonsatiated. -/
theorem exercise_3_B_1b (hL : 0 < L) {X : Set (Fin L → ℝ)}
    (hX : ∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : PrefMonotone X r) : LocallyNonsatiated X r := by
  intro x hx ε hε
  have hL' : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  set c := ε / Real.sqrt L with hc
  have hc0 : 0 < c := div_pos hε hL'
  have hmem : (x + fun _ => c) ∈ X := hX x hx _ fun l => by simp [hc0.le]
  refine ⟨x + fun _ => c, hmem, ?_, h x hx _ hmem fun l => by simp [hc0]⟩
  rw [euclidDist_add_const, abs_of_pos hc0, hc, mul_div_cancel₀ _ hL'.ne']

/-- `ℝ^L_+` is closed under increases. -/
theorem nonnegOrthant_upward {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) {y : Fin L → ℝ}
    (hxy : x ≤ y) : y ∈ nonnegOrthant L := fun l => (hx l).trans (hxy l)

/-- **Exercise 3.B.1(b)** on `X = ℝ^L_+`. -/
theorem exercise_3_B_1b_orthant (hL : 0 < L) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : PrefMonotone (nonnegOrthant L) r) : LocallyNonsatiated (nonnegOrthant L) r :=
  exercise_3_B_1b hL (fun _ hx _ hxy => nonnegOrthant_upward hx hxy) h

/-- **Exercise 3.B.1** (MWG, p. 43): the hypothesis `0 < L` cannot be dropped. With no
commodities, the relation that ranks everything indifferent is strongly monotone on
`ℝ^0_+`, but it is neither monotone nor locally nonsatiated. -/
theorem exercise_3_B_1_needs_commodity :
    PrefStronglyMonotone (nonnegOrthant 0) (fun _ _ => True) ∧
      ¬ PrefMonotone (nonnegOrthant 0) (fun _ _ => True) ∧
      ¬ LocallyNonsatiated (nonnegOrthant 0) (fun _ _ => True) := by
  have h0 : (0 : Fin 0 → ℝ) ∈ nonnegOrthant 0 := fun l => l.elim0
  refine ⟨fun x _ y _ _ hne => absurd (funext fun l => l.elim0) hne, fun h => ?_, fun h => ?_⟩
  · exact (h 0 h0 0 h0 fun l => l.elim0).2 trivial
  · obtain ⟨y, -, -, hy⟩ := h 0 h0 1 one_pos
    exact hy.2 trivial

/-- **Section 3.B** (MWG, p. 43). Local nonsatiation rules out "thick" indifference sets: no
indifference set contains all bundles of `X` within some positive distance of one of its
points (Figure 3.B.2(a)). -/
theorem locallyNonsatiated_no_thick_indifference {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : LocallyNonsatiated X r) {x : Fin L → ℝ}
    (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ y ∈ X, euclidDist y x ≤ ε → y ∈ indifferenceSet X r x := by
  intro hthick
  obtain ⟨y, hy, hd, hs⟩ := h x hx ε hε
  exact hs.2 (hthick y hy hd).2.2

/-- **Section 3.B** (MWG, p. 43). On `X = ℝ^L_+`, local nonsatiation rules out preferences
for which all commodities are bads (less is weakly better), since then `0` would be a
satiation point. -/
theorem locallyNonsatiated_not_all_bads {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (h : LocallyNonsatiated (nonnegOrthant L) r)
    (hbad : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, x ≤ y → r x y) : False := by
  have h0 : (0 : Fin L → ℝ) ∈ nonnegOrthant L := fun _ => le_rfl
  obtain ⟨y, hy, -, hs⟩ := h 0 h0 1 one_pos
  exact hs.2 (hbad 0 h0 y hy hy)

/-- **Definition 3.B.4** (MWG, p. 44), pointwise form: `≿` is convex on `X` if and only if
`y ≿ x` and `z ≿ x` (all in `X`) imply that `αy + (1 - α)z` lies in `X` and `≿ x`, for
`α ∈ [0, 1]`. -/
theorem definition_3_B_4 (X : Set (Fin L → ℝ)) (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    PrefConvex X r ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      α • y + (1 - α) • z ∈ X ∧ r (α • y + (1 - α) • z) x := by
  constructor
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact h x hx ⟨hy, hyx⟩ ⟨hz, hzx⟩ h0 (by linarith) (by ring)
  · intro h x hx y hyx z hzx a b ha hb hab
    have hb' : b = 1 - a := by linarith
    rw [hb']
    exact h x hx y hyx.1 z hzx.1 hyx.2 hzx.2 a ha (by linarith)

/-- **Definition 3.B.4** on a convex consumption set: membership of the mixture is automatic. -/
theorem prefConvex_iff_of_convex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    (r : (Fin L → ℝ) → (Fin L → ℝ) → Prop) :
    PrefConvex X r ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r y x → r z x → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      r (α • y + (1 - α) • z) x := by
  rw [definition_3_B_4]
  constructor
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact (h x hx y hy z hz hyx hzx α h0 h1).2
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact ⟨hX hy hz h0 (by linarith) (by ring), h x hx y hy z hz hyx hzx α h0 h1⟩

/-- **Section 3.B, small type** (MWG, p. 44). "The convexity assumption can hold only if `X`
is convex": a complete preference relation that is convex on `X` forces `X` to be convex. -/
theorem convex_of_prefConvex {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hc : ∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x) (h : PrefConvex X r) : Convex ℝ X := by
  intro y hy z hz a b ha hb hab
  have hrefl : ∀ v ∈ X, r v v := fun v hv => (hc v hv v hv).elim id id
  rcases hc y hy z hz with hyz | hzy
  · exact (h z hz ⟨hy, hyz⟩ ⟨hz, hrefl z hz⟩ ha hb hab).1
  · exact (h y hy ⟨hy, hrefl y hy⟩ ⟨hz, hzy⟩ ha hb hab).1

/-- **Section 3.B** (MWG, p. 44). Under convexity, if `x ∼ y` then the half-half mixture
`½x + ½y` is at least as good as `x` and as `y`. -/
theorem half_mixture_of_prefConvex {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hc : ∀ x ∈ X, ∀ y ∈ X, r x y ∨ r y x)
    (h : PrefConvex X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : Indifferent r x y) :
    r ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧ r ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  have hrefl : ∀ v ∈ X, r v v := fun v hv => (hc v hv v hv).elim id id
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  exact ⟨(h x hx ⟨hx, hrefl x hx⟩ ⟨hy, hxy.2⟩ (by norm_num) (by norm_num) hhalf).2,
    (h y hy ⟨hx, hxy.1⟩ ⟨hy, hrefl y hy⟩ (by norm_num) (by norm_num) hhalf).2⟩

/-- **Definition 3.B.5** (MWG, p. 44): strict convexity strengthens convexity. On a convex
consumption set, a complete, strictly convex preference relation is convex. -/
theorem PrefStrictlyConvex.prefConvex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (h : PrefStrictlyConvex X r) : PrefConvex X r := by
  rw [prefConvex_iff_of_convex hX]
  intro x hx y hy z hz hyx hzx α h0 h1
  rcases eq_or_ne y z with rfl | hne
  · rw [← add_smul, add_sub_cancel, one_smul]
    exact hyx
  rcases h0.lt_or_eq with h0 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · exact (h x hx y hy z hz hyx hzx hne α h0 h1).1
    · simpa using hyx
  · simpa using hzx

/-- **Exercise 3.B.2** (MWG, p. 96). On `X = ℝ^L_+`, a transitive, locally nonsatiated and
weakly monotone (`x ≥ y ⟹ x ≿ y`) preference relation is monotone. -/
theorem exercise_3_B_2 {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (ht : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, ∀ z ∈ nonnegOrthant L,
      r x y → r y z → r x z)
    (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    (hweak : ∀ x ∈ nonnegOrthant L, ∀ y ∈ nonnegOrthant L, y ≤ x → r x y) :
    PrefMonotone (nonnegOrthant L) r := by
  intro x hx y hy hxy
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_of_pos (fun l => y l - x l) fun l => by
    simp only [sub_pos]
    exact hxy l
  obtain ⟨z, hz, hzd, hzs⟩ := hlns x hx ε hε
  have hzy : z ≤ y := by
    intro l
    have h1 := (abs_le.mp ((abs_sub_le_euclidDist z x l).trans hzd)).2
    have h2 := hεle l
    linarith
  exact prefs_strict_of_weak_strict ht hx hy hz (hweak y hy z hz hzy) hzs

/-- The utility `u(x) = x₁ - x₂` of Exercise 3.B.3 (good 2 is a bad). -/
def exercise_3_B_3_utility (x : Fin 2 → ℝ) : ℝ := x 0 - x 1

/-- **Exercise 3.B.3** (MWG, p. 96). A preference relation on `ℝ²_+` that is convex and locally
nonsatiated but not monotone: the one represented by `u(x) = x₁ - x₂`. -/
theorem exercise_3_B_3 :
    PrefConvex (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) ∧
      ¬ PrefMonotone (nonnegOrthant 2) (utilityPref exercise_3_B_3_utility) := by
  have hrep := representsOn_utilityPref (nonnegOrthant 2) exercise_3_B_3_utility
  refine ⟨?_, ?_, ?_⟩
  · rw [prefConvex_iff_of_convex (convex_nonnegOrthant 2)]
    intro x _ y _ z _ hyx hzx α h0 h1
    simp only [utilityPref, exercise_3_B_3_utility, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    nlinarith
  · intro x hx ε hε
    refine ⟨x + Pi.single 0 ε, ?_, ?_, ?_⟩
    · intro l
      fin_cases l <;> simp [hx 0, hx 1, hε.le, add_nonneg]
    · calc euclidDist (x + Pi.single 0 ε) x ≤ Real.sqrt (ε ^ 2) :=
            Real.sqrt_le_sqrt (by simp [Fin.sum_univ_two])
        _ = ε := Real.sqrt_sq hε.le
    · rw [hrep.strict_iff (fun l => by fin_cases l <;> simp [hx 0, hx 1, hε.le, add_nonneg])
        hx]
      simp [exercise_3_B_3_utility, hε]
  · intro h
    have h0 : (0 : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun _ => le_rfl
    have hy : (![1, 3] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have := (h 0 h0 ![1, 3] hy fun l => by fin_cases l <;> norm_num).1
    simp [utilityPref, exercise_3_B_3_utility] at this

/-- The linear utility `u(x) = x₁ + x₂` of Figure 3.B.4. -/
def figure_3_B_4_utility (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- **Figure 3.B.4** (MWG, p. 45). A convex but not strictly convex preference relation on
`ℝ²_+`: the one represented by `u(x) = x₁ + x₂` (its indifference sets are line segments). -/
theorem figure_3_B_4 :
    PrefConvex (nonnegOrthant 2) (utilityPref figure_3_B_4_utility) ∧
      ¬ PrefStrictlyConvex (nonnegOrthant 2) (utilityPref figure_3_B_4_utility) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [prefConvex_iff_of_convex (convex_nonnegOrthant 2)]
    intro x _ y _ z _ hyx hzx α h0 h1
    simp only [utilityPref, figure_3_B_4_utility, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    nlinarith
  · have hy : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have hz : (![0, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
      intro l
      fin_cases l <;> norm_num
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
      intro he
      have := congrFun he 0
      norm_num at this
    have := (h _ hy _ hy _ hz (by simp [utilityPref]) (by simp [utilityPref, figure_3_B_4_utility])
      hne (1 / 2) (by norm_num) (by norm_num)).2
    apply this
    simp [utilityPref, figure_3_B_4_utility]

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean`.

# Mathematical Appendix M.C: concave and quasiconcave functions

MWG, Section M.C, pp. 930-935. Functions are `f : ℝ^N → ℝ` (`Fin N → ℝ`), studied on a convex
domain `A`; the gradient `∇f(x)` is the derivative `f' x : (Fin N → ℝ) →L[ℝ] ℝ`, so that
`∇f(x)·z = f' x z`.

* Definition M.C.1 is Mathlib's `ConcaveOn`/`StrictConcaveOn` (bridges `definition_M_C_1`,
  `definition_M_C_1_strict`); (M.C.2) is finite Jensen; convexity is concavity of `-f`.
* Theorem M.C.1: concavity is the gradient inequality `f(x + z) ≤ f(x) + ∇f(x)·z` (both
  directions; the strict inequality gives strict concavity), with the convex analogue.
  Only differentiability at the points of `A` is used (the book assumes `C¹`).
* Definition M.C.3: quasiconcavity is Mathlib's `QuasiconcaveOn`; strict quasiconcavity and
  quasiconvexity are defined here; (M.C.7) is the minimum form.
* Theorem M.C.3: all three assertions, including sufficiency of (M.C.8) (the book proves only
  necessity), the strict sufficiency, and the strict necessity under `∇f ≠ 0` on an open `A`;
  the cube `x³` shows the gradient condition cannot be dropped.
* Remarks: concave functions are quasiconcave, an increasing function is quasiconcave but need
  not be concave, quasiconcavity (unlike concavity) survives increasing transformations,
  `-x⁴` is strictly concave with zero second derivative at `0` (p. 933).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

variable {N : ℕ}

/-- The derivative of `f` along the line `t ↦ x + t z` at `t = 0` is `∇f(x)·z`. -/
theorem mc_line_hasDerivAt {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ}
    {x : Fin N → ℝ} (hf : HasFDerivAt f f' x) (z : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • z)) (f' z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • z) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) h1

/-- The derivative along the line through `x` at any parameter `t`. -/
theorem mc_line_hasDerivAt_at {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ}
    {x z : Fin N → ℝ} {t : ℝ} (hf : HasFDerivAt f f' (x + t • z)) :
    HasDerivAt (fun s : ℝ => f (x + s • z)) (f' z) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add x
  exact hf.comp_hasDerivAt t h1

/-- A lower bound on all slopes over `(0, 1]` bounds the right derivative at `0`. -/
theorem mc_le_deriv_of_slope {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ t : ℝ, 0 < t → t < 1 → c ≤ (g t - g 0) / t) : c ≤ d := by
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  rw [zero_add, smul_eq_mul, inv_mul_eq_div]
  exact h t ht.1 ht.2

/-- **Definition M.C.1** (MWG, p. 930). `f` is concave on the convex set `A` iff
`f(αx' + (1-α)x) ≥ αf(x') + (1-α)f(x)` for `x, x' ∈ A`, `α ∈ [0, 1]` (Mathlib's `ConcaveOn`). -/
theorem definition_M_C_1 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      α * f x' + (1 - α) * f x ≤ f (α • x' + (1 - α) • x) := by
  constructor
  · intro h x hx x' hx' α h0 h1
    exact h.2 hx' hx h0 (by linarith) (by ring)
  · intro h
    refine ⟨hA, fun x' hx' x hx a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    exact h x hx x' hx' a ha (by linarith)

/-- **Definition M.C.1** (MWG, p. 930), strict concavity: strict inequality for `x' ≠ x` and
`α ∈ (0, 1)` (Mathlib's `StrictConcaveOn`). -/
theorem definition_M_C_1_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    (f : (Fin N → ℝ) → ℝ) :
    StrictConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, x' ≠ x → ∀ α : ℝ, 0 < α → α < 1 →
      α * f x' + (1 - α) * f x < f (α • x' + (1 - α) • x) := by
  constructor
  · intro h x hx x' hx' hne α h0 h1
    exact h.2 hx' hx hne h0 (by linarith) (by ring)
  · intro h
    refine ⟨hA, fun x' hx' x hx hne a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    exact h x hx x' hx' hne a ha (by linarith)

/-- **Equation (M.C.2)** (MWG, p. 931). A concave function satisfies the finite Jensen
inequality `f(∑ αₖ xᵏ) ≥ ∑ αₖ f(xᵏ)` for weights `αₖ ≥ 0` summing to one. -/
theorem equation_M_C_2 {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} (hf : ConcaveOn ℝ A f)
    {K : ℕ} (α : Fin K → ℝ) (xs : Fin K → Fin N → ℝ) (h0 : ∀ k, 0 ≤ α k)
    (h1 : ∑ k, α k = 1) (hmem : ∀ k, xs k ∈ A) :
    ∑ k, α k * f (xs k) ≤ f (∑ k, α k • xs k) :=
  hf.le_map_sum (fun k _ => h0 k) h1 (fun k _ => hmem k)

/-- **Section M.C** (MWG, p. 931). `f` is concave if and only if `-f` is convex. -/
theorem concaveOn_iff_neg_convexOn {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    ConcaveOn ℝ A f ↔ ConvexOn ℝ A (-f) := neg_convexOn_iff.symm

/-- **Theorem M.C.1** (MWG, p. 931), necessity. If `f` is concave on `A` and differentiable at
the points of `A`, then `f(x + z) ≤ f(x) + ∇f(x)·z` whenever `x, x + z ∈ A`. -/
theorem theorem_M_C_1_necessity {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x)
    (hc : ConcaveOn ℝ A f) {x z : Fin N → ℝ} (hx : x ∈ A) (hxz : x + z ∈ A) :
    f (x + z) ≤ f x + f' x z := by
  have hd := mc_line_hasDerivAt (hf x hx) z
  have key : f (x + z) - f x ≤ f' x z := by
    apply mc_le_deriv_of_slope hd
    intro t ht0 ht1
    have hconc := hc.2 hxz hx ht0.le (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    have heq : t • (x + z) + (1 - t) • x = x + t • z := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [zero_smul, add_zero]
    rw [le_div_iff₀ ht0]
    linarith
  linarith

/-- **Theorem M.C.1** (MWG, p. 931), sufficiency (not proved in the book). On a convex set,
the gradient inequality at every point implies concavity. -/
theorem theorem_M_C_1_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ z, x + z ∈ A → f (x + z) ≤ f x + f' x z) : ConcaveOn ℝ A f := by
  refine ⟨hA, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set m := a • x + (1 - a) • y with hm
  have hmA : m ∈ A := hA hx hy ha hb (by ring)
  have h1 := h m hmA (x - m) (by simpa using hx)
  have h2 := h m hmA (y - m) (by simpa using hy)
  simp only [add_sub_cancel] at h1 h2
  have hzero : a • (x - m) + (1 - a) • (y - m) = 0 := by rw [hm]; module
  have hlin : a * f' m (x - m) + (1 - a) * f' m (y - m) = 0 := by
    have := congrArg (f' m) hzero
    simpa [map_add, map_smul] using this
  simp only [smul_eq_mul]
  nlinarith

/-- **Theorem M.C.1** (MWG, p. 931), strict part. If the gradient inequality is strict for
every `z ≠ 0`, then `f` is strictly concave. -/
theorem theorem_M_C_1_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ z, z ≠ 0 → x + z ∈ A → f (x + z) < f x + f' x z) :
    StrictConcaveOn ℝ A f := by
  refine ⟨hA, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set m := a • x + (1 - a) • y with hm
  have hmA : m ∈ A := hA hx hy ha.le hb.le (by ring)
  have hxm : x - m = (1 - a) • (x - y) := by rw [hm]; module
  have hym : y - m = a • (y - x) := by rw [hm]; module
  have hne1 : x - m ≠ 0 := by
    rw [hxm]
    exact smul_ne_zero hb.ne' (sub_ne_zero.mpr hxy)
  have hne2 : y - m ≠ 0 := by
    rw [hym]
    exact smul_ne_zero ha.ne' (sub_ne_zero.mpr hxy.symm)
  have h1 := h m hmA (x - m) hne1 (by simpa using hx)
  have h2 := h m hmA (y - m) hne2 (by simpa using hy)
  simp only [add_sub_cancel] at h1 h2
  have hzero : a • (x - m) + (1 - a) • (y - m) = 0 := by rw [hm]; module
  have hlin : a * f' m (x - m) + (1 - a) * f' m (y - m) = 0 := by
    have := congrArg (f' m) hzero
    simpa [map_add, map_smul] using this
  simp only [smul_eq_mul]
  nlinarith

/-- **Theorem M.C.1** (MWG, p. 931). For `f` differentiable at the points of the convex set
`A`, `f` is concave if and only if `f(x + z) ≤ f(x) + ∇f(x)·z` for all `x, x + z ∈ A`. -/
theorem theorem_M_C_1 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ z, x + z ∈ A → f (x + z) ≤ f x + f' x z :=
  ⟨fun hc _ hx _ hxz => theorem_M_C_1_necessity hf hc hx hxz, theorem_M_C_1_sufficiency hA⟩

/-- **Theorem M.C.1** for convex functions (MWG, p. 932): `f` is convex iff
`f(x + z) ≥ f(x) + ∇f(x)·z` for all `x, x + z ∈ A`. -/
theorem theorem_M_C_1_convex {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ A f ↔ ∀ x ∈ A, ∀ z, x + z ∈ A → f x + f' x z ≤ f (x + z) := by
  have hneg : ∀ x ∈ A, HasFDerivAt (-f) (-f' x) x := fun x hx => (hf x hx).neg
  rw [← neg_concaveOn_iff, theorem_M_C_1 hA hneg]
  constructor
  · intro h x hx z hxz
    have := h x hx z hxz
    simp only [Pi.neg_apply, neg_apply] at this
    linarith
  · intro h x hx z hxz
    have := h x hx z hxz
    simp only [Pi.neg_apply, neg_apply]
    linarith

/-- **Definition M.C.3** (MWG, p. 933). On a convex set, quasiconcavity (Mathlib's
`QuasiconcaveOn`: convex upper contour sets) is condition (M.C.6). -/
theorem definition_M_C_3 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ ∀ t : ℝ, ∀ x ∈ A, ∀ x' ∈ A, t ≤ f x → t ≤ f x' →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → t ≤ f (α • x + (1 - α) • x') := by
  constructor
  · intro h t x hx x' hx' htx htx' α h0 h1
    exact (h t ⟨hx, htx⟩ ⟨hx', htx'⟩ h0 (by linarith) (by ring)).2
  · intro h t x hx x' hx' a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    exact ⟨hA hx.1 hx'.1 ha hb (by ring), h t x hx.1 x' hx'.1 hx.2 hx'.2 a ha (by linarith)⟩

/-- **Definition M.C.3** (MWG, p. 933). `f` is strictly quasiconcave on the convex set `A` if
the concluding inequality of (M.C.6) is strict whenever `x ≠ x'` and `α ∈ (0, 1)`. -/
def StrictlyQuasiconcaveOn (A : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → ℝ) : Prop :=
  Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 → ∀ t : ℝ,
    t ≤ f x → t ≤ f x' → t < f (α • x + (1 - α) • x')

/-- **Definition M.C.3** (MWG, p. 933). `f` is strictly quasiconvex on `A` if `f(x) ≤ t` and
`f(x') ≤ t` imply `f(αx + (1-α)x') < t` for `x ≠ x'` and `α ∈ (0, 1)`. -/
def StrictlyQuasiconvexOn (A : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → ℝ) : Prop :=
  Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 → ∀ t : ℝ,
    f x ≤ t → f x' ≤ t → f (α • x + (1 - α) • x') < t

/-- Strict quasiconcavity in minimum form: `f(αx + (1-α)x') > min {f(x), f(x')}`. -/
theorem strictlyQuasiconcaveOn_iff_min {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    StrictlyQuasiconcaveOn A f ↔ Convex ℝ A ∧ ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ α : ℝ,
      0 < α → α < 1 → min (f x) (f x') < f (α • x + (1 - α) • x') := by
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun x hx x' hx' hne α h0 h1 =>
      h x hx x' hx' hne α h0 h1 _ (min_le_left _ _) (min_le_right _ _)⟩
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' =>
      (le_min ht ht').trans_lt (h x hx x' hx' hne α h0 h1)⟩

/-- **Section M.C** (MWG, p. 933). `f` is quasiconcave iff `-f` is quasiconvex. -/
theorem quasiconcaveOn_iff_neg_quasiconvexOn {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ QuasiconvexOn ℝ A (-f) := by
  constructor
  · intro h r
    have := h (-r)
    convert this using 2
    simp only [Pi.neg_apply, neg_le]
  · intro h r
    have := h (-r)
    convert this using 2
    simp only [Pi.neg_apply, neg_le_neg_iff]

/-- **Section M.C** (MWG, p. 933). `f` is strictly quasiconcave iff `-f` is strictly
quasiconvex. -/
theorem strictlyQuasiconcaveOn_iff_neg {A : Set (Fin N → ℝ)} (f : (Fin N → ℝ) → ℝ) :
    StrictlyQuasiconcaveOn A f ↔ StrictlyQuasiconvexOn A (-f) := by
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    simp only [Pi.neg_apply] at *
    have := h x hx x' hx' hne α h0 h1 (-t) (by linarith) (by linarith)
    linarith
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    have := h x hx x' hx' hne α h0 h1 (-t) (by simp; linarith) (by simp; linarith)
    simp only [Pi.neg_apply] at this
    linarith

/-- **Equation (M.C.7)** (MWG, p. 934). On a convex set, `f` is quasiconcave iff
`f(αx + (1-α)x') ≥ min {f(x), f(x')}`. -/
theorem equation_M_C_7 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) (f : (Fin N → ℝ) → ℝ) :
    QuasiconcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      min (f x) (f x') ≤ f (α • x + (1 - α) • x') := by
  rw [definition_M_C_3 hA]
  constructor
  · intro h x hx x' hx' α h0 h1
    exact h _ x hx x' hx' (min_le_left _ _) (min_le_right _ _) α h0 h1
  · intro h t x hx x' hx' ht ht' α h0 h1
    exact (le_min ht ht').trans (h x hx x' hx' α h0 h1)

/-- **Section M.C** (MWG, p. 934). A concave function is quasiconcave. -/
theorem quasiconcaveOn_of_concaveOn {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) : QuasiconcaveOn ℝ A f := hf.quasiconcaveOn

/-- **Section M.C** (MWG, p. 934). The converse fails: the increasing function `x³` of one
variable is quasiconcave but not concave. -/
theorem quasiconcave_not_concave_cube :
    QuasiconcaveOn ℝ Set.univ (fun x : ℝ => x ^ 3) ∧
      ¬ ConcaveOn ℝ Set.univ (fun x : ℝ => x ^ 3) := by
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).monotone.quasiconcaveOn, fun h => ?_⟩
  have := h.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num at this

/-- **Section M.C** (MWG, p. 934). Quasiconcavity is preserved by increasing transformations. -/
theorem quasiconcaveOn_monotone_comp {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {g : ℝ → ℝ} (hg : Monotone g) (hf : QuasiconcaveOn ℝ A f) :
    QuasiconcaveOn ℝ A (g ∘ f) := hf.monotone_comp hg

/-- **Section M.C** (MWG, p. 934). Concavity is not preserved: `x ↦ x` is concave on `ℝ` but
its increasing transformation `x ↦ x³` is not. -/
theorem concave_not_preserved :
    ConcaveOn ℝ Set.univ (fun x : ℝ => x) ∧ Monotone (fun x : ℝ => x ^ 3) ∧
      ¬ ConcaveOn ℝ Set.univ ((fun x : ℝ => x ^ 3) ∘ fun x : ℝ => x) :=
  ⟨concaveOn_id convex_univ, (Odd.strictMono_pow (by decide : Odd 3)).monotone,
    quasiconcave_not_concave_cube.2⟩

/-- **Section M.C** (MWG, p. 933). `f(x) = -x⁴` is strictly concave, yet its second derivative
vanishes at `0`: negative definiteness of `D²f` is sufficient but not necessary for strict
concavity. -/
theorem neg_pow_four_strictConcave :
    StrictConcaveOn ℝ Set.univ (fun x : ℝ => -x ^ 4) ∧
      deriv (deriv (fun x : ℝ => -x ^ 4)) 0 = 0 := by
  refine ⟨(Even.strictConvexOn_pow (by decide : Even 4) (by norm_num)).neg, ?_⟩
  have h1 : deriv (fun x : ℝ => -x ^ 4) = fun x => -(4 * x ^ 3) := by
    ext x
    simp
  rw [h1]
  simp

/-- The line restriction of `f` to the segment from `x` towards `x'`. -/
theorem mc_segment_point (x x' : Fin N → ℝ) (t : ℝ) :
    x + t • (x' - x) = t • x' + (1 - t) • x := by module

/-- **Theorem M.C.3** (MWG, p. 934), necessity. If `f` is quasiconcave on `A` and
differentiable at `x ∈ A`, then `∇f(x)·(x' - x) ≥ 0` whenever `x' ∈ A` and `f(x') ≥ f(x)`. -/
theorem theorem_M_C_3_necessity {A : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) →L[ℝ] ℝ} (hq : QuasiconcaveOn ℝ A f) {x x' : Fin N → ℝ}
    (hx : x ∈ A) (hx' : x' ∈ A) (hf : HasFDerivAt f f' x) (hle : f x ≤ f x') :
    0 ≤ f' (x' - x) := by
  have hd := mc_line_hasDerivAt hf (x' - x)
  apply mc_le_deriv_of_slope hd
  intro t ht0 ht1
  have hmem := hq (f x) ⟨hx', hle⟩ ⟨hx, le_rfl⟩ ht0.le (by linarith : (0 : ℝ) ≤ 1 - t)
    (by ring)
  rw [← mc_segment_point] at hmem
  simp only [zero_smul, add_zero]
  exact div_nonneg (by linarith [hmem.2]) ht0.le

/-- **Theorem M.C.3** (MWG, p. 934), sufficiency (not proved in the book). If `f` is
differentiable on the convex set `A` and `∇f(x)·(x' - x) ≥ 0` whenever `x, x' ∈ A` and
`f(x') ≥ f(x)`, then `f` is quasiconcave. -/
theorem theorem_M_C_3_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x)
    (h : ∀ x ∈ A, ∀ x' ∈ A, f x ≤ f x' → 0 ≤ f' x (x' - x)) : QuasiconcaveOn ℝ A f := by
  rw [equation_M_C_7 hA]
  intro x hx x' hx' α h0 h1
  -- WLOG `f x' ≤ f x`; reduce to the segment from `y` (the worse endpoint) to `y'`.
  have main : ∀ y ∈ A, ∀ y' ∈ A, f y ≤ f y' → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      f y ≤ f (y + s • (y' - y)) := by
    intro y hy y' hy' hyy' s hs0 hs1
    set φ : ℝ → ℝ := fun t => f (y + t • (y' - y)) with hφ
    have hmemt : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (y' - y) ∈ A := by
      intro t ht
      rw [mc_segment_point]
      exact hA hy' hy ht.1 (by linarith [ht.2]) (by ring)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (f' (y + t • (y' - y)) (y' - y)) t :=
      fun t ht => mc_line_hasDerivAt_at (hf _ (hmemt t ht))
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hφ0 : φ 0 = f y := by simp [hφ]
    by_contra hlt
    push Not at hlt
    -- the last time before `s` at which `φ ≥ f y`
    set S := {t ∈ Set.Icc (0 : ℝ) s | f y ≤ φ t} with hS
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hs0⟩, hφ0.ge⟩
    have hSbdd : BddAbove S := ⟨s, fun t ht => ht.1.2⟩
    set a := sSup S with ha
    have haS : a ∈ S := by
      have hclosed : IsClosed S := by
        have : S = Set.Icc 0 s ∩ φ ⁻¹' Set.Ici (f y) := rfl
        rw [this]
        exact (hcont.mono (Set.Icc_subset_Icc le_rfl hs1)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      exact hclosed.csSup_mem hSne hSbdd
    have has : a < s := by
      rcases haS.1.2.lt_or_eq with h | h
      · exact h
      · exfalso
        have := haS.2
        rw [h] at this
        exact absurd this (not_le.mpr hlt)
    have hlow : ∀ t ∈ Set.Ioc a s, φ t < f y := by
      intro t ht
      by_contra hge
      push Not at hge
      have : t ≤ a := le_csSup hSbdd ⟨⟨haS.1.1.trans ht.1.le, ht.2⟩, hge⟩
      linarith [ht.1]
    -- on `(a, s]`, both comparisons force `φ' = 0`
    have hzero : ∀ t ∈ Set.Ioo a s, HasDerivAt φ 0 t := by
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨haS.1.1.trans ht.1.le, ht.2.le.trans hs1⟩
      have hpt := hmemt t htI
      have hd := hderiv t htI
      have hlt' := hlow t ⟨ht.1, ht.2.le⟩
      have e1 := h _ hpt y hy hlt'.le
      have e2 := h _ hpt y' hy' (hlt'.le.trans hyy')
      have hy1 : y - (y + t • (y' - y)) = (-t) • (y' - y) := by module
      have hy2 : y' - (y + t • (y' - y)) = (1 - t) • (y' - y) := by module
      rw [hy1, map_smul, smul_eq_mul] at e1
      rw [hy2, map_smul, smul_eq_mul] at e2
      have ht0 : 0 < t := lt_of_le_of_lt haS.1.1 ht.1
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hs1
      have hval : f' (y + t • (y' - y)) (y' - y) = 0 := by
        apply le_antisymm
        · nlinarith
        · nlinarith
      rwa [hval] at hd
    have hconst : φ s = φ a := by
      have hcont' : ContinuousOn φ (Set.Icc a s) :=
        hcont.mono (Set.Icc_subset_Icc haS.1.1 hs1)
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ => (0 : ℝ)) has hcont' hzero
      have hsa : s - a ≠ 0 := sub_ne_zero.mpr has.ne'
      rw [eq_div_iff hsa, zero_mul] at hc
      linarith
    have := hlow s ⟨has, le_rfl⟩
    rw [hconst] at this
    exact absurd haS.2 (not_le.mpr this)
  rcases le_total (f x) (f x') with hxx | hxx
  · have := main x hx x' hx' hxx (1 - α) (by linarith) (by linarith)
    rw [mc_segment_point, sub_sub_cancel, add_comm] at this
    exact (min_le_left _ _).trans this
  · have := main x' hx' x hx hxx α h0 h1
    rw [mc_segment_point] at this
    exact (min_le_right _ _).trans this

/-- **Theorem M.C.3** (MWG, p. 934), strict sufficiency. If `∇f(x)·(x' - x) > 0` whenever
`f(x') ≥ f(x)` and `x' ≠ x`, then `f` is strictly quasiconcave. -/
theorem theorem_M_C_3_strict_sufficiency {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ A, ∀ x' ∈ A, x' ≠ x → f x ≤ f x' → 0 < f' x (x' - x)) :
    StrictlyQuasiconcaveOn A f := by
  rw [strictlyQuasiconcaveOn_iff_min]
  refine ⟨hA, fun x hx x' hx' hne α h0 h1 => ?_⟩
  by_contra hle
  push Not at hle
  set z := α • x + (1 - α) • x' with hz
  have hzA : z ∈ A := hA hx hx' h0.le (by linarith) (by ring)
  have hzx : x ≠ z := by
    intro he
    apply hne
    have : (1 - α) • (x - x') = 0 := by
      have : x - z = 0 := sub_eq_zero.mpr he
      rw [hz] at this
      have e : x - (α • x + (1 - α) • x') = (1 - α) • (x - x') := by module
      rw [e] at this
      exact this
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h (by linarith)
    · exact sub_eq_zero.mp h
  have hzx' : x' ≠ z := by
    intro he
    apply hne
    have : α • (x - x') = 0 := by
      have : x' - z = 0 := sub_eq_zero.mpr he
      rw [hz] at this
      have e : x' - (α • x + (1 - α) • x') = (-α) • (x - x') := by module
      rw [e, neg_smul, neg_eq_zero] at this
      exact this
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h h0.ne'
    · exact sub_eq_zero.mp h
  have e1 := h z hzA x hx hzx (hle.trans (min_le_left _ _))
  have e2 := h z hzA x' hx' hzx' (hle.trans (min_le_right _ _))
  have hx1 : x - z = (1 - α) • (x - x') := by rw [hz]; module
  have hx2 : x' - z = (-α) • (x - x') := by rw [hz]; module
  rw [hx1, map_smul, smul_eq_mul] at e1
  rw [hx2, map_smul, smul_eq_mul] at e2
  have hp : 0 < f' z (x - x') := by
    by_contra hn
    push Not at hn
    nlinarith
  nlinarith

/-- **Theorem M.C.3** (MWG, p. 934). For `f` differentiable on the convex set `A`, `f` is
quasiconcave if and only if (M.C.8) holds. -/
theorem theorem_M_C_3 {A : Set (Fin N → ℝ)} (hA : Convex ℝ A) {f : (Fin N → ℝ) → ℝ}
    {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) :
    QuasiconcaveOn ℝ A f ↔ ∀ x ∈ A, ∀ x' ∈ A, f x ≤ f x' → 0 ≤ f' x (x' - x) :=
  ⟨fun hq x hx _ hx' hle => theorem_M_C_3_necessity hq hx hx' (hf x hx) hle,
    theorem_M_C_3_sufficiency hA hf⟩

/-- **Theorem M.C.3** (MWG, p. 934), strict necessity. If `f` is strictly quasiconcave on the
open convex set `A`, differentiable there, and `∇f(x) ≠ 0` on `A`, then
`∇f(x)·(x' - x) > 0` whenever `f(x') ≥ f(x)` and `x' ≠ x`. -/
theorem theorem_M_C_3_strict_necessity {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    {f : (Fin N → ℝ) → ℝ} {f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x ∈ A, HasFDerivAt f (f' x) x) (hne : ∀ x ∈ A, f' x ≠ 0)
    (hs : StrictlyQuasiconcaveOn A f) {x x' : Fin N → ℝ} (hx : x ∈ A) (hx' : x' ∈ A)
    (hxx : x' ≠ x) (hle : f x ≤ f x') : 0 < f' x (x' - x) := by
  have hq : QuasiconcaveOn ℝ A f := by
    rw [equation_M_C_7 hs.1]
    intro y hy y' hy' α h0 h1
    rcases eq_or_ne y y' with rfl | hyy
    · rw [← add_smul, add_sub_cancel, one_smul, min_self]
    rcases h0.lt_or_eq with h0 | rfl
    · rcases h1.lt_or_eq with h1 | rfl
      · exact (hs.2 y hy y' hy' hyy α h0 h1 _ (min_le_left _ _) (min_le_right _ _)).le
      · simp
    · simp
  have hnn := theorem_M_C_3_necessity hq hx hx' (hf x hx) hle
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  set m := (1 / 2 : ℝ) • x' + (1 - 1 / 2 : ℝ) • x with hm
  have hmA : m ∈ A := hs.1 hx' hx (by norm_num) (by norm_num) (by ring)
  have hfm : f x < f m :=
    hs.2 x' hx' x hx hxx (1 / 2) (by norm_num) (by norm_num) (f x) hle le_rfl
  -- a direction in which `∇f(x)` is positive
  obtain ⟨v, hv⟩ : ∃ v, 0 < f' x v := by
    by_contra hall
    push Not at hall
    apply hne x hx
    ext w
    have h1 := hall w
    have h2 := hall (-w)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  -- nearby points still beat `x` and stay in `A`
  have hcont : ContinuousAt f m := (hf m hmA).continuousAt
  have hev : ∀ᶠ δ in nhds (0 : ℝ), m - δ • v ∈ A ∧ f x < f (m - δ • v) := by
    have hpath : Filter.Tendsto (fun δ : ℝ => m - δ • v) (nhds 0) (nhds m) := by
      have : Continuous (fun δ : ℝ => m - δ • v) := by fun_prop
      simpa using this.tendsto 0
    exact (hpath.eventually (hAo.mem_nhds hmA)).and
      (hpath.eventually (hcont.eventually (lt_mem_nhds hfm)))
  obtain ⟨δ, hδ, hδpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have hδ0 : 0 < δ := hδpos
  have hge := theorem_M_C_3_necessity hq hx hδ.1 (hf x hx) hδ.2.le
  have hdecomp : m - δ • v - x = (1 / 2 : ℝ) • (x' - x) - δ • v := by rw [hm]; module
  rw [hdecomp, map_sub, map_smul, map_smul, ← hzero, smul_eq_mul, smul_eq_mul] at hge
  nlinarith

/-- **Theorem M.C.3** (MWG, p. 934): the condition `∇f(x) ≠ 0` cannot be dropped. `f(x) = x³`
is strictly quasiconcave on `ℝ`, `f'(0) = 0`, and `f'(0)·(x' - 0) = 0` although `f(1) ≥ f(0)`. -/
theorem theorem_M_C_3_cube :
    (∀ x x' : ℝ, x ≠ x' → ∀ α : ℝ, 0 < α → α < 1 →
      min (x ^ 3) (x' ^ 3) < (α * x + (1 - α) * x') ^ 3) ∧
      HasDerivAt (fun x : ℝ => x ^ 3) 0 0 ∧ (0 : ℝ) ^ 3 ≤ 1 ^ 3 := by
  refine ⟨fun x x' hne α h0 h1 => ?_, by simpa using hasDerivAt_pow 3 (0 : ℝ), by norm_num⟩
  have hmono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left (hmono h).le]
    exact hmono (by nlinarith)
  · rw [min_eq_right (hmono h).le]
    exact hmono (by nlinarith)

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Strict preference and indifference

Kreps I, §1.4, Propositions 1.9-1.10, pp. 9-10, and Problem 1.9, p. 26.
The two presentations of rational preference are equivalent: complete, transitive
weak preference, or asymmetric, negatively transitive strict preference.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} {r : X → X → Prop}

/-- A strict preference cannot run both ways. -/
def AsymmetricPref (s : X → X → Prop) : Prop := ∀ x y, s x y → ¬s y x

/-- The book's disjunctive formulation of negative transitivity. -/
def NegativelyTransitive (s : X → X → Prop) : Prop :=
  ∀ x y z, s x y → s z y ∨ s x z

/-- Recover weak preference by denying the reversed strict preference. -/
def WeakFromStrict (s : X → X → Prop) (x y : X) : Prop := ¬s y x

/-- Recover indifference when neither strict comparison holds. -/
def IndifferenceFromStrict (s : X → X → Prop) (x y : X) : Prop :=
  ¬s x y ∧ ¬s y x

/-- **Proposition 1.9a**, p. 9. -/
theorem proposition_1_9a (hc : Complete r) (x y : X) : Strict r x y ↔ ¬r y x :=
  ⟨And.right, fun h => ⟨(hc x y).resolve_right h, h⟩⟩

/-- **Proposition 1.9b**, p. 9. No completeness assumption is needed. -/
theorem proposition_1_9b (r : X → X → Prop) : AsymmetricPref (Strict r) :=
  fun _ _ hxy hyx => hxy.2 hyx.1

/-- First half of **Proposition 1.9g**, p. 9. -/
theorem strict_weak_trans (ht : TransitivePref r) {x y z : X}
    (hxy : Strict r x y) (hyz : r y z) : Strict r x z :=
  ⟨ht x y z hxy.1 hyz, fun hzx => hxy.2 (ht y z x hyz hzx)⟩

/-- Second half of **Proposition 1.9g**, p. 9. -/
theorem weak_strict_trans (ht : TransitivePref r) {x y z : X}
    (hxy : r x y) (hyz : Strict r y z) : Strict r x z :=
  ⟨ht x y z hxy hyz.1, fun hzx => hyz.2 (ht z x y hzx hxy)⟩

/-- **Proposition 1.9c**, p. 9. -/
theorem proposition_1_9c (hr : Rational r) : NegativelyTransitive (Strict r) := by
  intro x y z hxy
  by_cases hzy : Strict r z y
  · exact Or.inl hzy
  · right
    have hyz : r y z := by
      by_contra h
      exact hzy ((proposition_1_9a hr.1 z y).mpr h)
    exact strict_weak_trans hr.2 hxy hyz

/-- **Proposition 1.9d**, p. 9: reflexivity of indifference. -/
theorem proposition_1_9d (hc : Complete r) (x : X) : Indifferent r x x :=
  ⟨complete_refl hc x, complete_refl hc x⟩

/-- **Proposition 1.9e**, p. 9: symmetry of indifference. -/
theorem proposition_1_9e {x y : X} (hxy : Indifferent r x y) : Indifferent r y x :=
  ⟨hxy.2, hxy.1⟩

/-- **Proposition 1.9f**, p. 9: transitivity of indifference. -/
theorem proposition_1_9f (ht : TransitivePref r) {x y z : X}
    (hxy : Indifferent r x y) (hyz : Indifferent r y z) : Indifferent r x z :=
  ⟨ht x y z hxy.1 hyz.1, ht z y x hyz.2 hxy.2⟩

/-- **Proposition 1.9g**, p. 9: both mixed transitivity statements. -/
theorem proposition_1_9g (ht : TransitivePref r) (x y z : X) :
    (Strict r x y → r y z → Strict r x z) ∧
      (r x y → Strict r y z → Strict r x z) :=
  ⟨fun hxy hyz => strict_weak_trans ht hxy hyz,
    fun hxy hyz => weak_strict_trans ht hxy hyz⟩

/-- **Proposition 1.9h**, p. 9: transitivity of strict preference. -/
theorem proposition_1_9h (ht : TransitivePref r) : TransitivePref (Strict r) :=
  fun _ _ _ hxy hyz => strict_weak_trans ht hxy hyz.1

/-- **Proposition 1.10**, p. 10: reconstruction, including both recovered relations. -/
theorem proposition_1_10 {s : X → X → Prop}
    (ha : AsymmetricPref s) (hn : NegativelyTransitive s) :
    Rational (WeakFromStrict s) ∧
      Strict (WeakFromStrict s) = s ∧
      Indifferent (WeakFromStrict s) = IndifferenceFromStrict s := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    by_cases h : s y x
    · exact Or.inr (ha y x h)
    · exact Or.inl h
  · intro x y z hxy hyz hzx
    exact (hn z x y hzx).elim hxy hyz
  · funext x y
    apply propext
    change (¬s y x ∧ ¬¬s x y) ↔ s x y
    exact ⟨fun h => not_not.mp h.2, fun h => ⟨ha x y h, not_not.mpr h⟩⟩
  · funext x y
    exact propext and_comm

/-- **Problem 1.9**, p. 26: the reconstructed weak relation is complete and transitive. -/
theorem problem_1_9 {s : X → X → Prop}
    (ha : AsymmetricPref s) (hn : NegativelyTransitive s) :
    Rational (WeakFromStrict s) ∧
      Strict (WeakFromStrict s) = s ∧
      Indifferent (WeakFromStrict s) = IndifferenceFromStrict s :=
  proposition_1_10 ha hn

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Countable utility representation

Kreps I, §1.5, Propositions 1.11-1.12, pp. 10-12. Positive summable weights on a
countable separating subset give a utility representation. Conversely, rational
interval witnesses, together with attained minima above rational cutoffs, provide a
countable separating subset of any represented preference. This is the book's
countability argument with the gap case expressed without infimum notation.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} {r : X → X → Prop}

/-- The separating-subset condition in **Proposition 1.12**, p. 11. -/
def OrderSeparating (r : X → X → Prop) (D : Set X) : Prop :=
  ∀ x y, Strict r x y → ∃ z ∈ D, r x z ∧ Strict r z y

/-- Every countable type has strictly positive summable real weights. -/
theorem exists_positive_summable (Y : Type*) [Countable Y] :
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ Summable w := by
  let := Encodable.ofCountable Y
  exact ⟨fun y => (1 / 2 : ℝ) ^ Encodable.encode y,
    fun _ => pow_pos (by norm_num) _, summable_geometric_two_encode⟩

/-- Sum the weights of separating alternatives no better than `x`. -/
noncomputable def WeightedUtility (r : X → X → Prop) (D : Set X)
    (w : D → ℝ) (x : X) : ℝ := ∑' z : D, {z : D | r x z}.indicator w z

/-- Termwise comparison of weighted no-better-than sets. -/
theorem weightedTerm_le {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (ht : TransitivePref r) {x y : X} (hxy : r x y) (z : D) :
    {z : D | r y z}.indicator w z ≤ {z : D | r x z}.indicator w z := by
  classical
  change (if r y z then w z else 0) ≤ if r x z then w z else 0
  by_cases hy : r y z
  · have hx := ht x y z hxy hy
    simp [hy, hx]
  · simp only [hy, ite_false]
    split_ifs
    · exact (hw z).le
    · exact le_rfl

/-- Weak preference increases the weighted sum. -/
theorem weightedUtility_mono {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (ht : TransitivePref r) {x y : X} (hxy : r x y) :
    WeightedUtility r D w y ≤ WeightedUtility r D w x :=
  Summable.tsum_le_tsum (weightedTerm_le hw ht hxy)
    (hs.indicator _) (hs.indicator _)

/-- A separating witness makes the increase in utility strict. -/
theorem weightedUtility_strict {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (ht : TransitivePref r) (hD : OrderSeparating r D)
    {x y : X} (hxy : Strict r x y) :
    WeightedUtility r D w y < WeightedUtility r D w x := by
  classical
  obtain ⟨z, hzD, hxz, hzy⟩ := hD x y hxy
  let zi : D := ⟨z, hzD⟩
  have hzi : {z : D | r y z}.indicator w zi < {z : D | r x z}.indicator w zi := by
    change (if r y z then w zi else 0) < if r x z then w zi else 0
    simp only [hzy.2, ite_false, hxz, ite_true]
    exact hw zi
  exact Summable.tsum_lt_tsum (weightedTerm_le hw ht hxy.1) hzi
    (hs.indicator _) (hs.indicator _)

/-- A positive weighted sum on a separating set represents rational preferences. -/
theorem weightedUtility_represents {D : Set X} {w : D → ℝ} (hw : ∀ z, 0 < w z)
    (hs : Summable w) (hr : Rational r) (hD : OrderSeparating r D) :
    Represents (WeightedUtility r D w) r := by
  intro x y
  constructor
  · exact weightedUtility_mono hw hs hr.2
  · intro h
    by_contra hxy
    have hstrict : Strict r y x := ⟨(hr.1 x y).resolve_left hxy, hxy⟩
    exact (not_lt_of_ge h) (weightedUtility_strict hw hs hr.2 hD hstrict)

/-- The sufficient direction of **Proposition 1.12**, p. 11. -/
theorem represents_of_countable_separating (hr : Rational r) {D : Set X}
    (hc : D.Countable) (hD : OrderSeparating r D) : ∃ u : X → ℝ, Represents u r := by
  let : Countable D := hc.to_subtype
  obtain ⟨w, hw, hs⟩ := exists_positive_summable D
  exact ⟨WeightedUtility r D w, weightedUtility_represents hw hs hr hD⟩

/-- **Proposition 1.11**, pp. 10-11: every rational countable preference is representable. -/
theorem proposition_1_11 [Countable X] (hr : Rational r) :
    ∃ u : X → ℝ, Represents u r := by
  apply represents_of_countable_separating hr (Set.to_countable Set.univ)
  exact fun x y hxy => ⟨x, Set.mem_univ x, complete_refl hr.1 x, hxy⟩

/-- A representing utility also represents the strict comparison by strict inequality. -/
theorem strict_iff_utility_lt {u : X → ℝ} (hu : Represents u r) (x y : X) :
    Strict r x y ↔ u y < u x := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hle => h.2 ((hu y x).mpr hle))
  · intro h
    exact ⟨(hu x y).mpr h.le, fun hyx => (not_le_of_gt h) ((hu y x).mp hyx)⟩

/-- The necessary direction of **Proposition 1.12**, p. 12, including gaps in the range. -/
theorem countable_separating_of_represents {u : X → ℝ} (hu : Represents u r) :
    ∃ D : Set X, D.Countable ∧ OrderSeparating r D := by
  classical
  let I := {p : ℚ × ℚ // ∃ z : X, (p.1 : ℝ) < u z ∧ u z < (p.2 : ℝ)}
  let f : I → X := fun i => Classical.choose i.property
  have hf (i : I) : (i.val.1 : ℝ) < u (f i) ∧ u (f i) < (i.val.2 : ℝ) :=
    Classical.choose_spec i.property
  let J := {q : ℚ // ∃ z : X, (q : ℝ) < u z ∧ ∀ y, (q : ℝ) < u y → u z ≤ u y}
  let g : J → X := fun j => Classical.choose j.property
  have hg (j : J) : (j.val : ℝ) < u (g j) ∧
      ∀ y, (j.val : ℝ) < u y → u (g j) ≤ u y :=
    Classical.choose_spec j.property
  refine ⟨Set.range f ∪ Set.range g,
    (Set.countable_range f).union (Set.countable_range g), ?_⟩
  intro x y hxy
  have hlt := (strict_iff_utility_lt hu x y).mp hxy
  obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hlt
  by_cases hgap : ∃ z : X, (q : ℝ) < u z ∧ u z < u x
  · obtain ⟨z, hqz, hzx⟩ := hgap
    obtain ⟨t, hzt, htx⟩ := exists_rat_btwn hzx
    let i : I := ⟨(q, t), z, hqz, hzt⟩
    refine ⟨f i, Or.inl ⟨i, rfl⟩, (hu x (f i)).mpr ?_,
      (strict_iff_utility_lt hu (f i) y).mpr ?_⟩
    · exact ((hf i).2.trans htx).le
    · exact hyq.trans (hf i).1
  · have hmin : ∀ z : X, (q : ℝ) < u z → u x ≤ u z := by
      intro z hqz
      exact le_of_not_gt (fun hzx => hgap ⟨z, hqz, hzx⟩)
    let j : J := ⟨q, x, hqx, hmin⟩
    refine ⟨g j, Or.inr ⟨j, rfl⟩, (hu x (g j)).mpr ((hg j).2 x hqx),
      (strict_iff_utility_lt hu (g j) y).mpr ?_⟩
    exact hyq.trans (hg j).1

/-- **Proposition 1.12**, pp. 11-12: the full countable-subset criterion. -/
theorem proposition_1_12 (hr : Rational r) :
    (∃ u : X → ℝ, Represents u r) ↔ ∃ D : Set X, D.Countable ∧ OrderSeparating r D := by
  constructor
  · rintro ⟨u, hu⟩
    exact countable_separating_of_represents hu
  · rintro ⟨D, hc, hD⟩
    exact represents_of_countable_separating hr hc hD

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Continuous preferences

Kreps I, Definition 1.13 and Proposition 1.14, pp. 13-14; Problem 1.11.
Continuity is expressed by openness of the strict graph. The metric characterization
uses exactly the common-radius condition in the definition. The contour results hold
on any topological space; the sequence equivalences require a sequential space.
-/

open Filter Topology

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} {r : X → X → Prop}

/-- The upper weak contour, denoted NWT in the book. -/
def NoWorseThan (r : X → X → Prop) (x : X) : Set X := {y | r y x}

/-- The strict upper contour, denoted SBT in the book. -/
def StrictlyBetterThan (r : X → X → Prop) (x : X) : Set X := {y | Strict r y x}

/-- The strict lower contour, denoted SWT in the book. -/
def StrictlyWorseThan (r : X → X → Prop) (x : X) : Set X := {y | Strict r x y}

/-- Topological form of **Definition 1.13**, without bundling rationality. -/
def ContinuousPreference [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  IsOpen {p : X × X | Strict r p.1 p.2}

/-- The common-radius condition in **Definition 1.13**, p. 13. -/
def MetricContinuousPreference [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x y, Strict r x y → ∃ ε > 0, ∀ x' y',
    dist x' x < ε → dist y' y < ε → Strict r x' y'

/-- The graph definition agrees with the book's metric definition. -/
theorem continuousPreference_iff_metric [PseudoMetricSpace X] :
    ContinuousPreference r ↔ MetricContinuousPreference r := by
  constructor
  · intro h x y hxy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h (x, y) hxy
    refine ⟨ε, hε, fun x' y' hx hy => hball (show (x', y') ∈ Metric.ball (x, y) ε from ?_)⟩
    change max (dist x' x) (dist y' y) < ε
    exact max_lt hx hy
  · intro h
    apply Metric.isOpen_iff.mpr
    rintro ⟨x, y⟩ hxy
    obtain ⟨ε, hε, hball⟩ := h x y hxy
    refine ⟨ε, hε, ?_⟩
    rintro ⟨x', y'⟩ hdist
    change max (dist x' x) (dist y' y) < ε at hdist
    exact hball x' y' (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2

/-- A continuous real utility induces a continuous preference. -/
theorem continuousPreference_of_continuous_utility [TopologicalSpace X]
    {u : X → ℝ} (hu : Continuous u) : ContinuousPreference (UtilityPref u) := by
  have heq : {p : X × X | Strict (UtilityPref u) p.1 p.2} =
      {p : X × X | u p.2 < u p.1} := by
    ext p
    exact lt_iff_le_not_ge.symm
  change IsOpen {p : X × X | Strict (UtilityPref u) p.1 p.2}
  rw [heq]
  exact isOpen_lt (hu.comp continuous_snd) (hu.comp continuous_fst)

/-- **Proposition 1.14c**, stated as a property of all weak contours. -/
def ClosedContours [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, IsClosed (NoBetterThan r x) ∧ IsClosed (NoWorseThan r x)

/-- **Proposition 1.14d**, stated as a property of all strict contours. -/
def OpenStrictContours [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, IsOpen (StrictlyBetterThan r x) ∧ IsOpen (StrictlyWorseThan r x)

/-- Strict graph continuity implies openness of each strict contour. -/
theorem continuousPreference_openStrictContours [TopologicalSpace X]
    (h : ContinuousPreference r) : OpenStrictContours r := by
  intro x
  exact ⟨h.preimage (continuous_id.prodMk continuous_const),
    h.preimage (continuous_const.prodMk continuous_id)⟩

/-- Closed weak contours and open strict contours are complementary descriptions. -/
theorem closedContours_iff_openStrictContours [TopologicalSpace X] (hc : Complete r) :
    ClosedContours r ↔ OpenStrictContours r := by
  have hu (x : X) : StrictlyBetterThan r x = (NoBetterThan r x)ᶜ := by
    ext y
    exact proposition_1_9a hc y x
  have hl (x : X) : StrictlyWorseThan r x = (NoWorseThan r x)ᶜ := by
    ext y
    exact proposition_1_9a hc x y
  constructor
  · intro h x
    exact ⟨hu x ▸ (h x).1.isOpen_compl, hl x ▸ (h x).2.isOpen_compl⟩
  · intro h x
    constructor
    · have hh := (h x).1.isClosed_compl
      simpa only [hu x, compl_compl] using hh
    · have hh := (h x).2.isClosed_compl
      simpa only [hl x, compl_compl] using hh

/-- Open strict contours imply joint continuity for a complete, transitive preference. -/
theorem openStrictContours_continuousPreference [TopologicalSpace X] (hr : Rational r)
    (h : OpenStrictContours r) : ContinuousPreference r := by
  apply isOpen_prod_iff.mpr
  intro x y hxy
  by_cases hm : ∃ z, Strict r x z ∧ Strict r z y
  · obtain ⟨z, hxz, hzy⟩ := hm
    refine ⟨StrictlyBetterThan r z, StrictlyWorseThan r z,
      (h z).1, (h z).2, hxz, hzy, ?_⟩
    intro p hp
    exact strict_weak_trans hr.2 hp.1 hp.2.1
  · refine ⟨StrictlyBetterThan r y, StrictlyWorseThan r x,
      (h y).1, (h x).2, hxy, hxy, ?_⟩
    intro p hp
    apply (proposition_1_9a hr.1 p.1 p.2).mpr
    intro hrev
    exact hm ⟨p.1, strict_weak_trans hr.2 hp.2 hrev, hp.1⟩

/-- **Proposition 1.14c**, both directions. -/
theorem proposition_1_14c [TopologicalSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ ClosedContours r :=
  ⟨fun h => (closedContours_iff_openStrictContours hr.1).mpr
    (continuousPreference_openStrictContours h),
    fun h => openStrictContours_continuousPreference hr
      ((closedContours_iff_openStrictContours hr.1).mp h)⟩

/-- **Proposition 1.14d**, both directions. -/
theorem proposition_1_14d [TopologicalSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ OpenStrictContours r :=
  ⟨continuousPreference_openStrictContours, openStrictContours_continuousPreference hr⟩

/-- **Proposition 1.14a**: both weak comparisons are preserved in a sequence limit. -/
def SequenceWeakContinuity [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ (u : ℕ → X) x y, Tendsto u atTop (𝓝 x) →
    ((∀ n, r (u n) y) → r x y) ∧ ((∀ n, r y (u n)) → r y x)

/-- **Proposition 1.14b**: both strict comparisons eventually hold along a convergent sequence. -/
def SequenceStrictContinuity [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ (u : ℕ → X) x y, Tendsto u atTop (𝓝 x) →
    (Strict r x y → ∀ᶠ n in atTop, Strict r (u n) y) ∧
      (Strict r y x → ∀ᶠ n in atTop, Strict r y (u n))

/-- **Proposition 1.14a**, both directions, on every sequential space. -/
theorem proposition_1_14a [TopologicalSpace X] [SequentialSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ SequenceWeakContinuity r := by
  rw [proposition_1_14c hr]
  constructor
  · intro h u x y ht
    exact ⟨fun hn => (h y).2.mem_of_tendsto ht (Eventually.of_forall hn),
      fun hn => (h y).1.mem_of_tendsto ht (Eventually.of_forall hn)⟩
  · intro h y
    constructor
    · apply isSeqClosed_iff_isClosed.mp
      intro u x hn ht
      exact (h u x y ht).2 hn
    · apply isSeqClosed_iff_isClosed.mp
      intro u x hn ht
      exact (h u x y ht).1 hn

/-- **Proposition 1.14b**, both directions, on every sequential space. -/
theorem proposition_1_14b [TopologicalSpace X] [SequentialSpace X] (hr : Rational r) :
    ContinuousPreference r ↔ SequenceStrictContinuity r := by
  constructor
  · intro h u x y ht
    have ho := continuousPreference_openStrictContours h
    exact ⟨fun hxy => ht ((ho y).1.mem_nhds hxy),
      fun hyx => ht ((ho y).2.mem_nhds hyx)⟩
  · intro h
    apply (proposition_1_14a hr).mpr
    intro u x y ht
    constructor
    · intro hn
      by_contra hxy
      obtain ⟨n, hny⟩ := ((h u x y ht).2 ((proposition_1_9a hr.1 y x).mpr hxy)).exists
      exact hny.2 (hn n)
    · intro hn
      by_contra hyx
      obtain ⟨n, hny⟩ := ((h u x y ht).1 ((proposition_1_9a hr.1 x y).mpr hyx)).exists
      exact hny.2 (hn n)

/-- **Problem 1.11**: all four characterizations, including the definition's metric form. -/
theorem problem_1_11 [PseudoMetricSpace X] (hr : Rational r) :
    (MetricContinuousPreference r ↔ SequenceWeakContinuity r) ∧
      (MetricContinuousPreference r ↔ SequenceStrictContinuity r) ∧
      (MetricContinuousPreference r ↔ ClosedContours r) ∧
      (MetricContinuousPreference r ↔ OpenStrictContours r) :=
  ⟨continuousPreference_iff_metric.symm.trans (proposition_1_14a hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14b hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14c hr),
    continuousPreference_iff_metric.symm.trans (proposition_1_14d hr)⟩

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Utility representation on the nonnegative orthant

Kreps I, Proposition 1.15, pp. 14-15. Connectedness supplies an intermediate
strict preference, and a countable dense subset supplies the separator required
by Proposition 1.12. This uses the alternative topological argument invited on p. 15.
The conclusion asserts a utility representation, without claiming its continuity.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- In a connected domain, a continuous preference has no adjacent strict ranks. -/
theorem exists_strict_between [PreconnectedSpace X] (hr : Rational r)
    (hc : ContinuousPreference r) {x y : X} (hxy : Strict r x y) :
    ∃ z, Strict r x z ∧ Strict r z y := by
  have ho := continuousPreference_openStrictContours hc
  have hcover : Set.univ ⊆ StrictlyWorseThan r x ∪ StrictlyBetterThan r y := by
    intro z _
    by_cases hxz : Strict r x z
    · exact Or.inl hxz
    · right
      have hzx : r z x := by
        by_contra h
        exact hxz ((proposition_1_9a hr.1 x z).mpr h)
      exact weak_strict_trans hr.2 hzx hxy
  obtain ⟨z, _, hxz, hzy⟩ := isPreconnected_univ
    (StrictlyWorseThan r x) (StrictlyBetterThan r y) (ho x).2 (ho y).1 hcover
      ⟨y, Set.mem_univ y, hxy⟩ ⟨x, Set.mem_univ x, hxy⟩
  exact ⟨z, hxz, hzy⟩

/-- A dense subset separates all strict comparisons on a connected domain. -/
theorem dense_orderSeparating [PreconnectedSpace X] (hr : Rational r)
    (hc : ContinuousPreference r) {D : Set X} (hD : Dense D) : OrderSeparating r D := by
  intro x y hxy
  obtain ⟨z, hxz, hzy⟩ := exists_strict_between hr hc hxy
  have ho := continuousPreference_openStrictContours hc
  obtain ⟨d, hd, hxd, hdy⟩ := hD.exists_mem_open ((ho x).2.inter (ho y).1) ⟨z, hxz, hzy⟩
  exact ⟨d, hd, hxd.1, hdy⟩

/-- General form of the countable-dense-set argument for Proposition 1.15. -/
theorem represents_of_continuous_connected [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : X → ℝ, Represents u r := by
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense X
  exact represents_of_countable_separating hr hcount (dense_orderSeparating hr hc hdense)

/-- The book's commodity domain, with its relative finite-dimensional topology. -/
abbrev NonnegativeOrthant (k : ℕ) := {x : Fin k → ℝ // 0 ≤ x}

/-- **Proposition 1.15**, pp. 14-15, for every finite number of commodities. -/
theorem proposition_1_15 (k : ℕ) {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r := by
  let : PreconnectedSpace (NonnegativeOrthant k) :=
    isPreconnected_iff_preconnectedSpace.mp
      (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)).isPreconnected
  exact represents_of_continuous_connected hr hc

/-- Proposition 1.15 with the common-radius continuity hypothesis from Definition 1.13. -/
theorem proposition_1_15_metric (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hr : Rational r) (hc : MetricContinuousPreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r :=
  proposition_1_15 k hr (continuousPreference_iff_metric.mpr hc)

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean`.

# Monotonicity and insatiability

Kreps I, Section 2.1, pp. 31-32: Definitions 2.1 and 2.3, Proposition 2.2,
and the positive implications in Problem 2.6. Coordinatewise strict increases
are kept distinct from a weak increase with at least one strict coordinate.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} {r : X → X → Prop}

/-- **Definition 2.1:** coordinatewise increases are weak preference improvements. -/
def MonotonePreference [PartialOrder X] (r : X → X → Prop) : Prop :=
  ∀ x y, y ≤ x → r x y

/-- **Definition 2.1:** a distinct weakly larger bundle is strictly preferred. -/
def StrictlyMonotonePreference [PartialOrder X] (r : X → X → Prop) : Prop :=
  ∀ x y, y ≤ x → x ≠ y → Strict r x y

/-- The intermediate condition on p. 32 requires a strict increase in every coordinate. -/
def StrictAllIncreasePreference {k : ℕ}
    (r : NonnegativeOrthant k → NonnegativeOrthant k → Prop) : Prop :=
  ∀ x y, (∀ j, y.val j < x.val j) → Strict r x y

/-- **Definition 2.3a:** every bundle has a strictly better alternative. -/
def GloballyInsatiable (r : X → X → Prop) : Prop := ∀ x, ∃ y, Strict r y x

/-- **Definition 2.3b:** a strict improvement exists at distance at most every positive radius. -/
def LocallyInsatiable [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ Strict r y x

/-- **Proposition 2.2**, first equivalence. -/
theorem proposition_2_2_monotone [PartialOrder X] {u : X → ℝ} (hu : Represents u r) :
    MonotonePreference r ↔ Monotone u := by
  constructor
  · intro h x y hxy
    exact (hu y x).mp (h y x hxy)
  · intro h x y hyx
    exact (hu x y).mpr (h hyx)

/-- **Proposition 2.2**, second equivalence. -/
theorem proposition_2_2_strict [PartialOrder X] {u : X → ℝ} (hu : Represents u r) :
    StrictlyMonotonePreference r ↔ StrictMono u := by
  constructor
  · intro h x y hxy
    exact (strict_iff_utility_lt hu y x).mp (h y x hxy.le (ne_of_gt hxy))
  · intro h x y hyx hne
    exact (strict_iff_utility_lt hu x y).mpr (h (lt_of_le_of_ne hyx hne.symm))

/-- The universal quantifier emphasized after Proposition 2.2 and in Problem 2.1. -/
theorem monotone_all_representations [PartialOrder X] (hr : MonotonePreference r) :
    ∀ u : X → ℝ, Represents u r → Monotone u :=
  fun _ hu => (proposition_2_2_monotone hu).mp hr

/-- Existence of one nondecreasing representation suffices for monotone preference. -/
theorem monotone_of_some_representation [PartialOrder X]
    (h : ∃ u : X → ℝ, Represents u r ∧ Monotone u) : MonotonePreference r := by
  obtain ⟨u, hu, hm⟩ := h
  exact (proposition_2_2_monotone hu).mpr hm

/-- Every representation of strictly monotone preference is strictly increasing. -/
theorem strict_all_representations [PartialOrder X] (hr : StrictlyMonotonePreference r) :
    ∀ u : X → ℝ, Represents u r → StrictMono u :=
  fun _ hu => (proposition_2_2_strict hu).mp hr

/-- Existence of one strictly increasing representation suffices. -/
theorem strict_of_some_representation [PartialOrder X]
    (h : ∃ u : X → ℝ, Represents u r ∧ StrictMono u) : StrictlyMonotonePreference r := by
  obtain ⟨u, hu, hm⟩ := h
  exact (proposition_2_2_strict hu).mpr hm

/-- Rational strictly monotone preferences are monotone, including equality of bundles. -/
theorem strictlyMonotone_monotone [PartialOrder X] (hc : Complete r)
    (hs : StrictlyMonotonePreference r) : MonotonePreference r := by
  intro x y hyx
  by_cases hxy : x = y
  · subst y
    exact complete_refl hc x
  · exact (hs x y hyx hxy).1

/-- A strict coordinatewise increase is a nontrivial weak increase in positive dimension. -/
theorem strictlyMonotone_strictAllIncrease {k : ℕ} (hk : 0 < k)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hs : StrictlyMonotonePreference r) : StrictAllIncreasePreference r := by
  intro x y hxy
  refine hs x y (fun j => (hxy j).le) ?_
  intro he
  have h := hxy ⟨0, hk⟩
  rw [he] at h
  exact (lt_irrefl _ h)

/-- The closed-radius definition is equivalent to using open balls. -/
theorem locallyInsatiable_iff_open [PseudoMetricSpace X] :
    LocallyInsatiable r ↔ ∀ x, ∀ ε > 0, ∃ y, dist y x < ε ∧ Strict r y x := by
  constructor
  · intro h x ε hε
    obtain ⟨y, hy, hr⟩ := h x (ε / 2) (by positivity)
    exact ⟨y, lt_of_le_of_lt hy (by linarith), hr⟩
  · intro h x ε hε
    obtain ⟨y, hy, hr⟩ := h x ε hε
    exact ⟨y, hy.le, hr⟩

/-- Local insatiability implies global insatiability. -/
theorem locallyInsatiable_global [PseudoMetricSpace X] (h : LocallyInsatiable r) :
    GloballyInsatiable r := by
  intro x
  obtain ⟨y, _, hy⟩ := h x 1 zero_lt_one
  exact ⟨y, hy⟩

/-- Insatiability in terms of any representing utility, as observed on p. 32. -/
theorem globallyInsatiable_iff_utility {u : X → ℝ} (hu : Represents u r) :
    GloballyInsatiable r ↔ ∀ x, ∃ y, u x < u y := by
  simp only [GloballyInsatiable, strict_iff_utility_lt hu]

/-- The corresponding local numerical restatement. -/
theorem locallyInsatiable_iff_utility [PseudoMetricSpace X] {u : X → ℝ}
    (hu : Represents u r) :
    LocallyInsatiable r ↔ ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ u x < u y := by
  simp only [LocallyInsatiable, strict_iff_utility_lt hu]

/-- Add the same positive amount to every component. -/
def RaisedBundle {k : ℕ} (x : NonnegativeOrthant k) (δ : ℝ) (hδ : 0 ≤ δ) :
    NonnegativeOrthant k := ⟨fun j => x.val j + δ, fun j => add_nonneg (x.property j) hδ⟩

/-- In the finite-product metric, the common coordinate increase bounds the distance. -/
theorem raisedBundle_dist_le {k : ℕ} (x : NonnegativeOrthant k) {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (RaisedBundle x δ hδ) x ≤ δ := by
  change dist (fun j => x.val j + δ) x.val ≤ δ
  apply (dist_pi_le_iff hδ).mpr
  intro j
  simp [abs_of_nonneg hδ]

/-- **Problem 2.6:** strict all-coordinate improvement gives LNS without continuity. -/
theorem strictAllIncrease_locallyInsatiable {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hs : StrictAllIncreasePreference r) : LocallyInsatiable r := by
  intro x ε hε
  refine ⟨RaisedBundle x ε hε.le, raisedBundle_dist_le x hε.le, ?_⟩
  apply hs
  intro j
  change x.val j < x.val j + ε
  linarith

/-- Monotonicity and LNS give strict all-coordinate improvement without continuity. -/
theorem monotone_locallyInsatiable_strictAllIncrease {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hm : MonotonePreference r) (hl : LocallyInsatiable r) :
    StrictAllIncreasePreference r := by
  intro x y hyx
  let U : Set (NonnegativeOrthant k) := {z | ∀ j, z.val j < x.val j}
  have ho : IsOpen U := by
    have heq : U = ⋂ j, {z : NonnegativeOrthant k | z.val j < x.val j} := by
      ext z
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho y hyx
  obtain ⟨z, hz, hzy⟩ := locallyInsatiable_iff_open.mp hl y ε hε
  have hzx : z ≤ x := fun j => (hb hz j).le
  exact weak_strict_trans hr.2 (hm x z hzx) hzy

/-- Continuity supplies the missing weak monotonicity in **Problem 2.6**. -/
theorem continuous_strictAllIncrease_monotone {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hs : StrictAllIncreasePreference r) :
    MonotonePreference r := by
  intro x y hyx
  by_contra hnot
  have hyx' := (proposition_1_9a hr.1 y x).mpr hnot
  obtain ⟨ε, hε, hb⟩ := continuousPreference_iff_metric.mp hc y x hyx'
  let z := RaisedBundle x (ε / 2) (by positivity)
  have hz : dist z x < ε :=
    lt_of_le_of_lt (raisedBundle_dist_le x (by positivity)) (by linarith)
  have hyz := hb y z (by simpa using hε) hz
  have hzy : Strict r z y := hs z y (fun j => by
    change y.val j < x.val j + ε / 2
    have h := hyx j
    linarith)
  exact hyz.2 hzy.1

/-- **Problem 2.6**, full equivalence under the stated continuity assumption. -/
theorem problem_2_6 {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) :
    StrictAllIncreasePreference r ↔ MonotonePreference r ∧ LocallyInsatiable r :=
  ⟨fun hs => ⟨continuous_strictAllIncrease_monotone hr hc hs,
      strictAllIncrease_locallyInsatiable hs⟩,
    fun h => monotone_locallyInsatiable_strictAllIncrease hr h.1 h.2⟩

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Lexicographic preferences have no real utility representation

Kreps I, Problem 1.10, p. 26. On the unit square these preferences are complete
and transitive. A putative representation would put disjoint nonempty utility
intervals above each first coordinate; selecting a rational inside each interval
would inject the uncountable unit interval into the rationals.
-/

namespace Kreps.CompetitiveFirms.Preference

/-- The closed real unit interval, including both endpoints. -/
abbrev UnitSegment := {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1}

/-- Lexicographic weak preference on the unit square. -/
def LexicographicPreference (x y : UnitSegment × UnitSegment) : Prop :=
  y.1.val < x.1.val ∨ y.1.val = x.1.val ∧ y.2.val ≤ x.2.val

/-- **Problem 1.10**, completeness and transitivity. -/
theorem lexicographic_rational : Rational LexicographicPreference := by
  constructor
  · intro x y
    rcases lt_trichotomy x.1.val y.1.val with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total y.2.val x.2.val with hyx | hxy
      · exact Or.inl (Or.inr ⟨h.symm, hyx⟩)
      · exact Or.inr (Or.inr ⟨h, hxy⟩)
    · exact Or.inl (Or.inl h)
  · rintro x y z (hxy | ⟨hexy, hxy⟩) (hyz | ⟨heyz, hyz⟩)
    · exact Or.inl (hyz.trans hxy)
    · left
      linarith
    · left
      linarith
    · exact Or.inr ⟨heyz.trans hexy, hyz.trans hxy⟩

/-- **Problem 1.10**, impossibility of any real-valued utility representation. -/
theorem lexicographic_not_representable :
    ¬∃ u : UnitSegment × UnitSegment → ℝ, Represents u LexicographicPreference := by
  classical
  rintro ⟨u, hu⟩
  let zero : UnitSegment := ⟨0, by constructor <;> norm_num⟩
  let one : UnitSegment := ⟨1, by constructor <;> norm_num⟩
  have hv (x : UnitSegment) : u (x, zero) < u (x, one) := by
    apply (strict_iff_utility_lt hu (x, one) (x, zero)).mp
    constructor
    · right
      exact ⟨rfl, by norm_num [zero, one]⟩
    · rintro (h | ⟨_, h⟩)
      · exact (lt_irrefl _) h
      · norm_num [zero, one] at h
  choose q hqlo hqhi using fun x => exists_rat_btwn (hv x)
  have hqmono : StrictMono q := by
    intro x y hxy
    have hxy' : x.val < y.val := hxy
    have hs : Strict LexicographicPreference (y, zero) (x, one) := by
      constructor
      · exact Or.inl hxy'
      · rintro (h | ⟨h, _⟩) <;> dsimp at h <;> linarith
    have hsep := (strict_iff_utility_lt hu (y, zero) (x, one)).mp hs
    have hq : (q x : ℝ) < (q y : ℝ) := (hqhi x).trans (hsep.trans (hqlo y))
    exact_mod_cast hq
  have hcount : Countable UnitSegment := hqmono.injective.countable
  have hset : (Set.Icc (0 : ℝ) 1).Countable := hcount
  have hbad := Cardinal.Real.Icc_countable_iff.mp hset
  norm_num at hbad

/-- **Problem 1.10**, its two requested conclusions together. -/
theorem problem_1_10 : Rational LexicographicPreference ∧
    ¬∃ u : UnitSegment × UnitSegment → ℝ, Represents u LexicographicPreference :=
  ⟨lexicographic_rational, lexicographic_not_representable⟩

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean`.

# Continuous utility and intermediate indifference

Kreps I, the forward direction of Proposition 2.9, the compact-choice consequence
on p. 35, and Lemma 2.10, pp. 36, 38. The connected-image lemma proves the path
crossing result without assuming a continuous numerical representation. It is an
ingredient of that representation construction, not a use of the desired conclusion.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- **Proposition 2.9**, forward direction, from a continuous representation. -/
theorem proposition_2_9_forward {u : X → ℝ} (hu : Represents u r) (hc : Continuous u) :
    ContinuousPreference r := by
  have he : r = UtilityPref u := by
    funext x y
    exact propext (hu x y)
  rw [he]
  exact continuousPreference_of_continuous_utility hc

/-- The extreme-value proof of nonempty compact-menu choice described on p. 35. -/
theorem compact_choice_of_continuous_utility {u : X → ℝ} (hu : Represents u r)
    (hc : Continuous u) {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) :
    (PrefChoice r A).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hne hc.continuousOn
  exact ⟨x, hx, fun y hy => (hu x y).mpr (hmax hy)⟩

/-- A connected continuous image crosses every weakly bracketed indifference class. -/
theorem indifference_on_connected_image {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (hr : Rational r) (hc : ContinuousPreference r)
    (f : T → X) (hf : Continuous f) (x : X) {a b : T}
    (ha : r (f a) x) (hb : r x (f b)) : ∃ t, Indifferent r (f t) x := by
  by_contra hn
  push Not at hn
  let U := f ⁻¹' StrictlyBetterThan r x
  let V := f ⁻¹' StrictlyWorseThan r x
  have ho := continuousPreference_openStrictContours hc
  have hU : IsOpen U := (ho x).1.preimage hf
  have hV : IsOpen V := (ho x).2.preimage hf
  have ha' : a ∈ U := ⟨ha, fun h => hn a ⟨ha, h⟩⟩
  have hb' : b ∈ V := ⟨hb, fun h => hn b ⟨h, hb⟩⟩
  have hcover : Set.univ ⊆ U ∪ V := by
    intro t _
    rcases hr.1 (f t) x with h | h
    · exact Or.inl ⟨h, fun h' => hn t ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hn t ⟨h', h⟩⟩
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_univ U V hU hV hcover
    ⟨a, Set.mem_univ a, ha'⟩ ⟨b, Set.mem_univ b, hb'⟩
  exact htU.2 htV.1

/-- **Lemma 2.10:** a continuous path between weak preference bounds meets the middle class. -/
theorem lemma_2_10 (hr : Rational r) (hc : ContinuousPreference r)
    (f : UnitSegment → X) (hf : Continuous f) (x : X)
    (h0 : r (f ⟨0, by norm_num⟩) x) (h1 : r x (f ⟨1, by norm_num⟩)) :
    ∃ t, Indifferent r (f t) x := by
  let : PreconnectedSpace UnitSegment := isPreconnected_iff_preconnectedSpace.mp
    (convex_Icc (0 : ℝ) 1).isPreconnected
  exact indifference_on_connected_image hr hc f hf x h0 h1

/-- Section 2.4: monotonicity converts coordinate bounds into the bounds in Lemma 2.10. -/
theorem monotone_path_crossing {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (f : UnitSegment → NonnegativeOrthant k) (hf : Continuous f) (x : NonnegativeOrthant k)
    (h0 : x ≤ f ⟨0, by norm_num⟩) (h1 : f ⟨1, by norm_num⟩ ≤ x) :
    ∃ t, Indifferent r (f t) x :=
  lemma_2_10 hr hc f hf x (hm _ _ h0) (hm _ _ h1)

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean`.

# Countable dense ranks for the general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. The general proof here uses Cantor's
isomorphism theorem on the interior ranks of a countable dense subset. It handles
attained and unattained extrema without assuming monotonicity. Problem 2.14's
particular recursive assignment is a separate source-map obligation.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*}

/-- Every strict numerical gap contains a rank from the chosen subset. -/
def StrictRankSeparator (v : X → ℝ) (D : Set X) : Prop :=
  ∀ x y, v x < v y → ∃ d ∈ D, v x < v d ∧ v d < v y

/-- A dense subset strictly separates represented continuous preferences on a connected space. -/
theorem dense_strictRankSeparator [TopologicalSpace X] [PreconnectedSpace X]
    {r : X → X → Prop} {v : X → ℝ} (hr : Rational r) (hc : ContinuousPreference r)
    (hv : Represents v r) {D : Set X} (hD : Dense D) : StrictRankSeparator v D := by
  intro x y hxy
  obtain ⟨z, hyz, hzx⟩ := exists_strict_between hr hc
    ((strict_iff_utility_lt hv y x).mpr hxy)
  have ho := continuousPreference_openStrictContours hc
  obtain ⟨d, hd, hdx, hyd⟩ := hD.exists_mem_open ((ho x).1.inter (ho y).2) ⟨z, hzx, hyz⟩
  exact ⟨d, hd, (strict_iff_utility_lt hv d x).mp hdx,
    (strict_iff_utility_lt hv y d).mp hyd⟩

/-- Remove any globally best and worst ranks from the chosen countable set. -/
def InteriorRankSet (v : X → ℝ) (D : Set X) : Set ℝ :=
  {a | a ∈ v '' D ∧ (∃ x, v x < a) ∧ ∃ y, a < v y}

/-- Every interior rank is the utility of an actual bundle. -/
theorem interiorRank_witness {v : X → ℝ} {D : Set X} (a : InteriorRankSet v D) :
    ∃ x, v x = a.val := by
  obtain ⟨x, _, hx⟩ := a.property.1
  exact ⟨x, hx⟩

/-- Every strict comparison brackets an interior rank, including near global endpoints. -/
theorem interiorRank_between {v : X → ℝ} {D : Set X} (hs : StrictRankSeparator v D)
    {x y : X} (hxy : v x < v y) :
    ∃ a : InteriorRankSet v D, v x < a.val ∧ a.val < v y := by
  obtain ⟨d, hd, hxd, hdy⟩ := hs x y hxy
  exact ⟨⟨v d, ⟨d, hd, rfl⟩, ⟨x, hxd⟩, ⟨y, hdy⟩⟩, hxd, hdy⟩

/-- The rank set remains countable after excluding endpoints. -/
theorem interiorRankSet_countable {v : X → ℝ} {D : Set X} (hD : D.Countable) :
    (InteriorRankSet v D).Countable :=
  (hD.image v).mono (fun _ h => h.1)

/-- The bounded rational scale used to fill every numerical gap. -/
abbrev RationalUnit : Type := Set.Ioo (0 : ℚ) 1

/-- A nonconstant preference's interior countable ranks have exactly the order type of (0,1) ∩ ℚ. -/
theorem interiorRanks_orderIso {v : X → ℝ} {D : Set X} (hD : D.Countable)
    (hs : StrictRankSeparator v D) (hn : ∃ x y, v x < v y) :
    Nonempty (InteriorRankSet v D ≃o RationalUnit) := by
  let A : Type := InteriorRankSet v D
  let : Countable A := (interiorRankSet_countable hD).to_subtype
  let : Nonempty A := by
    obtain ⟨x, y, hxy⟩ := hn
    obtain ⟨a, _⟩ := interiorRank_between hs hxy
    exact ⟨a⟩
  let : DenselyOrdered A := ⟨by
    intro a b hab
    obtain ⟨x, hx⟩ := interiorRank_witness a
    obtain ⟨y, hy⟩ := interiorRank_witness b
    have hxy : v x < v y := by rw [hx, hy]; exact hab
    obtain ⟨c, hxc, hcy⟩ := interiorRank_between hs hxy
    rw [hx] at hxc
    rw [hy] at hcy
    exact ⟨c, hxc, hcy⟩⟩
  let : NoMinOrder A := ⟨by
    intro a
    obtain ⟨x, hxa⟩ := a.property.2.1
    obtain ⟨y, hy⟩ := interiorRank_witness a
    obtain ⟨b, _, hby⟩ := interiorRank_between hs (hy.symm ▸ hxa)
    rw [hy] at hby
    exact ⟨b, hby⟩⟩
  let : NoMaxOrder A := ⟨by
    intro a
    obtain ⟨y, hay⟩ := a.property.2.2
    obtain ⟨x, hx⟩ := interiorRank_witness a
    obtain ⟨b, hxb, _⟩ := interiorRank_between hs (hx.symm ▸ hay)
    rw [hx] at hxb
    exact ⟨b, hxb⟩⟩
  let : Nonempty RationalUnit := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  exact Order.iso_of_countable_dense A RationalUnit

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean`.

# A bounded utility from dense rational ranks

The construction supporting the general Proposition 2.9 assigns each bundle
the supremum of its lower rational ranks. Adding zero makes every cut nonempty;
the rational scale lies in (0,1), so all cuts are bounded, even at extreme ranks.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} {v : X → ℝ} {D : Set X}

/-- A countable interior rank's rational value, viewed as a real number. -/
def RationalRankValue (e : InteriorRankSet v D ≃o RationalUnit)
    (a : InteriorRankSet v D) : ℝ := (e a).val

/-- All rational ranks are strictly between zero and one. -/
theorem rationalRankValue_bounds (e : InteriorRankSet v D ≃o RationalUnit)
    (a : InteriorRankSet v D) : 0 < RationalRankValue e a ∧ RationalRankValue e a < 1 := by
  have h := (e a).property
  change 0 < ((e a).val : ℝ) ∧ ((e a).val : ℝ) < 1
  exact_mod_cast h

/-- The real-valued rank scale preserves every strict comparison. -/
theorem rationalRankValue_strictMono (e : InteriorRankSet v D ≃o RationalUnit) :
    StrictMono (RationalRankValue e) := by
  intro a b hab
  have hq : (e a).val < (e b).val := e.strictMono hab
  change ((e a).val : ℝ) < ((e b).val : ℝ)
  exact_mod_cast hq

/-- A lower cut, with zero included to cover a possible worst bundle. -/
def RankCutSet (e : InteriorRankSet v D ≃o RationalUnit) (x : X) : Set ℝ :=
  {t | t = 0 ∨ ∃ a : InteriorRankSet v D, t = RationalRankValue e a ∧ a.val ≤ v x}

/-- Every lower cut contains zero. -/
theorem rankCutSet_nonempty (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    (RankCutSet e x).Nonempty := ⟨0, Or.inl rfl⟩

/-- One bounds every lower cut, whether or not a best bundle exists. -/
theorem rankCutSet_bddAbove (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    BddAbove (RankCutSet e x) := by
  refine ⟨1, ?_⟩
  intro t ht
  rcases ht with rfl | ⟨a, rfl, _⟩
  · exact zero_le_one
  · exact (rationalRankValue_bounds e a).2.le

/-- The supremum of the lower rational ranks is the new utility scale. -/
noncomputable def RankCutUtility (e : InteriorRankSet v D ≃o RationalUnit) (x : X) : ℝ :=
  sSup (RankCutSet e x)

/-- The completed scale never falls below zero. -/
theorem rankCutUtility_nonneg (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    0 ≤ RankCutUtility e x :=
  le_csSup (rankCutSet_bddAbove e x) (Or.inl rfl)

/-- The completed scale never exceeds one. -/
theorem rankCutUtility_le_one (e : InteriorRankSet v D ≃o RationalUnit) (x : X) :
    RankCutUtility e x ≤ 1 := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  rcases ht with rfl | ⟨a, rfl, _⟩
  · exact zero_le_one
  · exact (rationalRankValue_bounds e a).2.le

/-- Larger original utility gives a larger lower cut. -/
theorem rankCutUtility_mono (e : InteriorRankSet v D ≃o RationalUnit) {x y : X}
    (hxy : v x ≤ v y) : RankCutUtility e x ≤ RankCutUtility e y := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  apply le_csSup (rankCutSet_bddAbove e y)
  rcases ht with h0 | ⟨a, ha, hax⟩
  · exact Or.inl h0
  · exact Or.inr ⟨a, ha, hax.trans hxy⟩

/-- An upper rational rank bounds the completed utility from above. -/
theorem rankCutUtility_upper (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : v x ≤ a.val) :
    RankCutUtility e x ≤ RationalRankValue e a := by
  apply csSup_le (rankCutSet_nonempty e x)
  intro t ht
  rcases ht with rfl | ⟨b, rfl, hbx⟩
  · exact (rationalRankValue_bounds e a).1.le
  · exact (rationalRankValue_strictMono e).monotone (hbx.trans hx)

/-- A lower rational rank bounds the completed utility from below. -/
theorem rankCutUtility_lower (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : a.val ≤ v x) :
    RationalRankValue e a ≤ RankCutUtility e x :=
  le_csSup (rankCutSet_bddAbove e x) (Or.inr ⟨a, rfl, hx⟩)

/-- The extension agrees exactly with every prescribed rational rank. -/
theorem rankCutUtility_at_rank (e : InteriorRankSet v D ≃o RationalUnit)
    {x : X} {a : InteriorRankSet v D} (hx : v x = a.val) :
    RankCutUtility e x = RationalRankValue e a :=
  le_antisymm (rankCutUtility_upper e hx.le) (rankCutUtility_lower e hx.ge)

/-- Two interior ranks between distinct preferences force a strict utility inequality. -/
theorem rankCutUtility_strict (e : InteriorRankSet v D ≃o RationalUnit)
    (hs : StrictRankSeparator v D) {x y : X} (hxy : v x < v y) :
    RankCutUtility e x < RankCutUtility e y := by
  obtain ⟨a, hxa, hay⟩ := interiorRank_between hs hxy
  obtain ⟨z, hz⟩ := interiorRank_witness a
  have hzy : v z < v y := by rw [hz]; exact hay
  obtain ⟨b, hzb, hby⟩ := interiorRank_between hs hzy
  have hab : a < b := by
    change a.val < b.val
    rwa [hz] at hzb
  exact (rankCutUtility_upper e hxa.le).trans_lt
    ((rationalRankValue_strictMono e hab).trans_le (rankCutUtility_lower e hby.le))

/-- Completing the rational scale preserves the original preference representation. -/
theorem rankCutUtility_represents (e : InteriorRankSet v D ≃o RationalUnit)
    (hs : StrictRankSeparator v D) {r : X → X → Prop} (hv : Represents v r) :
    Represents (RankCutUtility e) r := by
  intro x y
  constructor
  · intro hxy
    exact rankCutUtility_mono e ((hv x y).mp hxy)
  · intro hxy
    by_contra hn
    have hlt : v x < v y := lt_of_not_ge (fun h => hn ((hv x y).mpr h))
    exact (not_lt_of_ge hxy) (rankCutUtility_strict e hs hlt)

/-- Every rational point strictly between zero and one is attained by the new utility. -/
theorem rankCutUtility_attains_rationals (e : InteriorRankSet v D ≃o RationalUnit)
    (q : RationalUnit) : ∃ x, RankCutUtility e x = (q.val : ℝ) := by
  let a := e.symm q
  obtain ⟨x, hx⟩ := interiorRank_witness a
  refine ⟨x, ?_⟩
  calc
    RankCutUtility e x = RationalRankValue e a := rankCutUtility_at_rank e hx
    _ = (q.val : ℝ) := by simp [RationalRankValue, a]

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/GeneralContinuousRepresentation.lean`.

# The general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. Countable dense ranks and their rational
completion give a continuous utility without any monotonicity assumption.
Open strict contours prove continuity at every bundle, including extreme ranks.
The proof works on any separable connected space and is specialized below to
every finite-dimensional nonnegative orthant, including dimension zero.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

/-- A bounded representation attaining all interior rational values has no discontinuous gaps. -/
theorem continuous_of_dense_rational_range {u : X → ℝ} (hu : Represents u r)
    (hc : ContinuousPreference r) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hq : ∀ q : ℚ, 0 < q → q < 1 → ∃ x, u x = (q : ℝ)) : Continuous u := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have ho := continuousPreference_openStrictContours hc
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change a < u x at hx
    by_cases ha : a < 0
    · exact Filter.mem_of_superset Filter.univ_mem (fun y _ => ha.trans_le (hb y).1)
    · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hx
      have hq0 : (0 : ℝ) < q := (le_of_not_gt ha).trans_lt haq
      have hq1 : (q : ℝ) < 1 := hqx.trans_le (hb x).2
      obtain ⟨z, hz⟩ := hq q (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      have hxz : Strict r x z := (strict_iff_utility_lt hu x z).mpr (hz.symm ▸ hqx)
      apply Filter.mem_of_superset ((ho z).1.mem_nhds hxz)
      intro y hy
      change a < u y
      have hzy := (strict_iff_utility_lt hu y z).mp hy
      rw [hz] at hzy
      exact haq.trans hzy
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change u x < a at hx
    by_cases ha : 1 < a
    · exact Filter.mem_of_superset Filter.univ_mem (fun y _ => (hb y).2.trans_lt ha)
    · obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hx
      have hq0 : (0 : ℝ) < q := (hb x).1.trans_lt hxq
      have hq1 : (q : ℝ) < 1 := hqa.trans_le (le_of_not_gt ha)
      obtain ⟨z, hz⟩ := hq q (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      have hzx : Strict r z x := (strict_iff_utility_lt hu z x).mpr (hz.symm ▸ hxq)
      apply Filter.mem_of_superset ((ho z).2.mem_nhds hzx)
      intro y hy
      change u y < a
      have hyz := (strict_iff_utility_lt hu z y).mp hy
      rw [hz] at hyz
      exact hyz.trans hqa

/-- The completed rational-rank representation is continuous, even at its possible endpoints. -/
theorem rankCutUtility_continuous {v : X → ℝ} {D : Set X}
    (e : InteriorRankSet v D ≃o RationalUnit) (hs : StrictRankSeparator v D)
    (hv : Represents v r) (hc : ContinuousPreference r) : Continuous (RankCutUtility e) := by
  apply continuous_of_dense_rational_range (rankCutUtility_represents e hs hv) hc
    (fun x => ⟨rankCutUtility_nonneg e x, rankCutUtility_le_one e x⟩)
  intro q hq0 hq1
  exact rankCutUtility_attains_rationals e ⟨q, hq0, hq1⟩

/-- General Debreu representation on a connected separable domain, with a bounded utility. -/
theorem continuous_represents_of_continuous_connected [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (hr : Rational r) (hc : ContinuousPreference r) :
    ∃ u : X → ℝ, Represents u r ∧ Continuous u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ 1 := by
  obtain ⟨v, hv⟩ := represents_of_continuous_connected hr hc
  by_cases hn : ∃ x y, v x < v y
  · obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense X
    have hs := dense_strictRankSeparator hr hc hv hd
    obtain ⟨e⟩ := interiorRanks_orderIso hD hs hn
    exact ⟨RankCutUtility e, rankCutUtility_represents e hs hv,
      rankCutUtility_continuous e hs hv hc,
      fun x => ⟨rankCutUtility_nonneg e x, rankCutUtility_le_one e x⟩⟩
  · refine ⟨fun _ => 0, ?_, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    intro x y
    exact iff_of_true ((hv x y).mpr (le_of_not_gt (fun h => hn ⟨x, y, h⟩))) le_rfl

/-- **Proposition 2.9:** the full equivalence, with no monotonicity hypothesis. -/
theorem proposition_2_9 (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r) :
    ContinuousPreference r ↔
      ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u := by
  constructor
  · intro hc
    let : PreconnectedSpace (NonnegativeOrthant k) :=
      isPreconnected_iff_preconnectedSpace.mp
        (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)).isPreconnected
    obtain ⟨u, hu, hc', _⟩ := continuous_represents_of_continuous_connected hr hc
    exact ⟨u, hu, hc'⟩
  · rintro ⟨u, hu, hc⟩
    exact proposition_2_9_forward hu hc

/-- The same equivalence using the common-radius metric continuity convention. -/
theorem proposition_2_9_metric (k : ℕ)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r) :
    MetricContinuousPreference r ↔
      ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  continuousPreference_iff_metric.symm.trans (proposition_2_9 k hr)

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean`.

# Every indifference class meets the diagonal

Kreps I, the diagonal construction in Steps 2-3, pp. 37-38. The book brackets
a bundle between the diagonal bundles formed from its minimum and maximum
coordinates. Lemma 2.10 supplies an indifferent diagonal bundle. Positive dimension
is explicit because those coordinate extrema require a nonempty set of goods.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {k : ℕ}

/-- The diagonal bundle with the same nonnegative amount of every commodity. -/
def Diagonal (a : Set.Ici (0 : ℝ)) : NonnegativeOrthant k :=
  ⟨fun _ => a.val, fun _ => a.property⟩

/-- The diagonal parametrization is continuous. -/
theorem diagonal_continuous : Continuous (Diagonal (k := k)) :=
  (continuous_pi fun _ => continuous_subtype_val).subtype_mk _

/-- The smallest coordinate, in the positive-dimensional setting of the construction. -/
noncomputable def MinCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x.val

/-- The largest coordinate. -/
noncomputable def MaxCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x.val

/-- A nonnegative bundle has nonnegative minimum coordinate. -/
theorem minCoordinate_nonneg (hk : 0 < k) (x : NonnegativeOrthant k) :
    0 ≤ MinCoordinate hk x := by
  unfold MinCoordinate
  exact Finset.le_inf' _ _ (fun j _ => x.property j)

/-- Each coordinate lies above the minimum. -/
theorem minCoordinate_le (hk : 0 < k) (x : NonnegativeOrthant k) (j : Fin k) :
    MinCoordinate hk x ≤ x.val j := Finset.inf'_le _ (Finset.mem_univ j)

/-- Each coordinate lies below the maximum. -/
theorem le_maxCoordinate (hk : 0 < k) (x : NonnegativeOrthant k) (j : Fin k) :
    x.val j ≤ MaxCoordinate hk x := Finset.le_sup' _ (Finset.mem_univ j)

/-- A nonnegative bundle has nonnegative maximum coordinate. -/
theorem maxCoordinate_nonneg (hk : 0 < k) (x : NonnegativeOrthant k) :
    0 ≤ MaxCoordinate hk x :=
  (x.property ⟨0, hk⟩).trans (le_maxCoordinate hk x ⟨0, hk⟩)

/-- Step 2: every bundle is indifferent to a point on the diagonal. -/
theorem diagonal_indifference_exists (hk : 0 < k)
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    ∃ a : Set.Ici (0 : ℝ), Indifferent r (Diagonal a) x := by
  let lo := MinCoordinate hk x
  let hi := MaxCoordinate hk x
  have hlo : 0 ≤ lo := minCoordinate_nonneg hk x
  have hhi : 0 ≤ hi := maxCoordinate_nonneg hk x
  let f (t : UnitSegment) : NonnegativeOrthant k :=
    ⟨fun _ => t.val * lo + (1 - t.val) * hi,
      fun _ => add_nonneg (mul_nonneg t.property.1 hlo)
        (mul_nonneg (sub_nonneg.mpr t.property.2) hhi)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have h0 : r (f ⟨0, by norm_num⟩) x := by
    apply hm
    intro j
    simpa [f] using le_maxCoordinate hk x j
  have h1 : r x (f ⟨1, by norm_num⟩) := by
    apply hm
    intro j
    simpa [f] using minCoordinate_le hk x j
  obtain ⟨t, ht⟩ := lemma_2_10 hr hc f hf x h0 h1
  exact ⟨⟨t.val * lo + (1 - t.val) * hi,
    add_nonneg (mul_nonneg t.property.1 hlo)
      (mul_nonneg (sub_nonneg.mpr t.property.2) hhi)⟩, ht⟩

/-- Step 3: the diagonal's numerical coordinate represents its preference order. -/
theorem diagonal_weak_iff
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hm : MonotonePreference r) (hs : StrictAllIncreasePreference r)
    (a b : Set.Ici (0 : ℝ)) : r (Diagonal a) (Diagonal b) ↔ b.val ≤ a.val := by
  constructor
  · intro hab
    by_contra hnot
    exact (hs (Diagonal b) (Diagonal a) (fun _ => lt_of_not_ge hnot)).2 hab
  · intro hba
    exact hm _ _ (fun _ => hba)

/-- Equal diagonal ranks mean equal coordinates, including the boundary at zero. -/
theorem diagonal_indifferent_iff
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}
    (hm : MonotonePreference r) (hs : StrictAllIncreasePreference r)
    (a b : Set.Ici (0 : ℝ)) : Indifferent r (Diagonal a) (Diagonal b) ↔ a = b := by
  change (r (Diagonal a) (Diagonal b) ∧ r (Diagonal b) (Diagonal a)) ↔ a = b
  rw [diagonal_weak_iff hm hs, diagonal_weak_iff hm hs]
  exact ⟨fun h => Subtype.ext (le_antisymm h.2 h.1), fun h => by cases h; exact ⟨le_rfl, le_rfl⟩⟩

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean`.

# The diagonal continuous representation

Kreps I, Steps 3-5 of the construction on pp. 37-38. Each bundle has a unique
indifferent diagonal coordinate. That coordinate represents the preference and
is continuous. The continuity proof uses open strict contours and the exact
nonnegative range, including its zero endpoint. The extra monotonicity assumptions
remain explicit; this module does not claim the general converse of Proposition 2.9.
-/

namespace Kreps.CompetitiveFirms.Preference

variable {k : ℕ} {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop}

/-- Step 4: two indifferent diagonal representatives of a bundle have the same coordinate. -/
theorem diagonal_indifference_unique (hr : Rational r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) {x : NonnegativeOrthant k}
    {a b : Set.Ici (0 : ℝ)} (ha : Indifferent r (Diagonal a) x)
    (hb : Indifferent r (Diagonal b) x) : a = b := by
  apply (diagonal_indifferent_iff hm hs a b).mp
  exact ⟨hr.2 _ x _ ha.1 hb.2, hr.2 _ x _ hb.1 ha.2⟩

/-- The existence and uniqueness needed to define the diagonal utility. -/
theorem diagonal_indifference_existsUnique (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) (x : NonnegativeOrthant k) :
    ∃! a : Set.Ici (0 : ℝ), Indifferent r (Diagonal a) x := by
  obtain ⟨a, ha⟩ := diagonal_indifference_exists hk hr hc hm x
  exact ⟨a, ha, fun b hb => diagonal_indifference_unique hr hm hs hb ha⟩

/-- Select the diagonal coordinate; the uniqueness theorem makes it canonical under strictness. -/
noncomputable def DiagonalCoordinate (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (x : NonnegativeOrthant k) : Set.Ici (0 : ℝ) :=
  Classical.choose (diagonal_indifference_exists hk hr hc hm x)

/-- The selected coordinate has precisely the required indifference property. -/
theorem diagonalCoordinate_spec (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    Indifferent r (Diagonal (DiagonalCoordinate hk hr hc hm x)) x :=
  Classical.choose_spec (diagonal_indifference_exists hk hr hc hm x)

/-- Step 4's real-valued utility: the location of the indifferent diagonal bundle. -/
noncomputable def DiagonalUtility (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (x : NonnegativeOrthant k) : ℝ := (DiagonalCoordinate hk hr hc hm x).val

/-- The diagonal scale is nonnegative even when some goods have zero consumption. -/
theorem diagonalUtility_nonneg (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r) (x : NonnegativeOrthant k) :
    0 ≤ DiagonalUtility hk hr hc hm x := (DiagonalCoordinate hk hr hc hm x).property

/-- Step 5's ordinal representation assertion. -/
theorem diagonalUtility_represents (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) : Represents (DiagonalUtility hk hr hc hm) r := by
  intro x y
  have hx := diagonalCoordinate_spec hk hr hc hm x
  have hy := diagonalCoordinate_spec hk hr hc hm y
  constructor
  · intro hxy
    have hdiag := hr.2 _ x _ hx.1 (hr.2 x y _ hxy hy.2)
    exact (diagonal_weak_iff hm hs _ _).mp hdiag
  · intro hxy
    have hdiag := (diagonal_weak_iff hm hs
      (DiagonalCoordinate hk hr hc hm x) (DiagonalCoordinate hk hr hc hm y)).mpr hxy
    exact hr.2 x _ y hx.2 (hr.2 _ _ y hdiag hy.1)

/-- On the diagonal itself, utility is exactly the common commodity quantity. -/
theorem diagonalUtility_diagonal (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) (a : Set.Ici (0 : ℝ)) :
    DiagonalUtility hk hr hc hm (Diagonal a) = a.val := by
  have he := (diagonal_indifferent_iff hm hs _ a).mp
    (diagonalCoordinate_spec hk hr hc hm (Diagonal a))
  exact congrArg Subtype.val he

/-- An exact nonnegative utility range converts continuous strict contours into continuity. -/
theorem continuous_of_full_nonnegative_range {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} {u : X → ℝ} (hu : Represents u r)
    (hc : ContinuousPreference r) (hn : ∀ x, 0 ≤ u x)
    (hfull : ∀ a : ℝ, 0 ≤ a → ∃ x, u x = a) : Continuous u := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have ho := continuousPreference_openStrictContours hc
  by_cases ha : 0 ≤ a
  · obtain ⟨z, hz⟩ := hfull a ha
    have hgt : u ⁻¹' Set.Ioi a = StrictlyBetterThan r z := by
      ext x
      change a < u x ↔ Strict r x z
      rw [strict_iff_utility_lt hu, hz]
    have hlt : u ⁻¹' Set.Iio a = StrictlyWorseThan r z := by
      ext x
      change u x < a ↔ Strict r z x
      rw [strict_iff_utility_lt hu, hz]
    exact ⟨hgt ▸ (ho z).1, hlt ▸ (ho z).2⟩
  · have hgt : u ⁻¹' Set.Ioi a = Set.univ := by
      ext x
      change (a < u x) ↔ True
      exact iff_true_intro (lt_of_lt_of_le (lt_of_not_ge ha) (hn x))
    have hlt : u ⁻¹' Set.Iio a = ∅ := by
      ext x
      change (u x < a) ↔ False
      exact iff_false_intro (not_lt_of_ge ((le_of_lt (lt_of_not_ge ha)).trans (hn x)))
    exact ⟨hgt ▸ isOpen_univ, hlt ▸ isOpen_empty⟩

/-- Step 5's continuity assertion, including the zero endpoint of the diagonal. -/
theorem diagonalUtility_continuous (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) : Continuous (DiagonalUtility hk hr hc hm) := by
  apply continuous_of_full_nonnegative_range (diagonalUtility_represents hk hr hc hm hs) hc
    (diagonalUtility_nonneg hk hr hc hm)
  intro a ha
  exact ⟨Diagonal ⟨a, ha⟩, diagonalUtility_diagonal hk hr hc hm hs ⟨a, ha⟩⟩

/-- **Proposition 2.9 with the extra assumptions**, proved by all five diagonal steps. -/
theorem proposition_2_9_monotone (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hm : MonotonePreference r)
    (hs : StrictAllIncreasePreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  ⟨DiagonalUtility hk hr hc hm, diagonalUtility_represents hk hr hc hm hs,
    diagonalUtility_continuous hk hr hc hm hs⟩

/-- Footnote 6, p. 36: weak monotonicity follows from the other assumptions. -/
theorem continuous_representation_strictAllIncrease (hk : 0 < k) (hr : Rational r)
    (hc : ContinuousPreference r) (hs : StrictAllIncreasePreference r) :
    ∃ u : NonnegativeOrthant k → ℝ, Represents u r ∧ Continuous u :=
  proposition_2_9_monotone hk hr hc (continuous_strictAllIncrease_monotone hr hc hs) hs

end Kreps.CompetitiveFirms.Preference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UtilityRepresentation.lean`.

# Preference and utility

MWG, Section 3.C, pp. 46-50, and Exercises 3.C.1-3.C.4 (p. 96).

* Definition 3.C.1 (sequential continuity on `X`) is equivalent, for rational preferences,
  to Kreps's continuity (an open strict-preference graph on `X`); continuity implies closed
  contour sets (p. 47), and Exercise 3.C.3 is the converse for rational preferences. Without
  rationality Exercise 3.C.3 is false (`exercise_3_C_3_needs_rationality`).
* Example 3.C.1 and Exercise 3.C.1: the lexicographic order on `ℝ²_+` is complete,
  transitive, strongly monotone and strictly convex, has no utility representation (through
  Kreps's Problem 1.10) and is not continuous.
* Proposition 3.C.1: on `ℝ^L_+` (and on every convex consumption set) a continuous rational
  preference has a continuous utility representation (Kreps's Proposition 2.9, Debreu's
  theorem); with monotonicity, the book's own construction `u(x) = α(x)`, `α(x)e ∼ x`
  (Kreps's diagonal utility). The general (disconnected) `X` is open.
* Exercise 3.C.2 and the remarks on p. 49-50: transformations, discontinuous
  representations, Leontief preferences have no utility differentiable on `ℝ²_{++}`,
  monotonicity and (strict) convexity correspond to increasing and (strictly) quasiconcave
  utilities, and a convex preference with no concave utility. Exercise 3.C.4.
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- A rational relation on `X` is reflexive on `X`. -/
theorem RationalOn.refl {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r) {x : Fin L → ℝ} (hx : x ∈ X) : r x x :=
  (hr.1 x hx x hx).elim id id

/-- For a complete relation, `¬ x ≿ y` means `y ≻ x`. -/
theorem RationalOn.strict_of_not {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X) (h : ¬ r x y) :
    Strict r y x :=
  ⟨(hr.1 x hx y hy).resolve_left h, h⟩

/-- **Definition 3.C.1** (MWG, p. 46). For a rational preference relation, MWG's sequential
continuity on `X` is Kreps's continuity: the strict-preference graph is open in `X × X`. -/
theorem prefContinuous_iff_continuousPreference {X : Set (Fin L → ℝ)}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hr : RationalOn X r) :
    PrefContinuous X r ↔ ContinuousPreference (restrictPref X r) := by
  have hr' := (rationalOn_iff_rational X r).mp hr
  constructor
  · intro hc
    apply (proposition_1_14a hr').mpr
    intro u x y hu
    have hu' : Tendsto (fun n => (u n : Fin L → ℝ)) atTop (𝓝 (x : Fin L → ℝ)) :=
      (continuous_subtype_val.tendsto x).comp hu
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · exact hc (fun n => u n) (fun _ => y) x y (fun n => (u n).2) (fun _ => y.2) x.2 y.2 hn hu'
        tendsto_const_nhds
    · exact hc (fun _ => y) (fun n => u n) y x (fun _ => y.2) (fun n => (u n).2) y.2 x.2 hn
        tendsto_const_nhds hu'
  · intro hc xs ys x y hxs hys hx hy hn hxt hyt
    by_contra hxy
    have hstrict : Strict (restrictPref X r) ⟨y, hy⟩ ⟨x, hx⟩ := hr.strict_of_not hx hy hxy
    have hpair : Tendsto (fun n => ((⟨ys n, hys n⟩ : X), (⟨xs n, hxs n⟩ : X))) atTop
        (𝓝 ((⟨y, hy⟩ : X), (⟨x, hx⟩ : X))) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · exact tendsto_subtype_rng.mpr hyt
      · exact tendsto_subtype_rng.mpr hxt
    obtain ⟨n, hnn⟩ := (hpair.eventually (hc.mem_nhds hstrict)).exists
    exact hnn.2 (hn n)

/-- **Section 3.C** (MWG, p. 47). If `≿` is continuous on a closed consumption set `X`, its
upper and lower contour sets are closed. -/
theorem PrefContinuous.isClosed_contours {X : Set (Fin L → ℝ)} (hX : IsClosed X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hc : PrefContinuous X r) {x : Fin L → ℝ}
    (hx : x ∈ X) : IsClosed (upperContour X r x) ∧ IsClosed (lowerContour X r x) := by
  constructor
  · apply isSeqClosed_iff_isClosed.mp
    intro u y hu hut
    have hy : y ∈ X := hX.mem_of_tendsto hut (Eventually.of_forall fun n => (hu n).1)
    exact ⟨hy, hc u (fun _ => x) y x (fun n => (hu n).1) (fun _ => hx) hy hx
      (fun n => (hu n).2) hut tendsto_const_nhds⟩
  · apply isSeqClosed_iff_isClosed.mp
    intro u y hu hut
    have hy : y ∈ X := hX.mem_of_tendsto hut (Eventually.of_forall fun n => (hu n).1)
    exact ⟨hy, hc (fun _ => x) u x y (fun _ => hx) (fun n => (hu n).1) hx hy
      (fun n => (hu n).2) tendsto_const_nhds hut⟩

/-- **Exercise 3.C.3** (MWG, p. 96). If `≿` is rational on `X` and all its upper and lower
contour sets are closed, then `≿` is continuous in the sense of Definition 3.C.1. -/
theorem exercise_3_C_3 {X : Set (Fin L → ℝ)} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn X r)
    (hcl : ∀ x ∈ X, IsClosed (upperContour X r x) ∧ IsClosed (lowerContour X r x)) :
    PrefContinuous X r := by
  rw [prefContinuous_iff_continuousPreference hr,
    proposition_1_14c ((rationalOn_iff_rational X r).mp hr)]
  intro x
  constructor
  · have h := (hcl x x.2).2.preimage (continuous_subtype_val (p := (· ∈ X)))
    convert h using 1
    ext y
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
  · have h := (hcl x x.2).1.preimage (continuous_subtype_val (p := (· ∈ X)))
    convert h using 1
    ext y
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩

/-- The relation of `exercise_3_C_3_needs_rationality`: only the bundles `1/(n+1)` (in `ℝ¹`)
are related, each to itself. -/
def exercise_3_C_3_relation (x y : Fin 1 → ℝ) : Prop :=
  ∃ n : ℕ, x = (fun _ => 1 / ((n : ℝ) + 1)) ∧ y = fun _ => 1 / ((n : ℝ) + 1)

/-- **Exercise 3.C.3** (MWG, p. 96) needs rationality: a relation on `ℝ¹_+` whose upper and
lower contour sets are all closed (singletons or empty) but which is not continuous. -/
theorem exercise_3_C_3_needs_rationality :
    (∀ x ∈ nonnegOrthant 1, IsClosed (upperContour (nonnegOrthant 1) exercise_3_C_3_relation x)
      ∧ IsClosed (lowerContour (nonnegOrthant 1) exercise_3_C_3_relation x)) ∧
      ¬ PrefContinuous (nonnegOrthant 1) exercise_3_C_3_relation := by
  have hsub : ∀ x, upperContour (nonnegOrthant 1) exercise_3_C_3_relation x ⊆ {x} ∧
      lowerContour (nonnegOrthant 1) exercise_3_C_3_relation x ⊆ {x} := by
    intro x
    constructor
    · rintro y ⟨-, n, hy, hx⟩
      rw [Set.mem_singleton_iff, hy, hx]
    · rintro y ⟨-, n, hx, hy⟩
      rw [Set.mem_singleton_iff, hy, hx]
  refine ⟨fun x _ => ⟨(Set.subsingleton_singleton.anti (hsub x).1).isClosed,
    (Set.subsingleton_singleton.anti (hsub x).2).isClosed⟩, fun hc => ?_⟩
  have hmem : ∀ n : ℕ, (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ) ∈ nonnegOrthant 1 :=
    fun n _ => by positivity
  have hlim : Tendsto (fun n : ℕ => (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, -⟩ := hc _ _ 0 0 hmem hmem (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n => ⟨n, rfl, rfl⟩) hlim hlim
  have := congrFun hn 0
  simp only [Pi.zero_apply] at this
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **Exercise 3.C.2** (MWG, p. 96). If a utility function continuous on `X` represents `≿`
on `X`, then `≿` is continuous on `X`. -/
theorem exercise_3_C_2 {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r)
    (hcont : ContinuousOn u X) : PrefContinuous X r := by
  intro xs ys x y hxs hys hx hy hn hxt hyt
  have hx' : Tendsto (fun n => u (xs n)) atTop (𝓝 (u x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxt, Eventually.of_forall hxs⟩)
  have hy' : Tendsto (fun n => u (ys n)) atTop (𝓝 (u y)) :=
    (hcont y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyt, Eventually.of_forall hys⟩)
  exact (hu x hx y hy).mpr
    (le_of_tendsto_of_tendsto' hy' hx' fun n => (hu (xs n) (hxs n) (ys n) (hys n)).mp (hn n))

/-- **Example 3.C.1** (MWG, p. 46). The lexicographic preference relation on `ℝ²`:
`x ≿ y` iff `x₁ > y₁`, or `x₁ = y₁` and `x₂ ≥ y₂`. -/
def lexPref (x y : Fin 2 → ℝ) : Prop := y 0 < x 0 ∨ (x 0 = y 0 ∧ y 1 ≤ x 1)

/-- **Exercise 3.C.1** (MWG, pp. 46, 96). The lexicographic ordering is complete and
transitive. -/
theorem exercise_3_C_1_rational : RationalOn (nonnegOrthant 2) lexPref := by
  refine ⟨fun x _ y _ => ?_, fun x _ y _ z _ hxy hyz => ?_⟩
  · rcases lt_trichotomy (x 0) (y 0) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (y 1) (x 1) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)
  · rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · left; linarith
    · left; linarith
    · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩

/-- **Exercise 3.C.1** (MWG, p. 96). The lexicographic ordering is strongly monotone. -/
theorem exercise_3_C_1_stronglyMonotone : PrefStronglyMonotone (nonnegOrthant 2) lexPref := by
  intro x _ y _ hxy hne
  rcases (hxy 0).lt_or_eq with h0 | h0
  · exact ⟨Or.inl h0, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
  · have h1 : x 1 < y 1 := by
      rcases (hxy 1).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hne
        funext l
        fin_cases l
        · exact h0.symm
        · exact h1.symm
    exact ⟨Or.inr ⟨h0.symm, h1.le⟩, fun h => by rcases h with h | ⟨-, h⟩ <;> linarith⟩

/-- **Exercise 3.C.1** (MWG, p. 96). The lexicographic ordering is strictly convex. -/
theorem exercise_3_C_1_strictlyConvex : PrefStrictlyConvex (nonnegOrthant 2) lexPref := by
  intro x _ y _ z _ hyx hzx hyz α h0 h1
  simp only [Strict, lexPref, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyx hzx ⊢
  have h1' : 0 < 1 - α := by linarith
  rcases hyx with hy | ⟨hy, hy'⟩
  · have : x 0 < α * y 0 + (1 - α) * z 0 := by
      rcases hzx with hz | ⟨hz, -⟩ <;> nlinarith
    exact ⟨Or.inl this, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
  · rcases hzx with hz | ⟨hz, hz'⟩
    · have : x 0 < α * y 0 + (1 - α) * z 0 := by nlinarith
      exact ⟨Or.inl this, fun h => by rcases h with h | ⟨h, -⟩ <;> linarith⟩
    · have hne : y 1 ≠ z 1 := by
        intro h
        apply hyz
        funext l
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue]; linarith
        · exact h
      have hlt : x 1 < α * y 1 + (1 - α) * z 1 := by
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      have heq : α * y 0 + (1 - α) * z 0 = x 0 := by rw [hy, hz]; ring
      exact ⟨Or.inr ⟨heq, hlt.le⟩, fun h => by rcases h with h | ⟨-, h⟩ <;> linarith⟩

/-- **Example 3.C.1** (MWG, p. 46). No utility function represents the lexicographic ordering
on `ℝ²_+`. The book's small-type argument (a rational between `u(x₁, 1)` and `u(x₁, 2)` for
each `x₁` injects an uncountable set into `ℚ`) is Kreps's Problem 1.10, which we apply to the
restriction to the unit square. -/
theorem example_3_C_1_not_representable :
    ¬ ∃ u : (Fin 2 → ℝ) → ℝ, RepresentsOn (nonnegOrthant 2) u lexPref := by
  rintro ⟨u, hu⟩
  apply lexicographic_not_representable
  refine ⟨fun p => u ![p.1.val, p.2.val], fun p q => ?_⟩
  have hp : ![p.1.val, p.2.val] ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l
    · exact p.1.2.1
    · exact p.2.2.1
  have hq : ![q.1.val, q.2.val] ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l
    · exact q.1.2.1
    · exact q.2.2.1
  rw [← hu _ hp _ hq]
  simp only [LexicographicPreference, lexPref, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

/-- **Example 3.C.1 continued** (MWG, p. 47). Lexicographic preferences are not continuous:
`xⁿ = (1/n, 0) ≻ yⁿ = (0, 1)` for every `n`, but `(0, 1) ≻ (0, 0)` in the limit. -/
theorem example_3_C_1_not_continuous : ¬ PrefContinuous (nonnegOrthant 2) lexPref := by
  intro hc
  have hxs : ∀ n : ℕ, (![1 / ((n : ℝ) + 1), 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro n l
    fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      positivity
    · simp
  have hy : (![0, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l <;> norm_num
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro l
    fin_cases l <;> norm_num
  have hlim : Tendsto (fun n : ℕ => (![1 / ((n : ℝ) + 1), 0] : Fin 2 → ℝ)) atTop
      (𝓝 ![0, 0]) := by
    rw [tendsto_pi_nhds]
    intro l
    fin_cases l
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp
  have := hc _ (fun _ => ![0, 1]) _ _ hxs (fun _ => hy) h0 hy
    (fun n => Or.inl (by simp only [Matrix.cons_val_zero]; positivity)) hlim tendsto_const_nhds
  rcases this with h | ⟨-, h⟩ <;> norm_num at h

/-- The ambient extension of a utility on Kreps's orthant subtype, constant along `x ↦ x ⊔ 0`. -/
noncomputable def extendOrthant (v : Kreps.CompetitiveFirms.Preference.NonnegativeOrthant L → ℝ)
    (x : Fin L → ℝ) : ℝ := v ⟨x ⊔ 0, le_sup_right⟩

/-- On `ℝ^L_+` the extension agrees with the subtype utility. -/
theorem extendOrthant_apply (v : Kreps.CompetitiveFirms.Preference.NonnegativeOrthant L → ℝ)
    {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) : extendOrthant v x = v ⟨x, hx⟩ := by
  unfold extendOrthant
  congr
  exact sup_eq_left.mpr hx

/-- The extension of a continuous subtype utility is continuous on all of `ℝ^L`. -/
theorem extendOrthant_continuous {v : Kreps.CompetitiveFirms.Preference.NonnegativeOrthant L → ℝ}
    (hv : Continuous v) : Continuous (extendOrthant v) :=
  hv.comp ((continuous_pi fun l => (continuous_apply l).max continuous_const).subtype_mk _)

/-- A representation on Kreps's orthant subtype extends to a representation on `ℝ^L_+`. -/
theorem representsOn_extendOrthant {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    {v : Kreps.CompetitiveFirms.Preference.NonnegativeOrthant L → ℝ}
    (hv : Represents v (restrictPref (nonnegOrthant L) r)) :
    RepresentsOn (nonnegOrthant L) (extendOrthant v) r := by
  intro x hx y hy
  rw [extendOrthant_apply v hx, extendOrthant_apply v hy]
  exact hv ⟨x, hx⟩ ⟨y, hy⟩

/-- **Proposition 3.C.1** (MWG, p. 47) on `X = ℝ^L_+`. A continuous rational preference relation
has a continuous utility representation (Debreu's theorem; Kreps's Proposition 2.9, no
monotonicity needed). The utility is continuous on all of `ℝ^L`. -/
theorem proposition_3_C_1 {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (hc : PrefContinuous (nonnegOrthant L) r) :
    ∃ u : (Fin L → ℝ) → ℝ, Continuous u ∧ RepresentsOn (nonnegOrthant L) u r := by
  have hr' := (rationalOn_iff_rational _ r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  obtain ⟨v, hv, hvc⟩ := (proposition_2_9 L hr').mp hc'
  exact ⟨extendOrthant v, extendOrthant_continuous hvc, representsOn_extendOrthant hv⟩

/-- **Proposition 3.C.1** (MWG, p. 47) on any convex consumption set `X` (connected and
separable, as Kreps's general Debreu theorem requires): a continuous rational `≿` on `X` has a
utility representation continuous on `X`. -/
theorem proposition_3_C_1_convex {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hr : RationalOn X r) (hc : PrefContinuous X r) :
    ∃ u : (Fin L → ℝ) → ℝ, ContinuousOn u X ∧ RepresentsOn X u r := by
  classical
  have hr' := (rationalOn_iff_rational X r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX.isPreconnected
  obtain ⟨v, hv, hvc, -⟩ := continuous_represents_of_continuous_connected hr' hc'
  refine ⟨fun x => if h : x ∈ X then v ⟨x, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hvc using 1
    funext x
    simp [x.2]
  · intro x hx y hy
    simp only [hx, hy, ↓reduceDIte]
    exact hv ⟨x, hx⟩ ⟨y, hy⟩

/-- **Proposition 3.C.1, the book's proof** (MWG, pp. 47-49). For a continuous, rational and
monotone `≿` on `ℝ^L_+` (`L ≥ 1`), the diagonal utility `u(x) = α(x)`, where `α(x) ≥ 0` and
`α(x)e ∼ x`, is a continuous representation. Kreps's diagonal construction (Steps 2-5, pp.
37-38) carries out exactly the book's argument. -/
theorem proposition_3_C_1_monotone (hL : 0 < L) {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (hc : PrefContinuous (nonnegOrthant L) r)
    (hm : PrefMonotone (nonnegOrthant L) r) :
    ∃ u : (Fin L → ℝ) → ℝ, Continuous u ∧ RepresentsOn (nonnegOrthant L) u r ∧
      ∀ x ∈ nonnegOrthant L, 0 ≤ u x ∧ Indifferent r (fun _ => u x) x := by
  have hr' := (rationalOn_iff_rational _ r).mp hr
  have hc' := (prefContinuous_iff_continuousPreference hr).mp hc
  have hs : StrictAllIncreasePreference (restrictPref (nonnegOrthant L) r) :=
    fun x y hxy => hm y.1 y.2 x.1 x.2 hxy
  have hw := continuous_strictAllIncrease_monotone hr' hc' hs
  refine ⟨extendOrthant (DiagonalUtility hL hr' hc' hw),
    extendOrthant_continuous (diagonalUtility_continuous hL hr' hc' hw hs),
    representsOn_extendOrthant (diagonalUtility_represents hL hr' hc' hw hs), ?_⟩
  intro x hx
  rw [extendOrthant_apply _ hx]
  exact ⟨diagonalUtility_nonneg hL hr' hc' hw ⟨x, hx⟩,
    diagonalCoordinate_spec hL hr' hc' hw ⟨x, hx⟩⟩

/-- **Section 3.C** (MWG, p. 49). Any strictly increasing transformation `f ∘ u` of a utility
function representing `≿` also represents `≿`. -/
theorem representsOn_comp_strictMono {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) {f : ℝ → ℝ}
    (hf : StrictMono f) : RepresentsOn X (f ∘ u) r := by
  intro x hx y hy
  rw [hu x hx y hy, Function.comp_apply, Function.comp_apply, hf.le_iff_le]

/-- The strictly increasing but discontinuous transformation `t ↦ t + [t > 1]`. -/
noncomputable def jumpTransform (t : ℝ) : ℝ := t + if 1 < t then 1 else 0

/-- **Section 3.C** (MWG, p. 49). Not every utility representing a continuous `≿` is
continuous: on `ℝ¹_+`, `u(x) = x` and its discontinuous strictly increasing transformation
`x + [x > 1]` both represent the same continuous preference. -/
theorem discontinuous_representation :
    RepresentsOn (nonnegOrthant 1) (fun x => x 0) (utilityPref fun x => x 0) ∧
      RepresentsOn (nonnegOrthant 1) (jumpTransform ∘ fun x => x 0)
        (utilityPref fun x => x 0) ∧
      ¬ Continuous (jumpTransform ∘ fun x : Fin 1 → ℝ => x 0) := by
  have hmono : StrictMono jumpTransform := by
    intro a b hab
    unfold jumpTransform
    split_ifs <;> linarith
  refine ⟨representsOn_utilityPref _ _, representsOn_comp_strictMono
    (representsOn_utilityPref _ _) hmono, fun hcont => ?_⟩
  have hcont' : Continuous jumpTransform := by
    have : jumpTransform = (jumpTransform ∘ fun x : Fin 1 → ℝ => x 0) ∘ fun t => fun _ => t := by
      funext t
      rfl
    rw [this]
    exact hcont.comp (continuous_pi fun _ => continuous_id :
      Continuous fun t : ℝ => (fun _ : Fin 1 => t))
  have hlim : Tendsto jumpTransform (𝓝[>] 1) (𝓝 (jumpTransform 1)) :=
    hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto jumpTransform (𝓝[>] 1) (𝓝 (1 + 1)) := by
    have : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 1) (𝓝 (1 + 1)) :=
      ((continuous_id.add continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [jumpTransform, Set.mem_Ioi.mp ht]
  have := tendsto_nhds_unique hlim hlim2
  simp [jumpTransform] at this

/-- **Section 3.C** (MWG, p. 49). Monotonicity makes every representing utility increasing:
`u(x) > u(y)` whenever `x ≫ y`. -/
theorem utility_strict_of_monotone {X : Set (Fin L → ℝ)} {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r)
    (hm : PrefMonotone X r) {x y : Fin L → ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : ∀ l, y l < x l) : u y < u x :=
  (hu.strict_iff hx hy).mp (hm y hy x hx hxy)

/-- **Section 3.C** (MWG, p. 49). On a convex consumption set, `≿` is convex iff any utility
representing it is quasiconcave. -/
theorem prefConvex_iff_quasiconcaveOn {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) :
    PrefConvex X r ↔ QuasiconcaveOn ℝ X u := by
  rw [prefConvex_iff_of_convex hX, definition_M_C_3 hX]
  constructor
  · intro h t x hx x' hx' htx htx' α h0 h1
    rcases le_total (u x) (u x') with hle | hle
    · have := h x hx x hx x' hx' ((hu x hx x hx).mpr le_rfl) ((hu x' hx' x hx).mpr hle) α h0 h1
      exact htx.trans ((hu _ (hX hx hx' h0
        (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x hx).mp this)
    · have := h x' hx' x hx x' hx' ((hu x hx x' hx').mpr hle) ((hu x' hx' x' hx').mpr le_rfl)
        α h0 h1
      exact htx'.trans ((hu _ (hX hx hx' h0
        (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x' hx').mp this)
  · intro h x hx y hy z hz hyx hzx α h0 h1
    exact (hu _ (hX hy hz h0 (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) x hx).mpr
      (h (u x) y hy z hz ((hu y hy x hx).mp hyx) ((hu z hz x hx).mp hzx) α h0 h1)

/-- **Section 3.C** (MWG, p. 49). On a convex consumption set, `≿` is strictly convex iff any
utility representing it is strictly quasiconcave. -/
theorem prefStrictlyConvex_iff_strictlyQuasiconcaveOn {X : Set (Fin L → ℝ)} (hX : Convex ℝ X)
    {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn X u r) :
    PrefStrictlyConvex X r ↔ StrictlyQuasiconcaveOn X u := by
  constructor
  · intro h
    refine ⟨hX, fun x hx x' hx' hne α h0 h1 t ht ht' => ?_⟩
    have hmem := hX hx hx' h0.le (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)
    rcases le_total (u x) (u x') with hle | hle
    · have := h x hx x hx x' hx' ((hu x hx x hx).mpr le_rfl) ((hu x' hx' x hx).mpr hle) hne α
        h0 h1
      exact ht.trans_lt ((hu.strict_iff hmem hx).mp this)
    · have := h x' hx' x hx x' hx' ((hu x hx x' hx').mpr hle) ((hu x' hx' x' hx').mpr le_rfl)
        hne α h0 h1
      exact ht'.trans_lt ((hu.strict_iff hmem hx').mp this)
  · rintro ⟨-, h⟩ x hx y hy z hz hyx hzx hne α h0 h1
    exact (hu.strict_iff (hX hy hz h0.le (show (0 : ℝ) ≤ 1 - α by linarith) (by ring)) hx).mpr
      (h y hy z hz hne α h0 h1 (u x) ((hu y hy x hx).mp hyx) ((hu z hz x hx).mp hzx))

/-- The utility `g(x) = min(x, 1) + max(x - 2, 0)`, flat on `[1, 2]`. -/
noncomputable def flatUtility (x : Fin 1 → ℝ) : ℝ := min (x 0) 1 + max (x 0 - 2) 0

/-- **Section 3.C** (MWG, p. 50). A convex preference relation may have no concave utility
representation at all: the preference on `ℝ¹_+` represented by `min(x, 1) + max(x - 2, 0)`
(indifferent on `[1, 2]`, increasing elsewhere) is convex, but no utility representing it is
concave on `ℝ¹_+`. -/
theorem convex_pref_no_concave_utility :
    PrefConvex (nonnegOrthant 1) (utilityPref flatUtility) ∧
      ¬ ∃ v : (Fin 1 → ℝ) → ℝ, RepresentsOn (nonnegOrthant 1) v (utilityPref flatUtility) ∧
        ConcaveOn ℝ (nonnegOrthant 1) v := by
  have hmono : Monotone flatUtility := by
    intro x y hxy
    unfold flatUtility
    have := hxy 0
    exact add_le_add (min_le_min_right _ this) (max_le_max_right _ (by linarith))
  constructor
  · rw [prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant 1)
      (representsOn_utilityPref _ flatUtility)]
    rw [equation_M_C_7 (convex_nonnegOrthant 1)]
    intro x _ x' _ α h0 h1
    rcases le_total (x 0) (x' 0) with h | h
    · refine (min_le_left _ _).trans (hmono fun l => ?_)
      fin_cases l
      simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · refine (min_le_right _ _).trans (hmono fun l => ?_)
      fin_cases l
      simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  · rintro ⟨v, hv, hconc⟩
    have hp : ∀ c : ℝ, 0 ≤ c → (fun _ => c : Fin 1 → ℝ) ∈ nonnegOrthant 1 := fun c hc _ => hc
    have h12 : v (fun _ => 2) = v (fun _ => 1) :=
      (hv.indifferent_iff (hp 2 (by norm_num)) (hp 1 (by norm_num))).mp
        (by simp [Indifferent, utilityPref, flatUtility])
    have h23 : v (fun _ => 2) < v (fun _ => 3) :=
      (hv.strict_iff (hp 3 (by norm_num)) (hp 2 (by norm_num))).mp
        (by simp [Strict, utilityPref, flatUtility]; norm_num)
    have := hconc.2 (hp 1 (by norm_num)) (hp 3 (by norm_num))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • (fun _ => (1 : ℝ)) + (1 / 2 : ℝ) • fun _ => (3 : ℝ) :
        Fin 1 → ℝ) = fun _ => 2 := by
      funext _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
    rw [hmid, smul_eq_mul, smul_eq_mul] at this
    linarith

/-- **Exercise 3.C.4** (MWG, p. 96). A preference relation that is representable by a utility
function but not continuous: on `ℝ¹_+`, the one represented by `u(x) = [x > 0]`. -/
theorem exercise_3_C_4 :
    RepresentsOn (nonnegOrthant 1) (fun x => if 0 < x 0 then (1 : ℝ) else 0)
        (utilityPref fun x => if 0 < x 0 then (1 : ℝ) else 0) ∧
      ¬ PrefContinuous (nonnegOrthant 1)
        (utilityPref fun x => if 0 < x 0 then (1 : ℝ) else 0) := by
  refine ⟨representsOn_utilityPref _ _, fun hc => ?_⟩
  have hxs : ∀ n : ℕ, (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ) ∈ nonnegOrthant 1 :=
    fun n _ => by positivity
  have hy : (fun _ => 1 : Fin 1 → ℝ) ∈ nonnegOrthant 1 := fun _ => zero_le_one
  have hlim : Tendsto (fun n : ℕ => (fun _ => 1 / ((n : ℝ) + 1) : Fin 1 → ℝ)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := hc _ (fun _ => fun _ => 1) 0 _ hxs (fun _ => hy) (fun _ => le_rfl) hy
    (fun n => by
      simp only [utilityPref, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, ↓reduceIte,
        zero_lt_one, le_refl]) hlim tendsto_const_nhds
  simp only [utilityPref, Pi.zero_apply, lt_irrefl, ↓reduceIte, zero_lt_one] at this
  linarith

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean`.

# The consumer's problem and its basic properties

Kreps I, Proposition 3.1 and Definition 3.2, pp. 52-54. Demand is the full set
of utility-maximizing budget-feasible bundles. Continuous utility guarantees
existence; quasi-concavity gives a convex solution set and strict quasi-concavity
gives uniqueness. Local insatiability implies exhaustion of the budget.
All results permit zero income; none assumes a maximizer as an existence premise.
-/

namespace Kreps.CompetitiveFirms.Consumer

open scoped NNReal

/-- **Definition 3.2:** Marshallian demand is the full solution set of the consumer's problem. -/
def MarshallianDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  PrefChoice (UtilityPref u) (BudgetSet p y)

/-- Demand membership consists precisely of budget feasibility and utility optimality. -/
theorem mem_marshallianDemand_iff {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔
      x ∈ BudgetSet p y ∧ ∀ z ∈ BudgetSet p y, u z ≤ u x := Iff.rfl

/-- The alternative Mathlib formulation identifies demand with feasible global maximizers. -/
theorem mem_marshallianDemand_iff_isMaxOn {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔ x ∈ BudgetSet p y ∧ IsMaxOn u (BudgetSet p y) x := Iff.rfl

/-- **Proposition 3.1(a):** positive joint scaling of prices and income preserves all solutions. -/
theorem proposition_3_1a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y := by
  simp only [MarshallianDemand, budgetSet_scale]

/-- **Proposition 3.1(b):** a continuous utility attains its maximum on every budget set. -/
theorem proposition_3_1b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Nonempty := by
  obtain ⟨x, hx, hm⟩ := (budgetSet_isCompact p y).exists_isMaxOn
    (budgetSet_nonempty p y) hu.continuousOn
  exact ⟨x, hx, hm⟩

/-- At zero income, every utility has the unique feasible bundle as its unique demand. -/
theorem marshallianDemand_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : MarshallianDemand u p 0 = {ZeroBundle k} := by
  ext x
  simp only [MarshallianDemand, PrefChoice, UtilityPref, budgetSet_zero, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

/-- **Proposition 3.1(c):** quasi-concavity makes the entire demand set convex. -/
theorem proposition_3_1c_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (MarshallianDemand u p y) := by
  intro x hx z hz a ha
  refine ⟨budgetSet_convex p y x hx.1 z hz.1 a ha, fun w hw => ?_⟩
  exact (le_min (hx.2 w hw) (hz.2 w hw)).trans (hu x z a ha)

/-- Strict quasi-concavity permits at most one budget-feasible maximizer. -/
theorem marshallianDemand_subsingleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Subsingleton := by
  intro x hx z hz
  by_contra hne
  have hbetter := hu x z hne (hx.2 z hz.1) (1 / 2) (by constructor <;> norm_num)
  have hfeasible := budgetSet_convex p y x hx.1 z hz.1 (1 / 2)
    (by constructor <;> norm_num)
  exact not_lt_of_ge (hz.2 _ hfeasible) hbetter

/-- **Proposition 3.1(c):** continuous strictly quasi-concave utility has exactly one solution. -/
theorem proposition_3_1c_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u)
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : ∃! x, x ∈ MarshallianDemand u p y := by
  obtain ⟨x, hx⟩ := proposition_3_1b hc p y
  exact ⟨x, hx, fun z hz => marshallianDemand_subsingleton hu p y hz hx⟩

/-- Local insatiability excludes a preference-best point with strictly slack expenditure. -/
theorem preferenceChoice_exhausts_budget {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : LocallyInsatiable r)
    (p : PositivePrices k) (y : ℝ≥0) {x : NonnegativeOrthant k}
    (hx : x ∈ PrefChoice r (BudgetSet p y)) : Expenditure p x = (y : ℝ) := by
  apply le_antisymm hx.1
  by_contra hnot
  have hslack : Expenditure p x < (y : ℝ) := lt_of_not_ge hnot
  have hopen : IsOpen {z : NonnegativeOrthant k | Expenditure p z < (y : ℝ)} :=
    isOpen_lt (expenditure_continuous p) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hslack
  obtain ⟨z, hzx, hbetter⟩ := hr x (ε / 2) (by positivity)
  have hzlt : Expenditure p z < (y : ℝ) :=
    hball (show z ∈ Metric.ball x ε from by change dist z x < ε; linarith)
  have hz : z ∈ BudgetSet p y := hzlt.le
  exact hbetter.2 (hx.2 z hz)

/-- **Proposition 3.1(d):** locally insatiable consumers spend their entire income at a solution. -/
theorem proposition_3_1d {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p y) :
    Expenditure p x = (y : ℝ) := preferenceChoice_exhausts_budget hu p y hx

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean`.

# Correspondences and parametric maxima

Kreps I, Appendix 4, pp. 471-477. The book's upper semicontinuity is the
sequential closed-graph condition. It must not be confused with open-set upper
hemicontinuity in the absence of a local compact bound. These general lemmas
provide the existence and limit steps used in the maximum theorem.
-/

namespace Kreps.CompetitiveFirms.Consumer

open Filter Set
open scoped Topology

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Definition A4.2a: membership is preserved under simultaneous sequential limits. -/
def SequentialUpper (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (x : ℕ → X) (p₀ : P) (x₀ : X),
    Tendsto p atTop (𝓝 p₀) → Tendsto x atTop (𝓝 x₀) →
    (∀ n, x n ∈ A (p n)) → x₀ ∈ A p₀

/-- Definition A4.2b: every feasible limit point has a feasible companion sequence. -/
def SequentialLower (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (p₀ : P), Tendsto p atTop (𝓝 p₀) →
    ∀ x₀ ∈ A p₀, ∃ x : ℕ → X, (∀ᶠ n in atTop, x n ∈ A (p n)) ∧
      Tendsto x atTop (𝓝 x₀)

/-- The maximizing correspondence for an objective depending on the parameter. -/
def ParametricMaxima (A : P → Set X) (F : P → X → ℝ) (p : P) : Set X :=
  {x | x ∈ A p ∧ ∀ y ∈ A p, F p y ≤ F p x}

omit [TopologicalSpace P] in
/-- Compact, nonempty feasible sets give nonempty maximizing sets. -/
theorem parametricMaxima_nonempty {A : P → Set X} {F : P → X → ℝ} {p : P}
    (hA : IsCompact (A p)) (hne : (A p).Nonempty) (hF : Continuous (F p)) :
    (ParametricMaxima A F p).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hA.exists_isMaxOn hne hF.continuousOn
  exact ⟨x, hx, hm⟩

/-- The closed-graph step of Berge's theorem, using the book's sequential conventions. -/
theorem parametricMaxima_sequentialUpper {A : P → Set X} {F : P → X → ℝ}
    (hA : SequentialUpper A) (hL : SequentialLower A)
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    SequentialUpper (ParametricMaxima A F) := by
  intro p x p₀ x₀ hp hx hm
  refine ⟨hA p x p₀ x₀ hp hx (fun n => (hm n).1), ?_⟩
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hL p p₀ hp y hy
  exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
    (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
    (hz.mono fun n hn => (hm n).2 (z n) hn)

/-- A compact local bound converts the book's upper condition to Mathlib hemicontinuity. -/
theorem sequentialUpper_upperHemicontinuousAt {A : P → Set X} {p₀ : P}
    [(𝓝 p₀).IsCountablyGenerated] (hA : SequentialUpper A)
    {K : Set X} (hK : IsSeqCompact K) (hb : ∀ᶠ p in 𝓝 p₀, A p ⊆ K) :
    UpperHemicontinuousAt A p₀ := by
  apply UpperHemicontinuousAt.of_sequences hK hb
  intro p hp x hx x₀ hlim
  exact hA p x p₀ x₀ hp hlim hx

/-- Continuous feasible selections through each point imply the book's lower condition. -/
theorem sequentialLower_of_continuous_selections {A : P → Set X}
    (h : ∀ p x, x ∈ A p → ∃ s : P → X,
      Continuous s ∧ s p = x ∧ ∀ q, s q ∈ A q) : SequentialLower A := by
  intro p p₀ hp x₀ hx₀
  obtain ⟨s, hs, hsp, hmem⟩ := h p₀ x₀ hx₀
  refine ⟨s ∘ p, Eventually.of_forall (fun n => hmem (p n)), ?_⟩
  simpa only [hsp] using hs.continuousAt.tendsto.comp hp

/-- A local compact container for all nearby feasible sets (Appendix 4). -/
def LocalCompactBound (A : P → Set X) : Prop :=
  ∀ p, ∃ K : Set X, IsCompact K ∧ ∀ᶠ q in 𝓝 p, A q ⊆ K

/-- The supremum value of a parameterized optimization problem. -/
noncomputable def ParametricValue (A : P → Set X) (F : P → X → ℝ) (p : P) : ℝ :=
  sSup (F p '' A p)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- An attained maximum evaluates the supremum without any choice of maximizer. -/
theorem parametricValue_eq_of_maximum {A : P → Set X} {F : P → X → ℝ} {p : P} {x : X}
    (hx : x ∈ ParametricMaxima A F p) : ParametricValue A F p = F p x := by
  apply csSup_eq_of_is_forall_le_of_forall_le_imp_ge
  · exact ⟨F p x, x, hx.1, rfl⟩
  · rintro v ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · intro b hb
    exact hb _ ⟨x, hx.1, rfl⟩

/-- The maximum-value continuity step, with existence separated from the limit argument. -/
theorem parametricValue_continuous [SequentialSpace P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hupper : SequentialUpper (ParametricMaxima A F))
    (hne : ∀ p, (ParametricMaxima A F p).Nonempty)
    (hbound : LocalCompactBound (ParametricMaxima A F))
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    Continuous (ParametricValue A F) := by
  classical
  choose s hs using hne
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hpn := hp.comp hns
  obtain ⟨K, hK, hb⟩ := hbound p₀
  have hev : ∀ᶠ n in atTop, s (p (ns n)) ∈ K := by
    filter_upwards [hpn hb] with n hn
    exact hn (hs _)
  obtain ⟨x, _, ms, hms, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hpm := hpn.comp hms.tendsto_atTop
  have hx : x ∈ ParametricMaxima A F p₀ :=
    hupper (fun n => p (ns (ms n))) (fun n => s (p (ns (ms n))))
      p₀ x hpm hlim (fun n => hs _)
  refine ⟨ms, ?_⟩
  have ht := hF.continuousAt.tendsto.comp (hpm.prodMk_nhds hlim)
  have heq : (fun n => ParametricValue A F (p (ns (ms n)))) =
      (fun n => F (p (ns (ms n))) (s (p (ns (ms n))))) := by
    funext n
    exact parametricValue_eq_of_maximum (hs _)
  change Tendsto (fun n => ParametricValue A F (p (ns (ms n)))) atTop
    (𝓝 (ParametricValue A F p₀))
  rw [heq, parametricValue_eq_of_maximum hx]
  exact ht

/-- Local compact containment passes to every pointwise smaller correspondence. -/
theorem LocalCompactBound.mono {A B : P → Set X} (h : LocalCompactBound B)
    (hab : ∀ p, A p ⊆ B p) : LocalCompactBound A := by
  intro p
  obtain ⟨K, hK, hb⟩ := h p
  exact ⟨K, hK, hb.mono (fun q hq => (hab q).trans hq)⟩

/-- Closed-graph fibers are closed in first-countable spaces. -/
theorem SequentialUpper.isClosed [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (p : P) : IsClosed (A p) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx ht
  exact h (fun _ => p) x p x₀ tendsto_const_nhds ht hx

/-- The book's closed-graph condition and a local compact bound imply compact values. -/
theorem SequentialUpper.isCompact [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (hb : LocalCompactBound A) (p : P) : IsCompact (A p) := by
  obtain ⟨K, hK, hlocal⟩ := hb p
  exact hK.of_isClosed_subset (h.isClosed p) hlocal.self_of_nhds

/-- Corollary A4.8's singleton step, without needing a utility function. -/
theorem continuous_of_singleton_correspondence [FirstCountableTopology P]
    [FirstCountableTopology X] {s : P → X}
    (hu : SequentialUpper (fun p => {s p}))
    (hb : LocalCompactBound (fun p => {s p})) : Continuous s := by
  apply upperHemicontinuous_singleton_iff.mp
  intro p
  obtain ⟨K, hK, hk⟩ := hb p
  exact sequentialUpper_upperHemicontinuousAt hu hK.isSeqCompact hk

/-- Equality of objective suprema expressed by equality of all real upper bounds.
This avoids assigning a real value to the supremum of an unbounded set. -/
def SameObjectiveUpperBounds (A B : P → Set X) (F : P → X → ℝ) : Prop :=
  ∀ p r, (∀ x ∈ A p, F p x ≤ r) ↔ (∀ x ∈ B p, F p x ≤ r)

/-- Berge's auxiliary-correspondence form: the feasible set itself need not be compact.
The nonempty auxiliary fibers make the convention used in the source proof explicit. -/
theorem maximum_theorem_auxiliary [FirstCountableTopology P] [FirstCountableTopology X]
    {A B : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper B) (hb : LocalCompactBound B)
    (hne : ∀ p, (B p).Nonempty) (hba : ∀ p, B p ⊆ A p)
    (hzb : ∀ p, ParametricMaxima A F p ⊆ B p)
    (hsup : SameObjectiveUpperBounds A B F) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) := by
  have hn (p) : (ParametricMaxima A F p).Nonempty := by
    have hc : Continuous (F p) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x, hx, hmax⟩ := parametricMaxima_nonempty (hu.isCompact hb p) (hne p) hc
    exact ⟨x, hba p hx, (hsup p (F p x)).mpr hmax⟩
  have hz : SequentialUpper (ParametricMaxima A F) := by
    intro p x p₀ x₀ hp hx hm
    have hxB : x₀ ∈ B p₀ := hu p x p₀ x₀ hp hx (fun n => hzb _ (hm n))
    refine ⟨hba _ hxB, ?_⟩
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hl p p₀ hp y hy
    exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
      (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
      (hz.mono fun n hn => (hm n).2 (z n) hn)
  have hbound := hb.mono hzb
  exact ⟨hn, hz, hbound, parametricValue_continuous hz hn hbound hF⟩

/-- The compact-feasible-set version used for consumer budgets, including zero income. -/
theorem maximum_theorem [FirstCountableTopology P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper A) (hb : LocalCompactBound A)
    (hne : ∀ p, (A p).Nonempty) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) :=
  maximum_theorem_auxiliary hF hl hu hb hne (fun _ => Subset.rfl)
    (fun _ _ hx => hx.1) (fun _ _ => Iff.rfl)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- For nonempty objectives with finite upper bounds, the auxiliary theorem's upper-bound
formulation is exactly equality of the printed real suprema. -/
theorem sameObjectiveUpperBounds_iff_value_eq {A B : P → Set X} {F : P → X → ℝ}
    (ha : ∀ p, (A p).Nonempty) (hb : ∀ p, (B p).Nonempty)
    (hba : ∀ p, BddAbove (F p '' A p)) (hbb : ∀ p, BddAbove (F p '' B p)) :
    SameObjectiveUpperBounds A B F ↔ ∀ p, ParametricValue A F p = ParametricValue B F p := by
  have hA (p : P) (r : ℝ) : ParametricValue A F p ≤ r ↔ ∀ x ∈ A p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hba p) ((ha p).image (F p))]
    simp
  have hB (p : P) (r : ℝ) : ParametricValue B F p ≤ r ↔ ∀ x ∈ B p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hbb p) ((hb p).image (F p))]
    simp
  constructor
  · intro h p
    apply le_antisymm
    · exact (hA p _).mpr ((h p _).mpr ((hB p _).mp le_rfl))
    · exact (hB p _).mpr ((h p _).mp ((hA p _).mp le_rfl))
  · intro h p r
    rw [← hA, ← hB, h p]

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean`.

# Continuity and local boundedness of the budget correspondence

Kreps I, the proof of Proposition 3.3, pp. 55-56. The graph is closed and nearby
budgets lie in a common compact coordinate box. For lower semicontinuity we use
the printed recovery formula `(y'/y) * (p · x)/(p' · x) * x`, with the zero
bundle handled separately. The formula supplies a continuous feasible selection
through every feasible bundle, including the zero-income case.
-/

namespace Kreps.CompetitiveFirms.Consumer

open scoped NNReal Topology

/-- The full parameter domain, including zero income but excluding zero prices. -/
abbrev PriceIncome (k : ℕ) := PositivePrices k × ℝ≥0

/-- Scale a nonnegative bundle by a nonnegative scalar. -/
def ScaleBundle {k : ℕ} (a : ℝ≥0) (x : NonnegativeOrthant k) : NonnegativeOrthant k :=
  ⟨fun j => (a : ℝ) * x.val j, fun j => mul_nonneg a.property (x.property j)⟩

/-- Scaling zero consumption leaves it unchanged. -/
theorem scaleBundle_zero {k : ℕ} (a : ℝ≥0) : ScaleBundle a (ZeroBundle k) = ZeroBundle k := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle, ZeroBundle]

/-- Scaling by one leaves the whole bundle unchanged. -/
theorem scaleBundle_one {k : ℕ} (x : NonnegativeOrthant k) : ScaleBundle 1 x = x := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle]

/-- Expenditure scales linearly in consumption. -/
theorem expenditure_scaleBundle {k : ℕ} (p : PositivePrices k) (a : ℝ≥0)
    (x : NonnegativeOrthant k) : Expenditure p (ScaleBundle a x) = a * Expenditure p x := by
  simp only [Expenditure, ScaleBundle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every nonzero nonnegative bundle costs strictly more than zero at strictly positive prices. -/
theorem expenditure_pos {k : ℕ} (p : PositivePrices k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : 0 < Expenditure p x := by
  have hn : Expenditure p x ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    funext j
    have h := commodity_expenditure_le p x j
    have hp := p.property j
    have hxj : 0 ≤ x.val j := x.property j
    change x.val j = 0
    rw [he] at h
    nlinarith
  exact lt_of_le_of_ne (expenditure_nonneg p x) hn.symm

/-- For a fixed bundle, expenditure varies continuously with the price vector. -/
theorem expenditure_price_continuous {k : ℕ} (x : NonnegativeOrthant k) :
    Continuous (fun p : PositivePrices k => Expenditure p x) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

/-- Joint continuity in prices and consumption gives closed budget graphs. -/
theorem expenditure_joint_continuous {k : ℕ} :
    Continuous (fun z : PositivePrices k × NonnegativeOrthant k => Expenditure z.1 z.2) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

/-- The exact nonnegative multiplier in the book's recovery sequence. -/
noncomputable def BudgetAdjustmentFactor {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : ℝ≥0 :=
  ⟨(η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x),
    mul_nonneg (div_nonneg η.2.property θ.2.property)
      (div_nonneg (expenditure_nonneg θ.1 x) (expenditure_nonneg η.1 x))⟩

/-- Adjust the reference bundle to the new prices and income by the printed scaling formula. -/
noncomputable def BudgetAdjustment {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : NonnegativeOrthant k :=
  ScaleBundle (BudgetAdjustmentFactor θ x η) x

/-- The recovery multiplier equals one at its positive-income, nonzero reference point. -/
theorem budgetAdjustment_self {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ≠ ZeroBundle k) : BudgetAdjustment θ x θ = x := by
  have hf : BudgetAdjustmentFactor θ x θ = 1 := by
    apply NNReal.coe_injective
    change (θ.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure θ.1 x) = 1
    rw [div_self hy.ne', div_self (expenditure_pos θ.1 hx).ne', one_mul]
  rw [BudgetAdjustment, hf, scaleBundle_one]

/-- Every adjusted bundle remains feasible at its new prices and income. -/
theorem budgetAdjustment_feasible {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ∈ BudgetSet θ.1 θ.2) (η : PriceIncome k) :
    BudgetAdjustment θ x η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    change Expenditure η.1 (ScaleBundle _ (ZeroBundle k)) ≤ (η.2 : ℝ)
    rw [scaleBundle_zero, expenditure_zero]
    exact η.2.property
  change Expenditure η.1 (ScaleBundle _ x) ≤ (η.2 : ℝ)
  rw [expenditure_scaleBundle]
  change ((η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x)) *
    Expenditure η.1 x ≤ (η.2 : ℝ)
  rw [mul_assoc, div_mul_cancel₀ _ (expenditure_pos η.1 hx0).ne']
  calc
    _ ≤ ((η.2 : ℝ) / θ.2) * θ.2 :=
      mul_le_mul_of_nonneg_left hx (div_nonneg η.2.property θ.2.property)
    _ = _ := div_mul_cancel₀ _ hy.ne'

/-- The recovery bundle is continuous in the new parameters when the reference is nonzero. -/
theorem budgetAdjustment_continuous {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : Continuous (BudgetAdjustment θ x) := by
  have hf : Continuous (fun η : PriceIncome k => (BudgetAdjustmentFactor θ x η : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const (θ.2 : ℝ)).mul
      (continuous_const.div ((expenditure_price_continuous x).comp continuous_fst)
        (fun η => (expenditure_pos η.1 hx).ne'))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact hf.mul continuous_const

/-- Every feasible reference bundle admits a global continuous feasible recovery selection. -/
theorem budgetSet_continuous_selection {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (hx : x ∈ BudgetSet θ.1 θ.2) :
    ∃ s : PriceIncome k → NonnegativeOrthant k, Continuous s ∧ s θ = x ∧
      ∀ η, s η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    exact ⟨fun _ => ZeroBundle k, continuous_const, rfl,
      fun η => by change Expenditure η.1 (ZeroBundle k) ≤ (η.2 : ℝ)
                  rw [expenditure_zero]; exact η.2.property⟩
  have hy : 0 < (θ.2 : ℝ) := (expenditure_pos θ.1 hx0).trans_le hx
  exact ⟨BudgetAdjustment θ x, budgetAdjustment_continuous θ hx0,
    budgetAdjustment_self θ hy hx0, budgetAdjustment_feasible θ hy hx⟩

/-- The budget correspondence is lower semicontinuous, including at zero income. -/
theorem budgetSet_sequentialLower {k : ℕ} :
    SequentialLower (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) :=
  sequentialLower_of_continuous_selections budgetSet_continuous_selection

/-- Limits of feasible bundles are feasible at the limiting prices and income. -/
theorem budgetSet_sequentialUpper {k : ℕ} :
    SequentialUpper (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ x θ₀ x₀ hθ hx hm
  have he := expenditure_joint_continuous.continuousAt.tendsto.comp
    ((continuous_fst.continuousAt.tendsto.comp hθ).prodMk_nhds hx)
  have hy := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hθ
  exact le_of_tendsto_of_tendsto he hy (Filter.Eventually.of_forall hm)

/-- All nearby budgets fit in one compact coordinate box. -/
theorem budgetSet_localCompactBound {k : ℕ} :
    LocalCompactBound (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ
  let b : Fin k → ℝ := fun j => ((θ.2 : ℝ) + 1) / (θ.1.val j / 2)
  let K := (Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹' Set.Icc 0 b
  have hK : IsCompact K :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  refine ⟨K, hK, ?_⟩
  have hyc : Continuous (fun η : PriceIncome k => (η.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hy : ∀ᶠ η : PriceIncome k in 𝓝 θ, (η.2 : ℝ) < (θ.2 : ℝ) + 1 :=
    (hyc.continuousAt (x := θ)).eventually
      (isOpen_Iio.mem_nhds (show (θ.2 : ℝ) < (θ.2 : ℝ) + 1 by linarith))
  have hp : ∀ᶠ η : PriceIncome k in 𝓝 θ, ∀ j, θ.1.val j / 2 < η.1.val j := by
    apply Filter.eventually_all.mpr
    intro j
    have hjc : Continuous (fun η : PriceIncome k => η.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have hj : θ.1.val j / 2 < θ.1.val j := by have h := θ.1.property j; linarith
    exact hjc.continuousAt.eventually (isOpen_Ioi.mem_nhds hj)
  filter_upwards [hy, hp] with η hy hp
  intro x hx
  refine ⟨x.property, fun j => ?_⟩
  apply (le_div_iff₀ (by have h := θ.1.property j; positivity)).mpr
  have h₁ := commodity_expenditure_le η.1 x j
  have h₂ := mul_le_mul_of_nonneg_right (hp j).le (x.property j)
  change Expenditure η.1 x ≤ (η.2 : ℝ) at hx
  change x.val j * (θ.1.val j / 2) ≤ (θ.2 : ℝ) + 1
  nlinarith

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean`.

# Marshallian demand and indirect utility

Kreps I, Definition 3.2 and Proposition 3.3, pp. 54-56. The budget correspondence
satisfies all hypotheses of the maximum theorem, so demand is nonempty, locally
bounded and upper semicontinuous, and indirect utility is continuous. The domain
includes zero income. On every subset where demand is singleton-valued its
selection is relatively continuous, which includes the book's open subsets.
-/

namespace Kreps.CompetitiveFirms.Consumer

open scoped NNReal Topology

/-- **Definition 3.2:** the value of the consumer's problem, attained for continuous utility. -/
noncomputable def IndirectUtility {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : ℝ := sSup (u '' BudgetSet p y)

/-- Every demanded bundle gives exactly the indirect utility value. -/
theorem indirectUtility_eq_of_mem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    {p : PositivePrices k} {y : ℝ≥0} {x : NonnegativeOrthant k}
    (hx : x ∈ MarshallianDemand u p y) : IndirectUtility u p y = u x :=
  parametricValue_eq_of_maximum (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ z => u z) (p := (p, y)) hx

/-- At zero income, indirect utility equals the utility of consuming nothing. -/
theorem indirectUtility_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : IndirectUtility u p 0 = u (ZeroBundle k) := by
  apply indirectUtility_eq_of_mem
  rw [marshallianDemand_zero]
  exact Set.mem_singleton _

/-- **Proposition 3.3(a):** demand and indirect utility are homogeneous of degree zero. -/
theorem proposition_3_3a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y ∧
      IndirectUtility u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = IndirectUtility u p y := by
  refine ⟨proposition_3_1a u a ha p y, ?_⟩
  simp only [IndirectUtility, budgetSet_scale]

/-- Berge's theorem applies with every budget-continuity and compactness hypothesis discharged. -/
theorem consumer_maximum_theorem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    (∀ θ : PriceIncome k, (MarshallianDemand u θ.1 θ.2).Nonempty) ∧
      SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  maximum_theorem (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ x => u x) (hu.comp continuous_snd) budgetSet_sequentialLower
    budgetSet_sequentialUpper budgetSet_localCompactBound (fun θ => budgetSet_nonempty θ.1 θ.2)

/-- **Proposition 3.3(b):** demand is upper semicontinuous in the book's closed-graph convention. -/
theorem proposition_3_3b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.1

/-- The same demand correspondence has a common compact bound around each parameter. -/
theorem marshallianDemand_localCompactBound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.1

/-- Each complete set of demanded bundles is compact. -/
theorem marshallianDemand_isCompact {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (MarshallianDemand u p y) :=
  (proposition_3_3b hu).isCompact (marshallianDemand_localCompactBound hu) (p, y)

/-- Demand also satisfies Mathlib's open-set definition of upper hemicontinuity. -/
theorem marshallianDemand_upperHemicontinuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    UpperHemicontinuous (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) := by
  intro θ
  obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ
  exact sequentialUpper_upperHemicontinuousAt (proposition_3_3b hu) hK.isSeqCompact hlocal

/-- **Proposition 3.3(c):** indirect utility is continuous even at zero income. -/
theorem proposition_3_3c {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.2

/-- **Proposition 3.3(b):** a unique demand selection is continuous on its parameter subset. -/
theorem proposition_3_3b_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (S : Set (PriceIncome k)) (s : S → NonnegativeOrthant k)
    (hs : ∀ θ : S, MarshallianDemand u θ.val.1 θ.val.2 = {s θ}) : Continuous s := by
  apply continuous_of_singleton_correspondence
  · intro θ x θ₀ x₀ hθ hx hm
    have hmem : x₀ ∈ MarshallianDemand u θ₀.val.1 θ₀.val.2 :=
      proposition_3_3b hu (fun n => (θ n).val) x θ₀.val x₀
        (continuous_subtype_val.continuousAt.tendsto.comp hθ) hx
        (fun n => by
          change x n ∈ MarshallianDemand u (θ n).val.1 (θ n).val.2
          rw [hs (θ n)]
          exact hm n)
    rwa [hs θ₀] at hmem
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ.val
    refine ⟨K, hK, ?_⟩
    have hrestricted := (continuous_subtype_val.continuousAt (x := θ)).eventually hlocal
    filter_upwards [hrestricted] with η hη
    rwa [hs η] at hη

end Kreps.CompetitiveFirms.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean`.

# The utility maximization problem

MWG, Section 3.D, pp. 50-57.

* Compactness of `B_{p,w}` for `p ≫ 0`, and Proposition 3.D.1: a continuous utility attains its
  maximum on the budget set (for every `w ≥ 0`).
* Proposition 3.D.2: (i) homogeneity of degree zero (no assumption on `u`), (ii) Walras' law
  from local nonsatiation (no sign condition on `p` is needed), (iii) convexity of `x(p, w)`
  for quasiconcave `u` (convex `≿`) and single-valuedness for strictly quasiconcave `u`
  (strictly convex `≿`). Bridges to Chapter 2's `HomogeneousZeroCorr` and `WalrasLawCorr`.
* The Kuhn-Tucker conditions (3.D.1)-(3.D.4) at every solution with `p ≫ 0` and `u`
  differentiable at the solution, proved directly from feasible directions (no constraint
  qualification is needed, as footnote 8 says); (3.D.5); footnote 10; the multiplier is the
  marginal utility of wealth (p. 54); sufficiency of the conditions under (M.K.9) or
  concavity (p. 55, small type).
* Proposition 3.D.3: the indirect utility function is (i) homogeneous of degree zero,
  (ii) strictly increasing in `w` and nonincreasing in `p`, (iii) quasiconvex in `(p, w)`,
  (iv) continuous on `(p, w) ≫ 0` (Berge's theorem, through Kreps's Proposition 3.3). The
  dependence `ṽ = f ∘ v` on the utility representation (p. 57).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- Each coordinate of a budget bundle satisfies `x_l ≤ w / p_l` (MWG, p. 51). -/
theorem budgetSet_coord_le {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (l : Fin L) : x l ≤ w / p l := by
  have h : p l * x l ≤ p ⬝ᵥ x :=
    Finset.single_le_sum (f := fun k => p k * x k)
      (fun k _ => mul_nonneg (hp k).le (hx.1 k)) (Finset.mem_univ l)
  rw [le_div_iff₀ (hp l)]
  linarith [hx.2]

/-- The Walrasian budget set is closed. -/
theorem isClosed_budgetSet (p : Fin L → ℝ) (w : ℝ) : IsClosed (budgetSet p w) := by
  have h1 : IsClosed (nonnegOrthant L) := by
    have : nonnegOrthant L = ⋂ l, {x : Fin L → ℝ | 0 ≤ x l} := by
      ext x
      simp [nonnegOrthant]
    rw [this]
    exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)
  have h2 : IsClosed {x : Fin L → ℝ | p ⬝ᵥ x ≤ w} := by
    apply isClosed_le _ continuous_const
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  exact h1.inter h2

/-- **Proposition 3.D.1, proof** (MWG, p. 51). For `p ≫ 0` the budget set is compact. -/
theorem isCompact_budgetSet {p : Fin L → ℝ} (hp : StrictlyPositive p) (w : ℝ) :
    IsCompact (budgetSet p w) :=
  (isCompact_Icc (a := (0 : Fin L → ℝ)) (b := fun l => w / p l)).of_isClosed_subset
    (isClosed_budgetSet p w) fun _ hx => ⟨fun l => hx.1 l, fun l => budgetSet_coord_le hp hx l⟩

/-- The zero bundle is affordable at nonnegative wealth. -/
theorem zero_mem_budgetSet (p : Fin L → ℝ) {w : ℝ} (hw : 0 ≤ w) : (0 : Fin L → ℝ) ∈ budgetSet p w :=
  ⟨fun _ => le_rfl, by simpa using hw⟩

/-- **Proposition 3.D.1** (MWG, p. 50). If `p ≫ 0` and `u` is continuous (on `ℝ^L_+`), the
utility maximization problem has a solution, for every wealth `w ≥ 0`. -/
theorem proposition_3_D_1 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    (walrasianDemand u p w).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_budgetSet hp w).exists_isMaxOn
    ⟨0, zero_mem_budgetSet p hw⟩ (hu.mono fun _ hx => hx.1)
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- A continuous utility is bounded above on a budget set with `p ≫ 0`. -/
theorem bddAbove_image_budgetSet {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (w : ℝ) : BddAbove (u '' budgetSet p w) :=
  (isCompact_budgetSet hp w).bddAbove_image (hu.mono fun _ hx => hx.1)

/-- Every affordable bundle gives at most the indirect utility. -/
theorem le_indirectUtility {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ budgetSet p w) : u x ≤ indirectUtility u p w :=
  le_csSup (bddAbove_image_budgetSet hu hp w) ⟨x, hx, rfl⟩

/-- **Proposition 3.D.2(i)** (MWG, p. 52). Walrasian demand is homogeneous of degree zero:
`x(αp, αw) = x(p, w)` for `α > 0`; no assumption on `u` is needed. -/
theorem proposition_3_D_2_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) {α : ℝ}
    (ha : 0 < α) : walrasianDemand u (α • p) (α * w) = walrasianDemand u p w := by
  simp only [walrasianDemand, walrasianDemandOn, budgetSetOn_nonnegOrthant, budgetSet_smul p w ha]

/-- **Proposition 3.D.2(i)** in Chapter 2's terms (Definition 2.E.1). -/
theorem homogeneousZeroCorr_walrasianDemand (u : (Fin L → ℝ) → ℝ) :
    HomogeneousZeroCorr (walrasianDemand u) :=
  fun p w _ _ ha => proposition_3_D_2_i u p w ha

/-- The spending change from `x` to `y` is at most `∑ |p_l|` times their Euclidean distance. -/
theorem dotProduct_sub_le_euclidDist (p x y : Fin L → ℝ) :
    p ⬝ᵥ y - p ⬝ᵥ x ≤ (∑ l, |p l|) * euclidDist y x := by
  rw [← dotProduct_sub, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  calc p l * (y - x) l ≤ |p l * (y - x) l| := le_abs_self _
    _ = |p l| * |y l - x l| := by rw [abs_mul, Pi.sub_apply]
    _ ≤ |p l| * euclidDist y x := mul_le_mul_of_nonneg_left (abs_sub_le_euclidDist y x l)
        (abs_nonneg _)

/-- Below the budget line, local nonsatiation yields a strictly better bundle with spending
below any higher level `w' > p·x`. -/
theorem exists_better_affordable {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (p : Fin L → ℝ) {x : Fin L → ℝ}
    (hx : x ∈ nonnegOrthant L) {w' : ℝ} (hlt : p ⬝ᵥ x < w') :
    ∃ y ∈ nonnegOrthant L, p ⬝ᵥ y < w' ∧ Strict r y x := by
  set c := ∑ l, |p l| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun l _ => abs_nonneg _
  set ε := (w' - p ⬝ᵥ x) / (c + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨y, hy, hd, hs⟩ := hlns x hx ε hε0
  refine ⟨y, hy, ?_, hs⟩
  have h1 := dotProduct_sub_le_euclidDist p x y
  have h2 : c * euclidDist y x ≤ c * ε := mul_le_mul_of_nonneg_left hd hc0
  have h3 : c * ε < w' - p ⬝ᵥ x := by
    rw [hε, mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Proposition 3.D.2(ii)** (MWG, p. 52). If `u` represents a locally nonsatiated `≿` on
`ℝ^L_+`, every demanded bundle exhausts wealth: `p·x = w` (Walras' law). -/
theorem proposition_3_D_2_ii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) : p ⬝ᵥ x = w := by
  by_contra hne
  have hlt : p ⬝ᵥ x < w := lt_of_le_of_ne hx.1.2 hne
  obtain ⟨y, hy, hpy, hs⟩ := exists_better_affordable hlns p hx.1.1 hlt
  have := hx.2 y ⟨hy, hpy.le⟩
  exact absurd this (not_le.mpr ((hu.strict_iff hy hx.1.1).mp hs))

/-- **Proposition 3.D.2(ii)** in Chapter 2's terms (Definition 2.E.2). -/
theorem walrasLawCorr_walrasianDemand {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) : WalrasLawCorr (walrasianDemand u) :=
  fun _ _ _ _ hx => proposition_3_D_2_ii hu hlns hx

/-- **Proposition 3.D.2(iii)** (MWG, p. 52). If `u` is quasiconcave on `ℝ^L_+`, then `x(p, w)`
is a convex set. -/
theorem proposition_3_D_2_iii_convex {u : (Fin L → ℝ) → ℝ}
    (hq : QuasiconcaveOn ℝ (nonnegOrthant L) u) (p : Fin L → ℝ) (w : ℝ) :
    Convex ℝ (walrasianDemand u p w) := by
  intro x hx x' hx' a b ha hb hab
  have hmem : a • x + b • x' ∈ budgetSet p w := convex_budgetSet p w hx.1 hx'.1 ha hb hab
  have heq : u x = u x' := le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
  have hmin := ((quasiconcaveOn_iff_min_le.mp hq).2 hx.1.1 hx'.1.1 ha hb hab)
  rw [heq, min_self] at hmin
  refine ⟨hmem, fun y hy => ?_⟩
  exact (hx'.2 y hy).trans hmin

/-- **Proposition 3.D.2(iii)** (MWG, p. 52), uniqueness. If `u` is strictly quasiconcave on
`ℝ^L_+`, then `x(p, w)` has at most one element. -/
theorem proposition_3_D_2_iii_unique {u : (Fin L → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) (p : Fin L → ℝ) (w : ℝ) :
    (walrasianDemand u p w).Subsingleton := by
  intro x hx x' hx'
  by_contra hne
  have heq : u x = u x' := le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
  have hmem : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • x' ∈ budgetSet p w :=
    convex_budgetSet p w hx.1 hx'.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hq.2 x hx.1.1 x' hx'.1.1 hne (1 / 2) (by norm_num) (by norm_num) (u x) le_rfl
    heq.le
  exact absurd (hx.2 _ hmem) (not_le.mpr hlt)

/-- **Proposition 3.D.2(iii)** (MWG, p. 52) for preferences: if `≿` is convex, `x(p, w)` is
convex; if it is strictly convex, `x(p, w)` has at most one element. -/
theorem proposition_3_D_2_iii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (p : Fin L → ℝ) (w : ℝ) :
    (PrefConvex (nonnegOrthant L) r → Convex ℝ (walrasianDemand u p w)) ∧
      (PrefStrictlyConvex (nonnegOrthant L) r → (walrasianDemand u p w).Subsingleton) :=
  ⟨fun h => proposition_3_D_2_iii_convex
      ((prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant L) hu).mp h) p w,
    fun h => proposition_3_D_2_iii_unique
      ((prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hu).mp h) p w⟩

/-- At a maximizer of `u` over `S`, the derivative of `u` is nonpositive in every direction `z`
along which the points `x + tz`, `0 < t < δ`, remain in `S`. -/
theorem deriv_nonpos_of_feasible {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {x : Fin L → ℝ} (hu : HasFDerivAt u u' x) {S : Set (Fin L → ℝ)}
    (hmax : ∀ y ∈ S, u y ≤ u x) {z : Fin L → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hfeas : ∀ t : ℝ, 0 < t → t < δ → x + t • z ∈ S) : u' z ≤ 0 := by
  have hd := mc_line_hasDerivAt hu z
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [zero_add, smul_eq_mul, zero_smul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hmax _ (hfeas t ht.1 ht.2)))

/-- The partial derivative `∂u/∂x_l` as the value of the derivative at `e_l`. -/
theorem gradientVec_apply (u' : (Fin L → ℝ) →L[ℝ] ℝ) (l : Fin L) :
    gradientVec u' l = u' (Pi.single l 1) := rfl

/-- **Conditions (3.D.1)** (MWG, p. 53). At any solution `x* ∈ x(p, w)` with `p ≫ 0` and `u`
differentiable at `x*`, there is a multiplier `λ ≥ 0` with `∂u(x*)/∂x_l ≤ λp_l` for all `l`,
with equality whenever `x*_l > 0`. -/
theorem ump_kuhn_tucker {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ l, gradientVec u' l ≤ lam * p l ∧
      (0 < x l → gradientVec u' l = lam * p l) := by
  classical
  set g := gradientVec u' with hg
  have hmax : ∀ y ∈ budgetSet p w, u y ≤ u x := hx.2
  -- (A): substitution between goods `k` and `l` when `x_l > 0`
  have hA : ∀ k l, 0 < x l → g k / p k ≤ g l / p l := by
    intro k l hl
    set z : Fin L → ℝ := (1 / p k) • Pi.single k 1 - (1 / p l) • Pi.single l 1 with hz
    have hpz : p ⬝ᵥ z = 0 := by
      simp [hz, dotProduct_sub, dotProduct_smul, (hp k).ne', (hp l).ne']
    have hfeas : ∀ t : ℝ, 0 < t → t < x l * p l → x + t • z ∈ budgetSet p w := by
      intro t ht0 ht1
      refine ⟨fun m => ?_, ?_⟩
      · by_cases hml : m = l
        · subst hml
          have hxl : t / p m < x m := by rw [div_lt_iff₀ (hp m)]; linarith
          by_cases hkm : k = m
          · subst hkm
            simp [hz]
            linarith
          · have : t * (p m)⁻¹ ≤ x m := by rw [← div_eq_mul_inv]; linarith
            simpa [hz, Ne.symm hkm] using this
        · have hzm : 0 ≤ z m := by
            simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hml,
              ↓reduceIte, mul_zero, sub_zero]
            split_ifs
            · exact mul_nonneg (one_div_pos.mpr (hp k)).le zero_le_one
            · simp
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (hx.1.1 m) (mul_nonneg ht0.le hzm)
      · rw [dotProduct_add, dotProduct_smul, hpz, smul_zero, add_zero]
        exact hx.1.2
    have hle := deriv_nonpos_of_feasible hu hmax (mul_pos hl (hp l)) hfeas
    rw [hz, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_div, one_div,
      mul_comm (p k)⁻¹, mul_comm (p l)⁻¹] at hle
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : g k = u' (Pi.single k 1) := rfl
    have e2 : g l = u' (Pi.single l 1) := rfl
    rw [e1, e2]
    linarith
  -- (B): reducing a good consumed in positive amount
  have hB : ∀ l, 0 < x l → 0 ≤ g l := by
    intro l hl
    have hfeas : ∀ t : ℝ, 0 < t → t < x l → x + t • (-(Pi.single l 1 : Fin L → ℝ)) ∈
        budgetSet p w := by
      intro t ht0 ht1
      refine ⟨fun m => ?_, ?_⟩
      · by_cases hml : m = l
        · subst hml
          simp
          linarith
        · simp [hml, hx.1.1 m]
      · rw [dotProduct_add, dotProduct_smul, dotProduct_neg]
        have : p ⬝ᵥ (Pi.single l 1 : Fin L → ℝ) = p l := by simp
        rw [this, smul_eq_mul]
        nlinarith [hx.1.2, hp l]
    have hle := deriv_nonpos_of_feasible hu hmax hl hfeas
    rw [map_neg] at hle
    have : g l = u' (Pi.single l 1) := rfl
    linarith
  by_cases hpos : ∃ l, 0 < x l
  · obtain ⟨l, hl⟩ := hpos
    refine ⟨g l / p l, div_nonneg (hB l hl) (hp l).le, fun k => ⟨?_, fun hk => ?_⟩⟩
    · have := hA k l hl
      rwa [div_le_iff₀ (hp k)] at this
    · have h1 := hA k l hl
      have h2 := hA l k hk
      have : g k / p k = g l / p l := le_antisymm h1 h2
      rw [← this, div_mul_cancel₀ _ (hp k).ne']
  · push Not at hpos
    refine ⟨∑ k, |g k| / p k, Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hp k).le,
      fun k => ⟨?_, fun hk => absurd hk (not_lt.mpr (hpos k))⟩⟩
    have h1 : |g k| / p k ≤ ∑ k, |g k| / p k :=
      Finset.single_le_sum (f := fun k => |g k| / p k)
        (fun k _ => div_nonneg (abs_nonneg _) (hp k).le) (Finset.mem_univ k)
    have h2 : g k ≤ |g k| / p k * p k := by
      rw [div_mul_cancel₀ _ (hp k).ne']
      exact le_abs_self _
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (hp k).le)

/-- **Conditions (3.D.2)-(3.D.3)** (MWG, p. 53), matrix form: `∇u(x*) ≤ λp` and
`x*·[∇u(x*) - λp] = 0`. -/
theorem equations_3_D_2_3 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ gradientVec u' ≤ lam • p ∧ x ⬝ᵥ (gradientVec u' - lam • p) = 0 := by
  obtain ⟨lam, hlam, h⟩ := ump_kuhn_tucker hp hx hu
  refine ⟨lam, hlam, fun l => by simpa using (h l).1, ?_⟩
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases (hx.1.1 l).lt_or_eq with hl | hl
  · simp [(h l).2 hl]
  · simp [← hl]

/-- **Condition (3.D.4)** (MWG, p. 53). At an interior optimum `x* ≫ 0`, `∇u(x*) = λp`. -/
theorem equation_3_D_4 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) (hint : ∀ l, 0 < x l) :
    ∃ lam : ℝ, 0 ≤ lam ∧ gradientVec u' = lam • p := by
  obtain ⟨lam, hlam, h⟩ := ump_kuhn_tucker hp hx hu
  exact ⟨lam, hlam, funext fun l => by simpa using (h l).2 (hint l)⟩

/-- **Condition (3.D.5)** (MWG, p. 54). At an interior optimum with `∇u(x*) ≫ 0`, the marginal
rate of substitution equals the price ratio: `(∂u/∂x_l)/(∂u/∂x_k) = p_l/p_k`. -/
theorem equation_3_D_5 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} {x : Fin L → ℝ}
    (hx : x ∈ walrasianDemand u p w) (hu : HasFDerivAt u u' x) (hint : ∀ l, 0 < x l)
    (hgrad : ∀ l, 0 < gradientVec u' l) (l k : Fin L) :
    gradientVec u' l / gradientVec u' k = p l / p k := by
  obtain ⟨lam, -, h⟩ := equation_3_D_4 hp hx hu hint
  have hk := hgrad k
  rw [h] at hk ⊢
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact lt_irrefl _ hk
  rw [mul_div_mul_left _ _ hlam]

/-- **Footnote 10** (MWG, p. 55). If `∇u(x*) ≥ 0` and `∇u(x*) ≠ 0` at an interior optimum, the
multiplier in (3.D.4) is strictly positive. -/
theorem footnote_3_D_10 {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : gradientVec u' = lam • p) (hne : gradientVec u' ≠ 0) : 0 < lam := by
  rcases hlam.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hne
    rw [hfoc, ← h, zero_smul]

/-- **Section 3.D** (MWG, p. 54). The multiplier is the marginal utility of wealth: if the
demand path `w ↦ x(p, w)` is differentiable at `w`, satisfies Walras' law near `w`, and
`∇u(x(p, w)) = λp`, then `d u(x(p, w))/dw = λ`. -/
theorem lagrange_multiplier_marginal_utility {u : (Fin L → ℝ) → ℝ}
    {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} {xw : ℝ → Fin L → ℝ} {x' : Fin L → ℝ}
    {w lam : ℝ} (hx : HasDerivAt xw x' w) (hu : HasFDerivAt u u' (xw w))
    (hfoc : gradientVec u' = lam • p) (hwal : ∀ᶠ w' in 𝓝 w, p ⬝ᵥ xw w' = w') :
    HasDerivAt (fun w' => u (xw w')) lam w := by
  have hchain : HasDerivAt (fun w' => u (xw w')) (u' x') w := hu.comp_hasDerivAt w hx
  have hdot : HasDerivAt (fun w' => p ⬝ᵥ xw w') (p ⬝ᵥ x') w := by
    have : HasDerivAt (fun w' => ∑ l, p l * xw w' l) (∑ l, p l * x' l) w :=
      HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hx l).const_mul (p l)
    exact this
  have hid : HasDerivAt (fun w' => p ⬝ᵥ xw w') 1 w :=
    (hasDerivAt_id w).congr_of_eventuallyEq (hwal.mono fun w' h => h)
  have h1 : p ⬝ᵥ x' = 1 := hdot.unique hid
  have h2 : u' x' = lam := by
    rw [fderiv_apply_eq_gradient_dot, hfoc, smul_dotProduct, h1, smul_eq_mul, mul_one]
  rwa [h2] at hchain

/-- **Section 3.D, small type** (MWG, p. 55). Sufficiency of the Kuhn-Tucker conditions: if
`x*` exhausts the budget, satisfies (3.D.1) with some `λ ≥ 0`, and `u` satisfies condition
(M.K.9) at `x*` on `ℝ^L_+`, then `x*` solves the UMP. -/
theorem ump_kuhn_tucker_sufficient {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ}
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (hbind : p ⬝ᵥ x = w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : ∀ l, gradientVec u' l ≤ lam * p l ∧ (0 < x l → gradientVec u' l = lam * p l))
    (hMK9 : ∀ y ∈ nonnegOrthant L, u x < u y → 0 < u' (y - x)) :
    x ∈ walrasianDemand u p w := by
  refine ⟨hx, fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos := hMK9 y hy.1 hlt
  rw [fderiv_apply_eq_gradient_dot, dotProduct_sub] at hpos
  have h1 : gradientVec u' ⬝ᵥ y ≤ lam * (p ⬝ᵥ y) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfoc l).1 (hy.1 l)
  have h2 : gradientVec u' ⬝ᵥ x = lam * (p ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases (hx.1 l).lt_or_eq with hl | hl
    · rw [(hfoc l).2 hl, mul_assoc]
    · rw [← hl]
      simp
  have h3 : lam * (p ⬝ᵥ y) ≤ lam * w := mul_le_mul_of_nonneg_left hy.2 hlam
  rw [hbind] at h2
  linarith

/-- **Section 3.D, small type** (MWG, p. 55). For a utility concave on `ℝ^L_+` and
differentiable there, the Kuhn-Tucker conditions with an exhausted budget are sufficient. -/
theorem ump_kuhn_tucker_sufficient_concave {u : (Fin L → ℝ) → ℝ}
    {u' : (Fin L → ℝ) → (Fin L → ℝ) →L[ℝ] ℝ} (hconc : ConcaveOn ℝ (nonnegOrthant L) u)
    (hdiff : ∀ y ∈ nonnegOrthant L, HasFDerivAt u (u' y) y)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ budgetSet p w) (hbind : p ⬝ᵥ x = w)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hfoc : ∀ l, gradientVec (u' x) l ≤ lam * p l ∧
      (0 < x l → gradientVec (u' x) l = lam * p l)) :
    x ∈ walrasianDemand u p w := by
  refine ump_kuhn_tucker_sufficient hx hbind hlam hfoc fun y hy hlt => ?_
  have := theorem_M_C_1_necessity (z := y - x) hdiff hconc hx.1 (by rw [add_sub_cancel]; exact hy)
  simp only [add_sub_cancel] at this
  linarith

/-- **Proposition 3.D.3(i)** (MWG, p. 56). The indirect utility function is homogeneous of
degree zero. -/
theorem proposition_3_D_3_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (w : ℝ) {α : ℝ}
    (ha : 0 < α) : indirectUtility u (α • p) (α * w) = indirectUtility u p w := by
  simp only [indirectUtility, indirectUtilityOn, budgetSetOn_nonnegOrthant,
    budgetSet_smul p w ha]

/-- **Proposition 3.D.3(ii)** (MWG, p. 56), first half. For a continuous utility representing
a locally nonsatiated `≿` on `ℝ^L_+` and `p ≫ 0`, `v(p, w)` is strictly increasing in `w ≥ 0`. -/
theorem proposition_3_D_3_ii_wealth {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hu : RepresentsOn (nonnegOrthant L) u r)
    (hcont : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w w' : ℝ} (hw : 0 ≤ w) (hww : w < w') :
    indirectUtility u p w < indirectUtility u p w' := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hcont hp hw
  rw [indirectUtility_eq_of_mem hx]
  obtain ⟨y, hy, hpy, hs⟩ := exists_better_affordable hlns p hx.1.1 (hx.1.2.trans_lt hww)
  exact ((hu.strict_iff hy hx.1.1).mp hs).trans_le (le_indirectUtility hcont hp ⟨hy, hpy.le⟩)

/-- **Proposition 3.D.3(ii)** (MWG, p. 56), second half. `v(p, w)` is nonincreasing in prices:
`p ≤ p'` (both `≫ 0`) implies `v(p', w) ≤ v(p, w)`, in particular in each `p_l`. -/
theorem proposition_3_D_3_ii_prices {u : (Fin L → ℝ) → ℝ}
    (hcont : ContinuousOn u (nonnegOrthant L)) {p p' : Fin L → ℝ} (hp : StrictlyPositive p)
    (hp' : StrictlyPositive p') (hpp : p ≤ p') {w : ℝ} (hw : 0 ≤ w) :
    indirectUtility u p' w ≤ indirectUtility u p w := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hcont hp' hw
  rw [indirectUtility_eq_of_mem hx]
  apply le_indirectUtility hcont hp
  refine ⟨hx.1.1, le_trans ?_ hx.1.2⟩
  exact dotProduct_le_dotProduct_of_nonneg_right hpp fun l => hx.1.1 l

/-- The price-wealth domain `{(p, w) : p ≫ 0, w > 0}`. -/
def pwDomainSet (L : ℕ) : Set ((Fin L → ℝ) × ℝ) := {q | PWDomain q.1 q.2}

/-- The price-wealth domain is convex. -/
theorem convex_pwDomainSet (L : ℕ) : Convex ℝ (pwDomainSet L) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨fun l => ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hq.1 l)) (mul_nonneg hb (hq'.1 l).le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.1 l
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hq.2) (mul_nonneg hb hq'.2.le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.2

/-- **Proposition 3.D.3(iii)** (MWG, pp. 56-57). For a continuous `u`, the indirect utility
function is quasiconvex in `(p, w)` on `(p, w) ≫ 0`: `{(p, w) : v(p, w) ≤ v̄}` is convex.
(Footnote 11: no quasiconcavity of `u` is needed.) -/
theorem proposition_3_D_3_iii {u : (Fin L → ℝ) → ℝ} (hcont : ContinuousOn u (nonnegOrthant L)) :
    QuasiconvexOn ℝ (pwDomainSet L) (fun q => indirectUtility u q.1 q.2) := by
  intro t q hq q' hq' a b ha hb hab
  refine ⟨convex_pwDomainSet L hq.1 hq'.1 ha hb hab, ?_⟩
  simp only
  refine csSup_le ⟨u 0, 0, zero_mem_budgetSet _ (by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hq.1.2.le) (mul_nonneg hb hq'.1.2.le)), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hspend : a * (q.1 ⬝ᵥ x) + b * (q'.1 ⬝ᵥ x) ≤ a * q.2 + b * q'.2 := by
    have := hx.2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul] at this
    exact this
  by_cases h1 : q.1 ⬝ᵥ x ≤ q.2
  · exact (le_indirectUtility hcont hq.1.1 ⟨hx.1, h1⟩).trans hq.2
  · have h2 : q'.1 ⬝ᵥ x ≤ q'.2 := by
      by_contra h2
      push Not at h1 h2
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        simp only [zero_add] at hab
        subst hab
        linarith
    exact (le_indirectUtility hcont hq'.1.1 ⟨hx.1, h2⟩).trans hq'.2

/-- Our indirect utility is Kreps's `IndirectUtility` of the restricted utility. -/
theorem indirectUtility_eq_kreps (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (hp : StrictlyPositive p) (w : ℝ) (hw : 0 ≤ w) :
    indirectUtility u p w =
      Kreps.CompetitiveFirms.Consumer.IndirectUtility (fun a :
        Kreps.CompetitiveFirms.Consumer.NonnegativeOrthant L =>
        u a.1) ⟨p, hp⟩ (⟨w, hw⟩ : NNReal) := by
  unfold indirectUtility indirectUtilityOn Kreps.CompetitiveFirms.Consumer.IndirectUtility
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, fun l => hx.1 l⟩, hx.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, ⟨fun l => a.2 l, ha⟩, rfl⟩

/-- **Proposition 3.D.3(iv)** (MWG, p. 56). For a continuous `u`, the indirect utility function
is continuous on `(p, w) ≫ 0`. The book omits the proof; this is Berge's theorem of the
maximum, applied through Kreps's Proposition 3.3. -/
theorem proposition_3_D_3_iv {u : (Fin L → ℝ) → ℝ} (hcont : ContinuousOn u (nonnegOrthant L)) :
    ContinuousOn (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) (pwDomainSet L) := by
  have hu' : Continuous (fun a :
      Kreps.CompetitiveFirms.Consumer.NonnegativeOrthant L => u a.1) := by
    have := (continuousOn_iff_continuous_domRestrict.mp hcont)
    exact this.comp (continuous_subtype_val.subtype_mk
      fun (a : Kreps.CompetitiveFirms.Consumer.NonnegativeOrthant L) => fun l => a.2 l)
  have hK := (Kreps.CompetitiveFirms.Consumer.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : pwDomainSet L → Kreps.CompetitiveFirms.Consumer.PriceIncome L :=
    fun q => (⟨q.1.1, q.2.1⟩, Real.toNNReal q.1.2)
  have hφ : Continuous φ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_subtype_val))
  convert hK.comp hφ using 1
  funext q
  simp only [Set.domRestrict_apply, Function.comp_apply, φ]
  rw [indirectUtility_eq_kreps u q.1.1 q.2.1 q.1.2 q.2.2.le]
  congr
  exact (max_eq_left q.2.2.le).symm

/-- **Section 3.D** (MWG, p. 57). The indirect utility depends on the representation: for a
strictly increasing `f`, the indirect utility of `f ∘ u` is `f ∘ v` (whenever the UMP has a
solution). -/
theorem indirectUtility_comp {u : (Fin L → ℝ) → ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin L → ℝ} {w : ℝ} (hne : (walrasianDemand u p w).Nonempty) :
    indirectUtility (f ∘ u) p w = f (indirectUtility u p w) := by
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ walrasianDemand (f ∘ u) p w :=
    ⟨hx.1, fun y hy => hf.monotone (hx.2 y hy)⟩
  rw [indirectUtility_eq_of_mem hx', indirectUtility_eq_of_mem hx, Function.comp_apply]

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean`.

# The expenditure minimization problem

MWG, Section 3.E, pp. 57-63, and Exercises 3.E.1, 3.E.3, 3.E.4 (pp. 61, 98).

* The EMP `min p·x` subject to `x ∈ ℝ^L_+`, `u(x) ≥ ū`; its constraint set
  `empConstraintSet u ū`, the Hicksian demand correspondence `hicksianDemand u p ū` (the set of
  solutions) and the expenditure function `expenditure u p ū`. The expenditure function is by
  definition the support function of the constraint set (Section 3.F, p. 66).
* Existence (Exercise 3.E.3), Proposition 3.E.1 (UMP and EMP are dual), Proposition 3.E.2(i)-(iii)
  (homogeneity, monotonicity, concavity), the relations (3.E.1) and (3.E.4), Proposition 3.E.3
  (homogeneity, no excess utility, convexity/uniqueness = Exercise 3.E.4) and Proposition 3.E.4
  (the compensated law of demand, for arbitrary selections).
* Exercise 3.E.1: the first-order conditions (3.E.2)-(3.E.3) hold with multiplier `1/λ`, `λ` the
  UMP multiplier at wealth `p·x*`, whenever `λ > 0`; without a constraint qualification they can
  fail (`exercise_3_E_1_counterexample`, correction B2).
* Exercise 3.E.4 as printed ("if `u` is strictly convex") is false; the corrected statement
  (strictly convex `≿`) is proved (correction B3).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- **Section 3.E** (MWG, p. 58). The constraint set `{x ∈ ℝ^L_+ : u(x) ≥ ū}` of the EMP. -/
def empConstraintSet (u : (Fin L → ℝ) → ℝ) (ub : ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ ub ≤ u x}

/-- **Section 3.E** (MWG, pp. 60-61). The Hicksian (compensated) demand correspondence
`h(p, ū)`: the solutions of the EMP `min p·x` s.t. `x ≥ 0`, `u(x) ≥ ū`. -/
def hicksianDemand (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) : Set (Fin L → ℝ) :=
  supportArgmin (empConstraintSet u ub) p

/-- **Section 3.E** (MWG, p. 59). The expenditure function `e(p, ū)`, the value of the EMP. It
is the support function of `{x ∈ ℝ^L_+ : u(x) ≥ ū}` (MWG, p. 66). -/
noncomputable def expenditure (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) : ℝ :=
  supportFn (empConstraintSet u ub) p

/-- **Section 3.F** (MWG, p. 66). The expenditure function is the support function of
`{x ∈ ℝ^L_+ : u(x) ≥ ū}`. -/
theorem expenditure_eq_supportFn (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) :
    expenditure u p ub = supportFn (empConstraintSet u ub) p := rfl

/-- Membership in `h(p, ū)`, unfolded. -/
theorem mem_hicksianDemand_iff (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ)
    (x : Fin L → ℝ) : x ∈ hicksianDemand u p ub ↔
      (x ∈ nonnegOrthant L ∧ ub ≤ u x) ∧
        ∀ y, y ∈ nonnegOrthant L → ub ≤ u y → p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  ⟨fun h => ⟨h.1, fun y hy hu => h.2 y ⟨hy, hu⟩⟩, fun h => ⟨h.1, fun y hy => h.2 y hy.1 hy.2⟩⟩

/-- The nonnegative orthant is closed. -/
theorem exp_isClosed_nonnegOrthant (L : ℕ) : IsClosed (nonnegOrthant L) := by
  have : nonnegOrthant L = ⋂ l : Fin L, {x : Fin L → ℝ | 0 ≤ x l} := by
    ext x; simp [nonnegOrthant]
  rw [this]
  exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)

/-- The EMP constraint set of a utility continuous on `ℝ^L_+` is closed. -/
theorem isClosed_empConstraintSet {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) (ub : ℝ) : IsClosed (empConstraintSet u ub) :=
  hu.preimage_isClosed_of_isClosed (exp_isClosed_nonnegOrthant L) isClosed_Ici

/-- With `p ≥ 0`, expenditure on bundles of `ℝ^L_+` is bounded below by `0`. -/
theorem exp_bddBelow {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : BddBelow ((fun x => p ⬝ᵥ x) '' empConstraintSet u ub) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hx.1 l)

/-- `e(p, ū) ≥ 0` for `p ≫ 0`. -/
theorem expenditure_nonneg (u : (Fin L → ℝ) → ℝ) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : 0 ≤ expenditure u p ub := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · simp [expenditure, supportFn, h]
  · exact le_supportFn h fun x hx => Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hx.1 l)

/-- `p·x > 0` for `p ≫ 0` and a nonzero `x ≥ 0`. -/
theorem exp_dotProduct_pos {p x : Fin L → ℝ} (hp : StrictlyPositive p)
    (hx : x ∈ nonnegOrthant L) (hne : x ≠ 0) : 0 < p ⬝ᵥ x := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp k).le (hx k))
    ⟨l, Finset.mem_univ l, mul_pos (hp l) (lt_of_le_of_ne (hx l) (Ne.symm hl))⟩

/-- The scaling step used in the proofs of Propositions 3.E.1(ii), 3.E.2(ii) and 3.E.3(ii)
(MWG, pp. 59, 61): if `u` is continuous on `ℝ^L_+` and `u(y) > t`, then `u(αy) > t` for some
`α ∈ (0, 1)`. -/
theorem exp_exists_scale_down {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {y : Fin L → ℝ} (hy : y ∈ nonnegOrthant L) {t : ℝ} (ht : t < u y) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ t < u (α • y) := by
  have hpath : Tendsto (fun α : ℝ => α • y) (𝓝[<] 1) (𝓝[nonnegOrthant L] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have : Tendsto (fun α : ℝ => α • y) (𝓝 1) (𝓝 ((1 : ℝ) • y)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα l
      exact mul_nonneg hα.1.le (hy l)
  have hlim := ((hu y hy).tendsto.comp hpath).eventually (lt_mem_nhds ht)
  have hI : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α, hα, hlt⟩ := (hI.and hlim).exists
  exact ⟨α, hα.1, hα.2, hlt⟩

/-- **Exercise 3.E.3** (MWG, pp. 59, 98). A solution to the EMP exists if `p ≫ 0`, `u` is
continuous and some `x ∈ ℝ^L_+` has `u(x) ≥ ū`. -/
theorem exercise_3_E_3 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ}
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) : (hicksianDemand u p ub).Nonempty := by
  obtain ⟨x0, hx0, hux0⟩ := hne
  set S := budgetSet p (p ⬝ᵥ x0) ∩ empConstraintSet u ub
  have hS : IsCompact S := (isCompact_budgetSet hp _).inter_right (isClosed_empConstraintSet hu ub)
  have hSne : S.Nonempty := ⟨x0, ⟨hx0, le_rfl⟩, hx0, hux0⟩
  obtain ⟨x, hxS, hmin⟩ :=
    hS.exists_isMinOn hSne (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
  refine ⟨x, hxS.2, fun y hy => ?_⟩
  by_cases hy0 : p ⬝ᵥ y ≤ p ⬝ᵥ x0
  · exact hmin ⟨⟨hy.1, hy0⟩, hy⟩
  · exact hxS.1.2.trans (not_le.mp hy0).le

/-- At `p ≫ 0` the expenditure function is attained: `e(p, ū) = p·x` for `x ∈ h(p, ū)`. -/
theorem expenditure_eq_of_mem {u : (Fin L → ℝ) → ℝ} {p : Fin L → ℝ} {ub : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub) : expenditure u p ub = p ⬝ᵥ x :=
  supportFn_eq_of_mem_argmin hx

/-- **Proposition 3.E.1(i)** (MWG, p. 58). If `x*` solves the UMP at `p ≫ 0` and wealth `w`,
then `x*` solves the EMP with required utility `u(x*)`, and the minimized expenditure is `w`.
(Uses local nonsatiation; `w > 0` is not needed.) -/
theorem proposition_3_E_1_i {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hu : RepresentsOn (nonnegOrthant L) u r) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} {w : ℝ} {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p w) :
    x ∈ hicksianDemand u p (u x) ∧ expenditure u p (u x) = w := by
  have hxh : x ∈ hicksianDemand u p (u x) := by
    refine ⟨⟨hx.1.1, le_rfl⟩, fun y hy => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p hy.1 (hlt.trans_le hx.1.2)
    have h1 := hx.2 z ⟨hz, hpz.le⟩
    have h2 := (hu.strict_iff hz hy.1).mp hs
    linarith [hy.2]
  exact ⟨hxh, (expenditure_eq_of_mem hxh).trans (proposition_3_D_2_ii hu hlns hx)⟩

/-- **Proposition 3.E.3(ii)** (MWG, p. 61). No excess utility: if `u` is continuous on `ℝ^L_+`,
`p ≫ 0` and `ū ≥ u(0)`, every `x ∈ h(p, ū)` has `u(x) = ū`. (The book's standing assumption is
`ū > u(0)`; local nonsatiation is not used.) -/
theorem proposition_3_E_3_ii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 ≤ ub) {x : Fin L → ℝ}
    (hx : x ∈ hicksianDemand u p ub) : u x = ub := by
  by_contra hne
  have hgt : ub < u x := lt_of_le_of_ne hx.1.2 (Ne.symm hne)
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 hgt
  have hmem : α • x ∈ empConstraintSet u ub :=
    ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
  have h1 := hx.2 _ hmem
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  rw [dotProduct_smul, smul_eq_mul] at h1
  nlinarith

/-- **Proposition 3.E.1(ii)** (MWG, p. 58). If `x*` solves the EMP at `p ≫ 0` with required
utility `ū > u(0)`, then `x*` solves the UMP at wealth `p·x*`, and the maximized utility is
`ū`. -/
theorem proposition_3_E_1_ii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 < ub) {x : Fin L → ℝ}
    (hx : x ∈ hicksianDemand u p ub) :
    x ∈ walrasianDemand u p (p ⬝ᵥ x) ∧ indirectUtility u p (p ⬝ᵥ x) = ub := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith [hx.1.2]
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  have hxw : x ∈ walrasianDemand u p (p ⬝ᵥ x) := by
    refine ⟨⟨hx.1.1, le_rfl⟩, fun y hy => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hy.1 hlt
    have hmem : α • y ∈ empConstraintSet u ub :=
      ⟨fun l => mul_nonneg hα0.le (hy.1 l), hx.1.2.trans hα.le⟩
    have h1 := hx.2 _ hmem
    rw [dotProduct_smul, smul_eq_mul] at h1
    have h2 : α * p ⬝ᵥ y ≤ α * p ⬝ᵥ x := mul_le_mul_of_nonneg_left hy.2 hα0.le
    nlinarith
  exact ⟨hxw, (indirectUtility_eq_of_mem hxw).trans (proposition_3_E_3_ii hu hp hub.le hx)⟩

/-- **Proposition 3.E.3(i)** (MWG, p. 61). `h(αp, ū) = h(p, ū)` for `α > 0`. -/
theorem proposition_3_E_3_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) {α : ℝ}
    (hα : 0 < α) : hicksianDemand u (α • p) ub = hicksianDemand u p ub := by
  ext x
  simp only [hicksianDemand, supportArgmin, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => le_of_mul_le_mul_left (h y hy) hα⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => mul_le_mul_of_nonneg_left (h y hy) hα.le⟩

/-- **Proposition 3.E.3(iii)** and **Exercise 3.E.4**, first part (MWG, pp. 61, 98). If `u` is
quasiconcave on `ℝ^L_+` (i.e. `≿` is convex), `h(p, ū)` is convex. -/
theorem exercise_3_E_4_convex {u : (Fin L → ℝ) → ℝ} (hq : QuasiconcaveOn ℝ (nonnegOrthant L) u)
    (p : Fin L → ℝ) (ub : ℝ) : Convex ℝ (hicksianDemand u p ub) := by
  intro x hx y hy a b ha hb hab
  have hK : Convex ℝ (empConstraintSet u ub) := hq ub
  have hxy : p ⬝ᵥ x = p ⬝ᵥ y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [← hxy, ← add_mul, hab, one_mul]
  exact hx.2 z hz

/-- **Proposition 3.E.3(iii)** and **Exercise 3.E.4**, second part (corrected; MWG, pp. 61,
98). If `u` is continuous and strictly quasiconcave on `ℝ^L_+` (i.e. `≿` is strictly convex)
and `p ≫ 0`, then `h(p, ū)` has at most one element. -/
theorem exercise_3_E_4_unique {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    (ub : ℝ) : (hicksianDemand u p ub).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hxy : p ⬝ᵥ x = p ⬝ᵥ y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  set z : Fin L → ℝ := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y with hz
  have hz0 : z ∈ nonnegOrthant L := convex_nonnegOrthant L hx.1.1 hy.1.1 (by norm_num)
    (by norm_num) (by norm_num)
  have hlt : ub < u z := hq.2 x hx.1.1 y hy.1.1 hne (1 / 2) (by norm_num) (by norm_num) ub
    hx.1.2 hy.1.2
  have hpz : p ⬝ᵥ z = p ⬝ᵥ x := by
    rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hxy]
    ring
  have hzne : z ≠ 0 := by
    intro h
    have hx0 : p ⬝ᵥ x = 0 := by rw [← hpz, h, dotProduct_zero]
    have : x = 0 := by
      by_contra hx0'
      exact (exp_dotProduct_pos hp hx.1.1 hx0').ne' hx0
    have : y = 0 := by
      by_contra hy0'
      exact (exp_dotProduct_pos hp hy.1.1 hy0').ne' (hxy ▸ hx0)
    exact hne (by simp_all)
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hz0 hlt
  have hmem : α • z ∈ empConstraintSet u ub := ⟨fun l => mul_nonneg hα0.le (hz0 l), hα.le⟩
  have h1 := hx.2 _ hmem
  have hpos := exp_dotProduct_pos hp hz0 hzne
  rw [dotProduct_smul, smul_eq_mul, hpz] at h1
  rw [hpz] at hpos
  nlinarith

/-- **Proposition 3.E.3(iii)** (MWG, p. 61), in the book's terms: for a continuous `u`
representing `≿` on `ℝ^L_+` and `p ≫ 0`, `h(p, ū)` is convex if `≿` is convex and has at most
one element if `≿` is strictly convex. -/
theorem proposition_3_E_3_iii {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (ub : ℝ) :
    (PrefConvex (nonnegOrthant L) r → Convex ℝ (hicksianDemand u p ub)) ∧
      (PrefStrictlyConvex (nonnegOrthant L) r → (hicksianDemand u p ub).Subsingleton) :=
  ⟨fun h => exercise_3_E_4_convex
      ((prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant L) hrep).mp h) p ub,
    fun h => exercise_3_E_4_unique hu
      ((prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp h) hp ub⟩

/-- The strictly convex utility `x₁² + x₂²` of correction B3. -/
def exercise_3_E_4_utility (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- **Exercise 3.E.4** (MWG, p. 98) as printed is false (correction B3): `u(x) = x₁² + x₂²` is
a strictly convex function, yet at `p = (1, 1)`, `ū = 1` the EMP has the two solutions `(1, 0)`
and `(0, 1)`. -/
theorem exercise_3_E_4_printed_counterexample :
    StrictConvexOn ℝ (nonnegOrthant 2) exercise_3_E_4_utility ∧
      ![1, 0] ∈ hicksianDemand exercise_3_E_4_utility ![1, 1] 1 ∧
      ![0, 1] ∈ hicksianDemand exercise_3_E_4_utility ![1, 1] 1 ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  have hval : ∀ y : Fin 2 → ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ y = y 0 + y 1 := by
    intro y; simp [dotProduct, Fin.sum_univ_two]
  have hmin : ∀ y : Fin 2 → ℝ, y ∈ empConstraintSet exercise_3_E_4_utility 1 → 1 ≤ y 0 + y 1 := by
    rintro y ⟨hy0, hy⟩
    simp only [exercise_3_E_4_utility] at hy
    have h0 := hy0 0
    have h1 := hy0 1
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_nonnegOrthant 2, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdl : x 0 - y 0 ≠ 0 ∨ x 1 - y 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hd
      funext i
      fin_cases i <;> simp [h.1, h.2]
    simp only [exercise_3_E_4_utility, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hab' : 0 < a * (1 - a) := mul_pos ha hb
    rcases hdl with h | h
    · have := mul_pos hab' (pow_pos (abs_pos.mpr h) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg hab'.le (sq_nonneg (x 1 - y 1))]
    · have := mul_pos hab' (pow_pos (abs_pos.mpr h) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg hab'.le (sq_nonneg (x 0 - y 0))]
  · refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [exercise_3_E_4_utility]⟩, fun y hy => ?_⟩
    rw [hval, hval]
    simpa using hmin y hy
  · refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [exercise_3_E_4_utility]⟩, fun y hy => ?_⟩
    rw [hval, hval]
    simpa using hmin y hy
  · intro h
    have := congrFun h 0
    simp at this

/-- **Proposition 3.E.2(i)** (MWG, p. 59). `e(αp, ū) = α e(p, ū)` for `α > 0`. -/
theorem proposition_3_E_2_i (u : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ) (ub : ℝ) {α : ℝ}
    (hα : 0 < α) : expenditure u (α • p) ub = α * expenditure u p ub :=
  supportFn_smul _ p hα.le

/-- **Proposition 3.E.2(ii)** (MWG, p. 59), first half. For `u` continuous on `ℝ^L_+`,
`p ≫ 0` and `u(0) < ū < ū'` with `ū'` attainable, `e(p, ū) < e(p, ū')`. -/
theorem proposition_3_E_2_ii_utility {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub ub' : ℝ} (hub : u 0 < ub) (hlt : ub < ub') (hne : ∃ x ∈ nonnegOrthant L, ub' ≤ u x) :
    expenditure u p ub < expenditure u p ub' := by
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith [hx.1.2]
  obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 (hlt.trans_le hx.1.2)
  have hmem : α • x ∈ empConstraintSet u ub := ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
  have h1 := supportFn_le (exp_bddBelow hp ub) hmem
  rw [dotProduct_smul, smul_eq_mul] at h1
  have hpos := exp_dotProduct_pos hp hx.1.1 hx0
  rw [expenditure_eq_of_mem hx]
  change expenditure u p ub ≤ _ at h1
  nlinarith

/-- **Proposition 3.E.2(ii)** (MWG, p. 59), second half. `e(p, ū)` is nondecreasing in prices:
`p ≤ p'` (both `≫ 0`) implies `e(p, ū) ≤ e(p', ū)`. -/
theorem proposition_3_E_2_ii_prices (u : (Fin L → ℝ) → ℝ) {p p' : Fin L → ℝ}
    (hp : StrictlyPositive p) (hpp : p ≤ p') (ub : ℝ) :
    expenditure u p ub ≤ expenditure u p' ub := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · simp [expenditure, supportFn, h]
  apply le_supportFn h
  intro x hx
  exact (supportFn_le (exp_bddBelow hp ub) hx).trans
    (dotProduct_le_dotProduct_of_nonneg_right hpp hx.1)

/-- The set of strictly positive price vectors is convex. -/
theorem exp_convex_strictlyPositive (L : ℕ) : Convex ℝ {p : Fin L → ℝ | StrictlyPositive p} := by
  intro p hp p' hp' a b ha hb hab l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp l)) (mul_nonneg hb (hp' l).le)
  · subst ha'
    simp only [zero_add] at hab
    subst hab
    simpa using hp' l

/-- **Proposition 3.E.2(iii)** (MWG, p. 60). `e(p, ū)` is concave in `p` on `{p ≫ 0}`. -/
theorem proposition_3_E_2_iii (u : (Fin L → ℝ) → ℝ) (ub : ℝ) :
    ConcaveOn ℝ {p : Fin L → ℝ | StrictlyPositive p} (fun p => expenditure u p ub) := by
  rcases (empConstraintSet u ub).eq_empty_or_nonempty with h | h
  · have : (fun p => expenditure u p ub) = fun _ => 0 := by
      funext p; simp [expenditure, supportFn, h]
    rw [this]
    exact concaveOn_const 0 (exp_convex_strictlyPositive L)
  · exact (supportFn_concaveOn h).subset (fun p hp => exp_bddBelow hp ub)
      (exp_convex_strictlyPositive L)

/-- **Section 3.E** (MWG, p. 60; Figure 3.E.2(a)). The graph of `e(·, ū)` lies below the linear
function `p ↦ p·x̄` and touches it at `p̄`, for `x̄ ∈ h(p̄, ū)`. -/
theorem expenditure_le_linear {u : (Fin L → ℝ) → ℝ} {p₀ p : Fin L → ℝ} {ub : ℝ}
    {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p₀ ub) (hp : StrictlyPositive p) :
    expenditure u p ub ≤ p ⬝ᵥ x ∧ expenditure u p₀ ub = p₀ ⬝ᵥ x :=
  ⟨supportFn_le (exp_bddBelow hp ub) hx.1, expenditure_eq_of_mem hx⟩

/-- **Equation (3.E.1)** (MWG, p. 60), first identity: `e(p, v(p, w)) = w` for `p ≫ 0`,
`w ≥ 0`. -/
theorem equation_3_E_1_left {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {w : ℝ} (hw : 0 ≤ w) : expenditure u p (indirectUtility u p w) = w := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hw
  rw [indirectUtility_eq_of_mem hx]
  exact (proposition_3_E_1_i hrep hlns hx).2

/-- **Equation (3.E.1)** (MWG, p. 60), second identity: `v(p, e(p, ū)) = ū` for `p ≫ 0`,
`ū > u(0)` attainable. -/
theorem equation_3_E_1_right {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : u 0 < ub)
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) : indirectUtility u p (expenditure u p ub) = ub := by
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hx]
  exact (proposition_3_E_1_ii hu hp hub hx).2

/-- `v(p, w) ≥ u(0)` for `w ≥ 0`. -/
theorem exp_indirectUtility_ge_zero {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    (hw : 0 ≤ w) : u 0 ≤ indirectUtility u p w :=
  le_indirectUtility hu hp (zero_mem_budgetSet p hw)

/-- **Equation (3.E.4)** (MWG, p. 62), first identity: `h(p, ū) = x(p, e(p, ū))` for
`p ≫ 0`, `ū > u(0)` attainable. -/
theorem equation_3_E_4_left {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} (hub : u 0 < ub) (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    hicksianDemand u p ub = walrasianDemand u p (expenditure u p ub) := by
  ext y
  constructor
  · intro hy
    rw [expenditure_eq_of_mem hy]
    exact (proposition_3_E_1_ii hu hp hub hy).1
  · intro hy
    have h1 := proposition_3_E_1_i hrep hlns hy
    have h2 : u y = ub := by
      rw [← indirectUtility_eq_of_mem hy]
      exact equation_3_E_1_right hu hp hub hne
    rw [← h2]
    exact h1.1

/-- **Equation (3.E.4)** (MWG, p. 62), second identity: `x(p, w) = h(p, v(p, w))` for
`p ≫ 0`, `w ≥ 0`. -/
theorem equation_3_E_4_right {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {w : ℝ} (hw : 0 ≤ w) :
    walrasianDemand u p w = hicksianDemand u p (indirectUtility u p w) := by
  ext y
  constructor
  · intro hy
    rw [indirectUtility_eq_of_mem hy]
    exact (proposition_3_E_1_i hrep hlns hy).1
  · intro hy
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hw
    have hv := indirectUtility_eq_of_mem hx
    have he : p ⬝ᵥ y = w := by
      rw [← expenditure_eq_of_mem hy]
      exact equation_3_E_1_left hrep hu hlns hp hw
    have hyx : y ∈ hicksianDemand u p (u x) := hv ▸ hy
    -- `y` is affordable at `w` and gives utility at least `u(x)`
    refine ⟨⟨hy.1.1, he.le⟩, fun z hz => ?_⟩
    have := hx.2 z hz
    rw [hv] at hy
    exact this.trans hyx.1.2

/-- **Proposition 3.E.4** (MWG, p. 62), the compensated law of demand (3.E.5): for any
`h' ∈ h(p', ū)` and `h'' ∈ h(p'', ū)`, `(p'' - p')·(h'' - h') ≤ 0`. (Single-valuedness, assumed
in the book, is not needed.) -/
theorem proposition_3_E_4 (u : (Fin L → ℝ) → ℝ) {p' p'' : Fin L → ℝ} {ub : ℝ}
    {h' h'' : Fin L → ℝ} (h1 : h' ∈ hicksianDemand u p' ub)
    (h2 : h'' ∈ hicksianDemand u p'' ub) : (p'' - p') ⬝ᵥ (h'' - h') ≤ 0 := by
  have a := h2.2 h' h1.1
  have b := h1.2 h'' h2.1
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

/-- **Section 3.E** (MWG, p. 63). Compensated own-price effects are nonpositive: if only `p_l`
changes, `(p''_l - p'_l)(h_l(p'', ū) - h_l(p', ū)) ≤ 0`. -/
theorem compensated_own_price (u : (Fin L → ℝ) → ℝ) {p' p'' : Fin L → ℝ} {ub : ℝ} {l : Fin L}
    (hother : ∀ k, k ≠ l → p'' k = p' k) {h' h'' : Fin L → ℝ}
    (h1 : h' ∈ hicksianDemand u p' ub) (h2 : h'' ∈ hicksianDemand u p'' ub) :
    (p'' l - p' l) * (h'' l - h' l) ≤ 0 := by
  have := proposition_3_E_4 u h1 h2
  have hsum : (p'' - p') ⬝ᵥ (h'' - h') = (p'' l - p' l) * (h'' l - h' l) := by
    rw [dotProduct, Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [hother k hk]
    · simp
  linarith

/-- **Exercise 3.E.1** (MWG, p. 61). At a solution `x*` of the EMP with `ū > u(0)` and `p ≫ 0`,
if `u` is differentiable at `x*`, the UMP conditions (3.D.1) hold at wealth `p·x*` with some
`λ ≥ 0`; whenever `λ > 0` the EMP conditions (3.E.2)-(3.E.3) hold with multiplier `1/λ`:
`p ≥ (1/λ)∇u(x*)` and `x*·[p - (1/λ)∇u(x*)] = 0`. -/
theorem exercise_3_E_1 {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub : ℝ}
    (hub : u 0 < ub) {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub)
    (hd : HasFDerivAt u u' x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (∀ l, gradientVec u' l ≤ lam * p l ∧
      (0 < x l → gradientVec u' l = lam * p l)) ∧
      (0 < lam → (∀ l, (1 / lam) * gradientVec u' l ≤ p l) ∧
        x ⬝ᵥ (p - (1 / lam) • gradientVec u') = 0) := by
  obtain ⟨lam, hlam, hkt⟩ := ump_kuhn_tucker hp (proposition_3_E_1_ii hu hp hub hx).1 hd
  refine ⟨lam, hlam, hkt, fun hpos => ⟨fun l => ?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos, mul_comm]
    exact (hkt l).1
  · simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases (hx.1.1 l).lt_or_eq with h | h
    · rw [(hkt l).2 h]
      field_simp
      ring
    · rw [← h]; ring

/-- **Exercise 3.E.1** (MWG, p. 61), the multiplier is positive when some consumed good has a
nonzero marginal utility. -/
theorem exercise_3_E_1_lam_pos {u' : (Fin L → ℝ) →L[ℝ] ℝ} {p x : Fin L → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hkt : ∀ l, 0 < x l → gradientVec u' l = lam * p l) {l : Fin L}
    (hl : 0 < x l) (hg : gradientVec u' l ≠ 0) : 0 < lam := by
  rcases hlam.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hg
    rw [hkt l hl, ← h, zero_mul]

/-- **Exercise 3.E.1** (MWG, p. 61): without a constraint qualification (3.E.2)-(3.E.3) can
fail (correction B2). For `L = 1`, `u(x) = (x - 1)³` (continuous, strictly increasing, hence
locally nonsatiated), `p = 1`, `ū = 0 > u(0) = -1`: `h(p, ū) = {1}` and `u'(1) = 0`, so
`x*·[p - λ u'(x*)] = 1 ≠ 0` for every `λ`. -/
theorem exercise_3_E_1_counterexample :
    let u : (Fin 1 → ℝ) → ℝ := fun x => (x 0 - 1) ^ 3
    u 0 < 0 ∧ (1 : Fin 1 → ℝ) ∈ hicksianDemand u 1 0 ∧
      HasFDerivAt u (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 1 ∧
      ∀ lam : ℝ, (1 : Fin 1 → ℝ) ⬝ᵥ (1 - lam • gradientVec (0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) ≠ 0 := by
  intro u
  refine ⟨by norm_num [u], ⟨⟨fun _ => zero_le_one, by norm_num [u]⟩, fun y hy => ?_⟩, ?_, ?_⟩
  · have h1 : 0 ≤ (y 0 - 1) ^ 3 := hy.2
    have h2 : 1 ≤ y 0 := by
      by_contra h
      push Not at h
      have : (y 0 - 1) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
      linarith
    simpa [dotProduct] using h2
  · have hd : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 1 :=
      hasFDerivAt_apply 0 1
    have := ((hd.sub_const 1).pow 3)
    simp only [Pi.one_apply, sub_self] at this
    convert this using 1
    ext v
    simp
  · intro lam
    simp [dotProduct, gradientVec]

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean`.

# Calculus along price–wealth lines

Supporting lemmas for the differential results of MWG, Sections 2.E–2.F (pp. 27–35). The
book differentiates identities such as `x(αp, αw) - x(p, w) = 0` or `p·x(p, w) = w` "with
respect to" a parameter. Here this is made rigorous: if `(p, w) ↦ x(p, w)` has Fréchet
derivative `D` at `(p, w)`, then along the line `t ↦ (p + t v, w + t c)` the demand has
derivative `D(v, c)`; and an identity holding on the open domain `p ≫ 0, w > 0` holds for all
`t` near `0`, so its derivative vanishes.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

open Filter Topology

/-- Demand along a line `t ↦ (p + t v, w + t c)` has derivative `D(v, c)` at `t₀`, when `D`
is the derivative of `x` at the point `(p + t₀ v, w + t₀ c)`. -/
theorem hasDerivAt_line {L : ℕ} {x : DemandFunction L} {p v : Fin L → ℝ} {w c t₀ : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p + t₀ • v, w + t₀ * c)) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c)) (D (v, c)) t₀ := by
  have hγ : HasDerivAt (fun t : ℝ => ((p, w) : (Fin L → ℝ) × ℝ) + t • (v, c)) (v, c) t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const ((v, c) : (Fin L → ℝ) × ℝ)).const_add
      ((p, w) : (Fin L → ℝ) × ℝ)
  have hy : ((p + t₀ • v, w + t₀ * c) : (Fin L → ℝ) × ℝ) = (p, w) + t₀ • (v, c) := by
    simp [smul_eq_mul]
  have := hD.comp_hasDerivAt_of_eq t₀ hγ hy
  convert this using 1
  funext t
  simp [Function.uncurry, smul_eq_mul]


/-- The case `t₀ = 0`: the derivative of demand in direction `(v, c)` at `(p, w)`. -/
theorem hasDerivAt_path {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) (c : ℝ) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c)) (D (v, c)) 0 :=
  hasDerivAt_line (by simpa using hD)

/-- Componentwise form of `hasDerivAt_path`. -/
theorem hasDerivAt_path_apply {L : ℕ} {x : DemandFunction L} {p : Fin L → ℝ} {w : ℝ}
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) (c : ℝ) (l : Fin L) :
    HasDerivAt (fun t : ℝ => x (p + t • v) (w + t * c) l) (D (v, c) l) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_path hD v c) l

/-- A line through a domain point stays in the domain for `t` near `0`. -/
theorem eventually_pwDomain {L : ℕ} {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    (v : Fin L → ℝ) (c : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), PWDomain (p + t • v) (w + t * c) := by
  have hcont : ∀ a b : ℝ, Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 a) := by
    intro a b
    have : Continuous (fun t : ℝ => a + t * b) := by fun_prop
    simpa using this.tendsto 0
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l, 0 < (p + t • v) l := by
    rw [Filter.eventually_all]
    intro l
    simpa [smul_eq_mul] using (hcont (p l) (v l)).eventually_const_lt (hd.1 l)
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w + t * c := (hcont w c).eventually_const_lt hd.2
  filter_upwards [hp, hw] with t h1 h2
  exact ⟨h1, h2⟩

/-- A function with a derivative at `a` that is eventually constant near `a` has zero
derivative. -/
theorem hasDerivAt_eq_zero_of_eventually_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {a : ℝ} (hf : HasDerivAt f f' a) (c : E)
    (h : ∀ᶠ t in 𝓝 a, f t = c) : f' = 0 :=
  hf.unique ((hasDerivAt_const a c).congr_of_eventuallyEq h)

/-- If `x` satisfies Walras' law and has derivative `D` at a domain point, then for every
direction `(v, c)`: `v·x(p, w) + p·D(v, c) = c`. This is the derivative of
`p·x(p, w) = w` along `(v, c)`. -/
theorem walras_deriv_identity {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (v : Fin L → ℝ) (c : ℝ) :
    v ⬝ᵥ x p w + p ⬝ᵥ D (v, c) = c := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      HasDerivAt (fun t : ℝ => (p l + t * v l) * x (p + t • v) (w + t * c) l)
        (v l * x p w l + p l * D (v, c) l) 0 := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => p l + t * v l) (v l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (p l)
    have h2 := hasDerivAt_path_apply hD v c l
    have := h1.fun_mul h2
    simpa using this
  have hsum := HasDerivAt.fun_sum hterm
  have hc : HasDerivAt (fun t : ℝ => w + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add w
  have hg := hsum.sub hc
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∑ l, (p l + t * v l) * x (p + t • v) (w + t * c) l) - (w + t * c) = 0 := by
    filter_upwards [eventually_pwDomain hd v c] with t ht
    have := hW _ _ ht
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, sub_self]
  have h0 := hasDerivAt_eq_zero_of_eventually_const hg 0 hev
  rw [Finset.sum_add_distrib, sub_eq_zero] at h0
  simpa [dotProduct] using h0

/-- If `x` is homogeneous of degree zero and has derivative `D` at a domain point `(p, w)`,
then `D(p, w) = 0`: the derivative of `α ↦ x(αp, αw)` at `α = 1`. -/
theorem homogeneous_deriv_identity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : D (p, w) = 0 := by
  have h := hasDerivAt_path hD p w
  apply hasDerivAt_eq_zero_of_eventually_const h (x p w)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t := by
    have : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => 1 + t) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    exact this.eventually_const_lt one_pos
  filter_upwards [hpos] with t ht
  have e1 : p + t • p = (1 + t) • p := by rw [add_smul, one_smul]
  have e2 : w + t * w = (1 + t) * w := by ring
  rw [e1, e2]
  exact hH p w _ hd ht

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean`.

# Implications of homogeneity and Walras' law for price and wealth effects

MWG, Section 2.E, pp. 27–28: Propositions 2.E.1–2.E.3 (equations (2.E.1)–(2.E.7)), the
elasticity forms, and Exercise 2.E.2 (p. 28). Demand is differentiable at the point in
question, in the Fréchet sense (`HasFDerivAt` of `(p, w) ↦ x(p, w)`), at an interior point
`p ≫ 0`, `w > 0`. Elasticities are taken where `x_ℓ(p, w) ≠ 0`, where they are defined.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Section 2.E** (MWG, p. 27). The price elasticity `ε_ℓk = (∂x_ℓ/∂p_k)(p_k/x_ℓ)`. -/
noncomputable def priceElasticity {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (p xv : Fin L → ℝ) (l k : Fin L) : ℝ :=
  priceEffect D l k * (p k / xv l)

/-- **Section 2.E** (MWG, p. 27). The wealth elasticity `ε_ℓw = (∂x_ℓ/∂w)(w/x_ℓ)`. -/
noncomputable def wealthElasticity {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (w : ℝ) (xv : Fin L → ℝ) (l : Fin L) : ℝ :=
  wealthEffect D l * (w / xv l)

/-- **Exercise 2.E.2** (MWG, p. 28). The budget share `b_ℓ = p_ℓ x_ℓ / w`. -/
noncomputable def budgetShare {L : ℕ} (p xv : Fin L → ℝ) (w : ℝ) (l : Fin L) : ℝ :=
  p l * xv l / w

/-- **Proposition 2.E.1** (MWG, p. 27), equation (2.E.1). If `x` is homogeneous of degree zero
and differentiable at `(p, w)`, then `∑_k (∂x_ℓ/∂p_k) p_k + (∂x_ℓ/∂w) w = 0` for every `ℓ`. -/
theorem proposition_2_E_1 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) :
    ∑ k, priceEffect D l k * p k + wealthEffect D l * w = 0 := by
  rw [← deriv_apply_eq, homogeneous_deriv_identity hH hd hD]
  rfl

/-- **Proposition 2.E.1** (MWG, p. 27), matrix form (2.E.2): `D_p x(p, w) p + D_w x(p, w) w = 0`.
-/
theorem proposition_2_E_1_matrix {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.mulVec (priceJacobian D) p + w • wealthJacobian D = 0 := by
  rw [← deriv_apply_eq_mulVec, homogeneous_deriv_identity hH hd hD]

/-- **Proposition 2.E.1** (MWG, p. 27), elasticity form (2.E.3):
`∑_k ε_ℓk(p, w) + ε_ℓw(p, w) = 0` (elasticities are meaningful where `x_ℓ(p, w) ≠ 0`; where
`x_ℓ(p, w) = 0` Lean's convention `a/0 = 0` makes both sides zero, so no hypothesis is needed).
-/
theorem proposition_2_E_1_elasticity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) :
    ∑ k, priceElasticity D p (x p w) l k + wealthElasticity D w (x p w) l = 0 := by
  have h := proposition_2_E_1 hH hd hD l
  simp only [priceElasticity, wealthElasticity, mul_div_assoc']
  rw [← Finset.sum_div, ← add_div, h, zero_div]

/-- **Proposition 2.E.2** (MWG, p. 28), equation (2.E.4) (Cournot aggregation). If `x`
satisfies Walras' law and is differentiable at `(p, w)`, then
`∑_ℓ p_ℓ (∂x_ℓ/∂p_k) + x_k(p, w) = 0` for every `k`. -/
theorem proposition_2_E_2 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (k : Fin L) :
    ∑ l, p l * priceEffect D l k + x p w k = 0 := by
  have h := walras_deriv_identity hW hd hD (Pi.single k 1) 0
  rw [single_dotProduct, one_mul] at h
  simpa [dotProduct, priceEffect, add_comm] using h

/-- **Proposition 2.E.2** (MWG, p. 28), matrix form (2.E.5): `p·D_p x(p, w) + x(p, w)ᵀ = 0ᵀ`.
-/
theorem proposition_2_E_2_matrix {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (priceJacobian D) + x p w = 0 := by
  funext k
  simpa [Matrix.vecMul, dotProduct, priceJacobian] using proposition_2_E_2 hW hd hD k

/-- **Proposition 2.E.3** (MWG, p. 28), equation (2.E.6) (Engel aggregation). If `x` satisfies
Walras' law and is differentiable at `(p, w)`, then `∑_ℓ p_ℓ (∂x_ℓ/∂w) = 1`. -/
theorem proposition_2_E_3 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    ∑ l, p l * wealthEffect D l = 1 := by
  have h := walras_deriv_identity hW hd hD 0 1
  simpa [dotProduct, wealthEffect] using h

/-- **Proposition 2.E.3** (MWG, p. 28), matrix form (2.E.7): `p·D_w x(p, w) = 1`. -/
theorem proposition_2_E_3_matrix {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : p ⬝ᵥ wealthJacobian D = 1 :=
  proposition_2_E_3 hW hd hD

/-- **Exercise 2.E.2** (MWG, p. 28), first formula. With Walras' law and every
`x_ℓ(p, w) ≠ 0`: `∑_ℓ b_ℓ ε_ℓk + b_k = 0`. -/
theorem exercise_2_E_2_price {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (hx : ∀ l, x p w l ≠ 0) (k : Fin L) :
    ∑ l, budgetShare p (x p w) w l * priceElasticity D p (x p w) l k +
      budgetShare p (x p w) w k = 0 := by
  have h := proposition_2_E_2 hW hd hD k
  have hw := hd.2.ne'
  have hterm : ∀ l, budgetShare p (x p w) w l * priceElasticity D p (x p w) l k =
      p k / w * (p l * priceEffect D l k) := by
    intro l
    simp only [budgetShare, priceElasticity]
    field_simp [hx l]
  rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.mul_sum]
  simp only [budgetShare]
  calc p k / w * ∑ l, p l * priceEffect D l k + p k * x p w k / w
      = p k / w * (∑ l, p l * priceEffect D l k + x p w k) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- **Exercise 2.E.2** (MWG, p. 28), second formula. With Walras' law and every
`x_ℓ(p, w) ≠ 0`: `∑_ℓ b_ℓ ε_ℓw = 1`. -/
theorem exercise_2_E_2_wealth {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (hx : ∀ l, x p w l ≠ 0) :
    ∑ l, budgetShare p (x p w) w l * wealthElasticity D w (x p w) l = 1 := by
  have h := proposition_2_E_3 hW hd hD
  have hw := hd.2.ne'
  have hterm : ∀ l, budgetShare p (x p w) w l * wealthElasticity D w (x p w) l =
      p l * wealthEffect D l := by
    intro l
    simp only [budgetShare, wealthElasticity]
    field_simp [hx l]
  simp only [hterm, h]

/-- **Exercise 2.E.3** (MWG, p. 36). With Walras' law, `p·D_p x(p, w) p = -w`: a proportional
rise in all prices at constant wealth lowers real expenditure capacity one-for-one. (Only
Walras' law, through Proposition 2.E.2, is used.) -/
theorem exercise_2_E_3 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    p ⬝ᵥ Matrix.mulVec (priceJacobian D) p = -w := by
  rw [Matrix.dotProduct_mulVec]
  have h := proposition_2_E_2_matrix hW hd hD
  rw [eq_neg_of_add_eq_zero_left h, neg_dotProduct, dotProduct_comm, hW p w hd]

/-- **Exercise 2.E.3** (MWG, p. 36), by the route the hint suggests: Proposition 2.E.1 gives
`D_p x p = -w D_w x`, and Proposition 2.E.3 gives `p·D_w x = 1`. -/
theorem exercise_2_E_3_via_homogeneity {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    p ⬝ᵥ Matrix.mulVec (priceJacobian D) p = -w := by
  have h := proposition_2_E_1_matrix hH hd hD
  rw [eq_neg_of_add_eq_zero_left h, dotProduct_neg, dotProduct_smul,
    proposition_2_E_3_matrix hW hd hD, smul_eq_mul, mul_one]

/-! ### Exercise 2.E.4 -/

/-- **Exercise 2.E.4** (MWG, p. 36). Demand is homogeneous of degree one in wealth:
`x(p, αw) = αx(p, w)` for `α > 0`. -/
def HomogeneousOneInWealth {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w α, PWDomain p w → 0 < α → x p (α * w) = α • x p w

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth,
`D_w x(p, w) = (1/w) x(p, w)`. -/
theorem exercise_2_E_4_wealthJacobian {L : ℕ} {x : DemandFunction L}
    (h1 : HomogeneousOneInWealth x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    wealthJacobian D = w⁻¹ • x p w := by
  have hpath := hasDerivAt_path hD 0 1
  have hw := hd.2
  have hlin : HasDerivAt (fun t : ℝ => (1 + t * w⁻¹) • x p w) (w⁻¹ • x p w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w⁻¹).const_add 1).smul_const (x p w)
  have hev : (fun t : ℝ => x (p + t • 0) (w + t * 1)) =ᶠ[nhds 0]
      (fun t : ℝ => (1 + t * w⁻¹) • x p w) := by
    have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t * w⁻¹ := by
      have hc : Continuous (fun t : ℝ => 1 + t * w⁻¹) := by fun_prop
      have := hc.tendsto (0 : ℝ)
      simp only [zero_mul, add_zero] at this
      exact this.eventually_const_lt one_pos
    filter_upwards [hpos] with t ht
    simp only [smul_zero, add_zero, mul_one]
    rw [← h1 p w _ hd ht]
    congr 1
    field_simp
  have := hpath.unique (hlin.congr_of_eventuallyEq hev)
  funext l
  have := congrFun this l
  simpa [wealthJacobian, wealthEffect] using this

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth,
`ε_ℓw(p, w) = 1` for every good with `x_ℓ(p, w) ≠ 0`. -/
theorem exercise_2_E_4 {L : ℕ} {x : DemandFunction L} (h1 : HomogeneousOneInWealth x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (l : Fin L) (hx : x p w l ≠ 0) :
    wealthElasticity D w (x p w) l = 1 := by
  have h := congrFun (exercise_2_E_4_wealthJacobian h1 hd hD) l
  simp only [wealthJacobian, Pi.smul_apply, smul_eq_mul] at h
  simp only [wealthElasticity, h]
  field_simp [hd.2.ne', hx]

/-- **Exercise 2.E.4** (MWG, p. 36). Under homogeneity of degree one in wealth the Engel
function is linear, `x(p, w) = w x(p, 1)`, so the wealth expansion path is the open ray
through `x(p, 1)`. -/
theorem exercise_2_E_4_engel {L : ℕ} {x : DemandFunction L} (h1 : HomogeneousOneInWealth x)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    (∀ w, 0 < w → engelFunction x p w = w • x p 1) ∧
      wealthExpansionPath x p = {y | ∃ t : ℝ, 0 < t ∧ y = t • x p 1} := by
  have he : ∀ w, 0 < w → engelFunction x p w = w • x p 1 := by
    intro w hw
    have := h1 p 1 w ⟨hp, one_pos⟩ hw
    rwa [mul_one] at this
  refine ⟨he, ?_⟩
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, he w hw⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (he t ht).symm⟩

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean`.

# The weak axiom of revealed preference and the compensated law of demand

MWG, Section 2.F, pp. 28–33.

* Definition 2.F.1 (the weak axiom for Walrasian demand functions) and Slutsky compensated
  price changes (p. 30).
* The fact used in the proof of Proposition 2.F.1(ii) (small type, pp. 31–32): with Walras'
  law, the weak axiom holds if and only if it holds for all compensated price changes.
* Proposition 2.F.1 (p. 30–31): with Walras' law, the weak axiom is equivalent to the
  compensated law of demand (2.F.1). Direction (i) uses only Walras' law; direction (ii) also
  uses that demand lies in `ℝ^L_+` (the book's consumption set). Homogeneity of degree zero,
  assumed in the book, is not needed.
* The own-price consequence (p. 32): a compensated rise in `p_ℓ` gives `Δx_ℓ ≤ 0`, with
  `Δx_ℓ < 0` when demand changes. The book's unqualified `Δx_ℓ < 0` fails when demand does not
  move: Leontief demand is a counterexample.
* Figure 2.F.4 (compensated price fall) and Figure 2.F.5 (the weak axiom does not give the law
  of demand for uncompensated changes: a two-observation witness).
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

/-- **Definition 2.F.1** (MWG, p. 29). The weak axiom of revealed preference for a Walrasian
demand function: if `p·x(p', w') ≤ w` and `x(p', w') ≠ x(p, w)` then `p'·x(p, w) > w'`. -/
def WeakAxiom {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w p' w', PWDomain p w → PWDomain p' w' → p ⬝ᵥ x p' w' ≤ w → x p' w' ≠ x p w →
    w' < p' ⬝ᵥ x p w

/-- **Section 2.D–2.E** (MWG, pp. 21, 23). Demand takes values in the consumption set
`ℝ^L_+`. -/
def ValuesInOrthant {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w, PWDomain p w → x p w ∈ nonnegOrthant L

/-- **Section 2.F** (MWG, p. 30). Slutsky wealth compensation: the new wealth
`w' = p'·x(p, w)` that keeps the old bundle just affordable. -/
def compensatedWealth {L : ℕ} (x : DemandFunction L) (p : Fin L → ℝ) (w : ℝ)
    (p' : Fin L → ℝ) : ℝ :=
  p' ⬝ᵥ x p w

/-- **Proposition 2.F.1** (MWG, p. 31), property (2.F.1): the compensated law of demand. For
every compensated price change from `(p, w)` to `(p', p'·x(p, w))` in the domain,
`(p' - p)·[x(p', w') - x(p, w)] ≤ 0`, strictly when `x(p', w') ≠ x(p, w)`. -/
def CompensatedLawOfDemand {L : ℕ} (x : DemandFunction L) : Prop :=
  ∀ p w p', PWDomain p w → StrictlyPositive p' → 0 < compensatedWealth x p w p' →
    (p' - p) ⬝ᵥ (x p' (compensatedWealth x p w p') - x p w) ≤ 0 ∧
      (x p w ≠ x p' (compensatedWealth x p w p') →
        (p' - p) ⬝ᵥ (x p' (compensatedWealth x p w p') - x p w) < 0)

/-- With Walras' law and values in `ℝ^L_+`, compensated wealth is positive at any `p' ≫ 0`,
so every compensated price change stays in the domain. -/
theorem compensatedWealth_pos {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) {p' : Fin L → ℝ}
    (hp' : StrictlyPositive p') : 0 < compensatedWealth x p w p' := by
  have hx := hX p w hd
  have hw := hW p w hd
  by_contra hneg
  push Not at hneg
  have hzero : ∀ l, x p w l = 0 := by
    have hsum : ∀ l ∈ Finset.univ, 0 ≤ p' l * x p w l :=
      fun l _ => mul_nonneg (hp' l).le (hx l)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hsum).mp
      (le_antisymm hneg (Finset.sum_nonneg hsum))
    intro l
    rcases mul_eq_zero.mp (h0 l (Finset.mem_univ l)) with h | h
    · exact absurd h (hp' l).ne'
    · exact h
  have : p ⬝ᵥ x p w = 0 := by simp [dotProduct, hzero]
  linarith [hd.2]

/-- **Section 2.F** (MWG, pp. 31–32, small type). With Walras' law (and demand in `ℝ^L_+`),
the weak axiom holds if and only if it holds for all compensated price changes: whenever
`p·x(p', w') = w` and `x(p', w') ≠ x(p, w)`, then `p'·x(p, w) > w'`. -/
theorem weakAxiom_iff_compensated {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) :
    WeakAxiom x ↔ ∀ p w p' w', PWDomain p w → PWDomain p' w' → p ⬝ᵥ x p' w' = w →
      x p' w' ≠ x p w → w' < p' ⬝ᵥ x p w := by
  constructor
  · intro h p w p' w' hd hd' heq hne
    exact h p w p' w' hd hd' heq.le hne
  · intro h p w p' w' hd hd' hle hne
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (h p w p' w' hd hd' heq hne) (not_lt.mpr hcon)
    rcases eq_or_lt_of_le hcon with heq' | hlt'
    · have := h p' w' p w hd' hd heq' (Ne.symm hne)
      linarith
    -- both inequalities strict: interpolate the prices
    set xv := x p w
    set xv' := x p' w'
    have hWp : p ⬝ᵥ xv = w := hW p w hd
    have hWp' : p' ⬝ᵥ xv' = w' := hW p' w' hd'
    set a := p ⬝ᵥ (xv' - xv) with ha
    set b := p' ⬝ᵥ (xv' - xv) with hb
    have ha0 : a < 0 := by rw [ha, dotProduct_sub]; linarith
    have hb0 : 0 < b := by rw [hb, dotProduct_sub]; linarith
    set α := b / (b - a) with hα
    have hba : 0 < b - a := by linarith
    have hα0 : 0 < α := div_pos hb0 hba
    have hα1 : α < 1 := (div_lt_one hba).mpr (by linarith)
    set q := α • p + (1 - α) • p' with hq
    have hqpos : StrictlyPositive q := fun l => by
      simp only [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hd.1 l
      have := hd'.1 l
      nlinarith
    have hqeq : q ⬝ᵥ xv' = q ⬝ᵥ xv := by
      have : q ⬝ᵥ (xv' - xv) = 0 := by
        rw [hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← ha, ← hb, hα]
        field_simp
        ring
      rw [dotProduct_sub, sub_eq_zero] at this
      exact this
    set wq := q ⬝ᵥ xv with hwq
    have hwq0 : 0 < wq := compensatedWealth_pos hW hX hd hqpos
    have hdq : PWDomain q wq := ⟨hqpos, hwq0⟩
    set xq := x q wq
    have hWq : q ⬝ᵥ xq = wq := hW q wq hdq
    have hsplit : α * (p ⬝ᵥ xq) + (1 - α) * (p' ⬝ᵥ xq) = wq := by
      rw [← hWq, hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hlt2 : wq < α * w + (1 - α) * w' := by
      have e : wq = α * (p ⬝ᵥ xv') + (1 - α) * (p' ⬝ᵥ xv') := by
        rw [← hqeq, hq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
      rw [e]
      have h1 := mul_lt_mul_of_pos_left hlt hα0
      have h2 : (1 - α) * (p' ⬝ᵥ xv') = (1 - α) * w' := by rw [hWp']
      linarith
    by_cases hc : p ⬝ᵥ xq < w
    · -- compensated change from (q, wq) to (p, w), using x(p, w)
      have hne' : xq ≠ xv := by
        intro h'
        rw [h'] at hc
        linarith
      have := h q wq p w hdq hd hwq.symm (Ne.symm hne')
      linarith
    · push Not at hc
      have hc' : p' ⬝ᵥ xq < w' := by
        by_contra hc'
        push Not at hc'
        have := mul_le_mul_of_nonneg_left hc hα0.le
        have := mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ 1 - α)
        linarith
      have hne' : xq ≠ xv' := by
        intro h'
        rw [h'] at hc'
        linarith
      have := h q wq p' w' hdq hd' (by rw [hqeq]) (Ne.symm hne')
      linarith

/-- **Proposition 2.F.1(i)** (MWG, p. 31). With Walras' law, the weak axiom implies the
compensated law of demand (2.F.1), strictly when demand changes. -/
theorem proposition_2_F_1_i {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) : CompensatedLawOfDemand x := by
  intro p w p' hd hp' hw'
  set w' := compensatedWealth x p w p' with hw'def
  have hd' : PWDomain p' w' := ⟨hp', hw'⟩
  have h1 : p' ⬝ᵥ (x p' w' - x p w) = 0 := by
    rw [dotProduct_sub, hW p' w' hd', hw'def, compensatedWealth, sub_self]
  have hsplit : (p' - p) ⬝ᵥ (x p' w' - x p w) = -(p ⬝ᵥ (x p' w' - x p w)) := by
    rw [sub_dotProduct, h1, zero_sub]
  by_cases hne : x p w = x p' w'
  · refine ⟨by rw [hne, sub_self, dotProduct_zero], fun h => absurd hne h⟩
  · have hgt : w < p ⬝ᵥ x p' w' := by
      by_contra hle
      push Not at hle
      have := hWA p w p' w' hd hd' hle (Ne.symm hne)
      rw [hw'def, compensatedWealth] at this
      exact lt_irrefl _ this
    have hpos : 0 < p ⬝ᵥ (x p' w' - x p w) := by
      rw [dotProduct_sub, hW p w hd]
      linarith
    have hneg : (p' - p) ⬝ᵥ (x p' w' - x p w) < 0 := by rw [hsplit]; linarith
    exact ⟨hneg.le, fun _ => hneg⟩

/-- **Proposition 2.F.1(ii)** (MWG, pp. 31–32). With Walras' law and demand in `ℝ^L_+`, the
compensated law of demand (with its strict part) implies the weak axiom. -/
theorem proposition_2_F_1_ii {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) (hC : CompensatedLawOfDemand x) : WeakAxiom x := by
  rw [weakAxiom_iff_compensated hW hX]
  intro p w p' w' hd hd' heq hne
  by_contra hle
  push Not at hle
  -- compensated change from (p', w') to (p, p·x(p', w')) = (p, w)
  have hcw : compensatedWealth x p' w' p = w := heq
  have hpos : 0 < compensatedWealth x p' w' p := by rw [hcw]; exact hd.2
  obtain ⟨_, hstrict⟩ := hC p' w' p hd' hd.1 hpos
  rw [hcw] at hstrict
  have hlt := hstrict hne
  have e1 : p ⬝ᵥ (x p w - x p' w') = 0 := by rw [dotProduct_sub, hW p w hd, heq, sub_self]
  have e2 : 0 ≤ p' ⬝ᵥ (x p' w' - x p w) := by rw [dotProduct_sub, hW p' w' hd']; linarith
  have : (p - p') ⬝ᵥ (x p w - x p' w') = p' ⬝ᵥ (x p' w' - x p w) := by
    rw [sub_dotProduct, e1, zero_sub, ← neg_sub (x p' w') (x p w), dotProduct_neg, neg_neg]
  linarith

/-- **Proposition 2.F.1** (MWG, pp. 30–31). Suppose `x` satisfies Walras' law and takes values
in `ℝ^L_+`. Then `x` satisfies the weak axiom if and only if the compensated law of demand
(2.F.1) holds, strictly whenever demand changes. (The book also assumes homogeneity of degree
zero; it is not needed.) This is also summary conclusion (i) on p. 36. -/
theorem proposition_2_F_1 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hX : ValuesInOrthant x) : WeakAxiom x ↔ CompensatedLawOfDemand x :=
  ⟨proposition_2_F_1_i hW, proposition_2_F_1_ii hW hX⟩

/-- **Section 2.F** (MWG, p. 32), corrected. For a compensated change in the own price only,
`Δp = Δp_ℓ e_ℓ`, the weak axiom gives `Δp_ℓ Δx_ℓ ≤ 0`, strictly when demand changes. Hence
`Δp_ℓ > 0` implies `Δx_ℓ ≤ 0` (and `Δx_ℓ < 0` if `x(p', w') ≠ x(p, w)`). -/
theorem own_price_compensated_law {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) {δ : ℝ}
    (hp' : StrictlyPositive (p + Pi.single l δ))
    (hw' : 0 < compensatedWealth x p w (p + Pi.single l δ)) :
    δ * (x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l - x p w l) ≤ 0 ∧
      (x p w ≠ x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) →
        δ * (x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l -
          x p w l) < 0) := by
  obtain ⟨h1, h2⟩ := proposition_2_F_1_i hW hWA p w _ hd hp' hw'
  simp only [add_sub_cancel_left, single_dotProduct, Pi.sub_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- **Figure 2.F.4** (MWG, p. 33). A compensated fall in the price of good `ℓ` cannot lower the
demand for good `ℓ`. -/
theorem figure_2_F_4 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x) (hWA : WeakAxiom x)
    {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w) (l : Fin L) {δ : ℝ} (hδ : δ < 0)
    (hp' : StrictlyPositive (p + Pi.single l δ))
    (hw' : 0 < compensatedWealth x p w (p + Pi.single l δ)) :
    x p w l ≤ x (p + Pi.single l δ) (compensatedWealth x p w (p + Pi.single l δ)) l := by
  have := (own_price_compensated_law hW hWA hd l hp' hw').1
  nlinarith

/-! ### The book's strict own-price claim fails without a change in demand -/

/-- Leontief demand for two goods, `x(p, w) = (w/(p₁+p₂), w/(p₁+p₂))`. -/
noncomputable def leontiefDemand : DemandFunction 2 := fun p w _ => w / (p 0 + p 1)

/-- Leontief demand satisfies Walras' law. -/
theorem leontiefDemand_walras : WalrasLaw leontiefDemand := by
  intro p w hd
  have : p 0 + p 1 ≠ 0 := by have := hd.1 0; have := hd.1 1; positivity
  simp only [leontiefDemand, dotProduct, Fin.sum_univ_two]
  field_simp

/-- Leontief demand is homogeneous of degree zero. -/
theorem leontiefDemand_homogeneous : HomogeneousZero leontiefDemand := by
  intro p w a hd ha
  have : p 0 + p 1 ≠ 0 := by have := hd.1 0; have := hd.1 1; positivity
  funext l
  simp only [leontiefDemand, Pi.smul_apply, smul_eq_mul]
  rw [← mul_add, mul_div_mul_left _ _ ha.ne']

/-- Leontief demand takes values in `ℝ²_+`. -/
theorem leontiefDemand_orthant : ValuesInOrthant leontiefDemand := by
  intro p w hd l
  have := hd.1 0
  have := hd.1 1
  exact div_nonneg hd.2.le (by positivity)

/-- Leontief demand satisfies the weak axiom. -/
theorem leontiefDemand_weakAxiom : WeakAxiom leontiefDemand := by
  intro p w p' w' hd hd' hle hne
  have hs : 0 < p 0 + p 1 := by have := hd.1 0; have := hd.1 1; positivity
  have hs' : 0 < p' 0 + p' 1 := by have := hd'.1 0; have := hd'.1 1; positivity
  simp only [leontiefDemand, dotProduct, Fin.sum_univ_two] at hle ⊢
  have hne' : w' / (p' 0 + p' 1) ≠ w / (p 0 + p 1) := by
    intro h
    apply hne
    funext l
    simp [leontiefDemand, h]
  have hle' : w' / (p' 0 + p' 1) ≤ w / (p 0 + p 1) := by
    rw [← add_mul, ← le_div_iff₀' hs] at hle
    exact hle
  have hlt := lt_of_le_of_ne hle' hne'
  rw [div_lt_div_iff₀ hs' hs] at hlt
  rw [← add_mul, mul_div_assoc', lt_div_iff₀ hs]
  linarith

/-- **Section 2.F** (MWG, p. 32), counterexample. The book states that a compensated rise in
the own price `p_ℓ` gives `Δx_ℓ < 0`. For Leontief demand (which satisfies the weak axiom,
Walras' law and homogeneity) at `p = (1, 1)`, `w = 2`, a compensated rise of `p₁` to 2 leaves
demand unchanged, so `Δx₁ = 0`. -/
theorem own_price_strict_counterexample :
    WeakAxiom leontiefDemand ∧ WalrasLaw leontiefDemand ∧ HomogeneousZero leontiefDemand ∧
      leontiefDemand (![1, 1] + Pi.single 0 1)
          (compensatedWealth leontiefDemand ![1, 1] 2 (![1, 1] + Pi.single 0 1)) 0 =
        leontiefDemand ![1, 1] 2 0 := by
  refine ⟨leontiefDemand_weakAxiom, leontiefDemand_walras, leontiefDemand_homogeneous, ?_⟩
  simp [leontiefDemand, compensatedWealth, dotProduct, Fin.sum_univ_two]
  norm_num

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean`.

# Negative and positive (semi)definite matrices

MWG, Mathematical Appendix, Definition M.D.1 (p. 935), and footnote 11 of Chapter 2 (p. 34):
definiteness does not presuppose symmetry. A real square matrix `M` is negative semidefinite
if `z·Mz ≤ 0` for all `z`, negative definite if `z·Mz < 0` for all `z ≠ 0`, and positive
(semi)definite with the inequalities reversed. `M` is positive (semi)definite iff `-M` is
negative (semi)definite (p. 935). For symmetric matrices the notions agree with Mathlib's
`Matrix.PosDef` and `Matrix.PosSemidef` (bridges below).
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

variable {n : Type*} [Fintype n]

/-- **Definition M.D.1** (MWG, p. 935). `M` is negative semidefinite: `z·Mz ≤ 0` for all `z`.
-/
def NegSemidef (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ⬝ᵥ M.mulVec z ≤ 0

/-- **Definition M.D.1** (MWG, p. 935). `M` is negative definite: `z·Mz < 0` for all `z ≠ 0`.
-/
def NegDef (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ≠ 0 → z ⬝ᵥ M.mulVec z < 0

/-- **Definition M.D.1** (MWG, p. 935). `M` is positive semidefinite: `z·Mz ≥ 0` for all `z`.
-/
def PosSemidefMWG (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ M.mulVec z

/-- **Definition M.D.1** (MWG, p. 935). `M` is positive definite: `z·Mz > 0` for all `z ≠ 0`.
-/
def PosDefMWG (M : Matrix n n ℝ) : Prop := ∀ z : n → ℝ, z ≠ 0 → 0 < z ⬝ᵥ M.mulVec z

/-- **Section M.D** (MWG, p. 935). `M` is positive semidefinite iff `-M` is negative
semidefinite. -/
theorem posSemidefMWG_iff_neg (M : Matrix n n ℝ) : PosSemidefMWG M ↔ NegSemidef (-M) := by
  simp only [PosSemidefMWG, NegSemidef, Matrix.neg_mulVec, dotProduct_neg, neg_nonpos]

/-- **Section M.D** (MWG, p. 935). `M` is positive definite iff `-M` is negative definite. -/
theorem posDefMWG_iff_neg (M : Matrix n n ℝ) : PosDefMWG M ↔ NegDef (-M) := by
  simp only [PosDefMWG, NegDef, Matrix.neg_mulVec, dotProduct_neg, neg_neg_iff_pos]

/-- Negative definite matrices are negative semidefinite. -/
theorem NegDef.negSemidef {M : Matrix n n ℝ} (h : NegDef M) : NegSemidef M := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · exact (h z hz).le

/-- Bridge to Mathlib: a symmetric matrix is positive semidefinite in MWG's sense iff it is
`Matrix.PosSemidef`. -/
theorem posSemidefMWG_iff_posSemidef {M : Matrix n n ℝ} (hM : M.IsSymm) :
    PosSemidefMWG M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : M.IsHermitian := by simpa [Matrix.IsHermitian] using hM.eq
  simp only [PosSemidefMWG, star_trivial]
  exact ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩

/-- Bridge to Mathlib: a symmetric matrix is positive definite in MWG's sense iff it is
`Matrix.PosDef`. -/
theorem posDefMWG_iff_posDef {M : Matrix n n ℝ} (hM : M.IsSymm) :
    PosDefMWG M ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : M.IsHermitian := by simpa [Matrix.IsHermitian] using hM.eq
  simp only [PosDefMWG, star_trivial]
  exact ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean`.

# The Slutsky substitution matrix

MWG, Section 2.F, pp. 33–35, and Exercises 2.F.5, 2.F.7, 2.F.8, 2.F.9(b) and 2.F.11
(pp. 38–39).

* The Slutsky matrix `S(p, w)` with entries
  `s_ℓk = ∂x_ℓ/∂p_k + (∂x_ℓ/∂w) x_k` (2.F.10); `S v = D(v, v·x)` is the derivative of demand
  along a compensated price path (2.F.6)–(2.F.8).
* Proposition 2.F.2: under Walras' law and the weak axiom, `S(p, w)` is negative
  semidefinite. The book's differential argument ((2.F.5)–(2.F.9)) is made rigorous with the
  compensated path `t ↦ (p + t v, p·x(p,w) + t v·x(p, w))` and one-sided difference quotients.
  Homogeneity, assumed in the book, is not used. Consequences: `s_ℓℓ ≤ 0`, and a Giffen good
  is inferior (p. 34).
* Proposition 2.F.3 (= Exercise 2.F.7): `p·S(p, w) = 0` and `S(p, w) p = 0`; hence `S` is
  singular and not negative definite (p. 35).
* Exercise 2.F.11 and the remark on p. 34: for `L = 2` the Slutsky matrix is symmetric.
* Exercise 2.F.9(b): for `L = 2` and `S` of rank 1, negative semidefiniteness is equivalent to
  a negative diagonal entry.
* Exercise 2.F.5: homogeneity of degree one in wealth gives the law of demand for
  uncompensated price changes (both the finite and the infinitesimal versions).
* Exercise 2.F.8: substitution terms in elasticity form.
-/

namespace Kreps.CompetitiveFirms.ConsumerChoice

open Filter Topology

/-- **Section 2.F** (MWG, p. 34), equation (2.F.10). The Slutsky (substitution) matrix
`s_ℓk = ∂x_ℓ/∂p_k + (∂x_ℓ/∂w) x_k`, from a derivative `D` and the bundle `x(p, w)`. -/
def slutskyMatrix {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (xv : Fin L → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun l k => priceEffect D l k + wealthEffect D l * xv k

/-- Equation (2.F.8) (MWG, p. 33): `S = D_p x + D_w x xᵀ`. -/
theorem slutskyMatrix_eq {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (xv : Fin L → ℝ) :
    slutskyMatrix D xv = priceJacobian D + Matrix.vecMulVec (wealthJacobian D) xv := by
  ext l k
  simp [slutskyMatrix, priceJacobian, wealthJacobian, Matrix.vecMulVec]

/-- Equations (2.F.6)–(2.F.8) (MWG, p. 33): `S v = D(v, v·x)`, the derivative of demand in the
compensated direction `dp = v`, `dw = x·dp`. -/
theorem slutskyMatrix_mulVec {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ))
    (xv v : Fin L → ℝ) : Matrix.mulVec (slutskyMatrix D xv) v = D (v, v ⬝ᵥ xv) := by
  funext l
  rw [deriv_apply_eq]
  simp only [Matrix.mulVec, dotProduct, slutskyMatrix, Matrix.of_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A real function with derivative `g'` at `0` that does not exceed `g 0` immediately to the
right of `0` has `g' ≤ 0`. -/
theorem hasDerivAt_nonpos_of_right_le {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : g' ≤ 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hs' : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 g') :=
    hs.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  apply le_of_tendsto hs'
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by simp only [sub_zero]; exact htpos.le)

/-- **Proposition 2.F.2** (MWG, p. 34). If a differentiable Walrasian demand function satisfies
Walras' law and the weak axiom, then at any `(p, w)` the Slutsky matrix is negative
semidefinite: `v·S(p, w) v ≤ 0` for all `v ∈ ℝ^L`. (The book also assumes homogeneity of
degree zero; it is not needed.) -/
theorem proposition_2_F_2 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (v : Fin L → ℝ) : v ⬝ᵥ Matrix.mulVec (slutskyMatrix D (x p w)) v ≤ 0 := by
  rw [slutskyMatrix_mulVec]
  set c := v ⬝ᵥ x p w with hc
  have hpath := hasDerivAt_path hD v c
  have hg : HasDerivAt (fun t : ℝ => v ⬝ᵥ x (p + t • v) (w + t * c)) (v ⬝ᵥ D (v, c)) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      (hasDerivAt_pi.mp hpath l).const_mul (v l))
    simpa [dotProduct] using this
  apply hasDerivAt_nonpos_of_right_le hg
  have hdom := eventually_pwDomain hd v c
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hdom, self_mem_nhdsWithin]
    with t ht htpos
  have hpt : StrictlyPositive (p + t • v) := ht.1
  have hcw : compensatedWealth x p w (p + t • v) = w + t * c := by
    simp only [compensatedWealth, add_dotProduct, smul_dotProduct, smul_eq_mul, hW p w hd, hc]
  obtain ⟨hle, _⟩ := proposition_2_F_1_i hW hWA p w (p + t • v) hd hpt (by rw [hcw]; exact ht.2)
  rw [hcw, add_sub_cancel_left, smul_dotProduct, smul_eq_mul] at hle
  have hle' : v ⬝ᵥ (x (p + t • v) (w + t * c) - x p w) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos (show (0 : ℝ) < t from htpos) hcon
    linarith
  simp only [zero_smul, add_zero, zero_mul]
  rw [dotProduct_sub, sub_nonpos] at hle'
  exact hle'

/-- **Section 2.F** (MWG, p. 34). Under the hypotheses of Proposition 2.F.2, the substitution
effect of good `ℓ` with respect to its own price is nonpositive: `s_ℓℓ(p, w) ≤ 0`. -/
theorem slutsky_diag_nonpos {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : slutskyMatrix D (x p w) l l ≤ 0 := by
  have h := proposition_2_F_2 hW hWA hd hD (Pi.single l 1)
  simpa [Matrix.mulVec_single, single_dotProduct] using h

/-- **Section 2.F** (MWG, p. 34). A good can be a Giffen good at `(p, w)` only if it is
inferior there: if `∂x_ℓ/∂p_ℓ > 0` then `∂x_ℓ/∂w < 0` (demand in `ℝ^L_+`). -/
theorem giffen_imp_inferior {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) (hX : ValuesInOrthant x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) (hG : 0 < priceEffect D l l) : wealthEffect D l < 0 := by
  have h := slutsky_diag_nonpos hW hWA hd hD l
  simp only [slutskyMatrix, Matrix.of_apply] at h
  have hx := hX p w hd l
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hcon hx]

/-- **Proposition 2.F.3** (MWG, p. 35). If a differentiable demand function is homogeneous of
degree zero and satisfies Walras' law, then `p·S(p, w) = 0` and `S(p, w) p = 0`. -/
theorem proposition_2_F_3 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (slutskyMatrix D (x p w)) = 0 ∧
      Matrix.mulVec (slutskyMatrix D (x p w)) p = 0 := by
  constructor
  · funext k
    have h2 := proposition_2_E_2 hW hd hD k
    have h3 := proposition_2_E_3 hW hd hD
    simp only [Matrix.vecMul, dotProduct, slutskyMatrix, Matrix.of_apply, Pi.zero_apply,
      mul_add, Finset.sum_add_distrib]
    have : ∑ l, p l * (wealthEffect D l * x p w k) =
        (∑ l, p l * wealthEffect D l) * x p w k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, h3, one_mul]
    linarith
  · rw [slutskyMatrix_mulVec, hW p w hd, homogeneous_deriv_identity hH hd hD]

/-- **Exercise 2.F.7** (MWG, p. 35): proof of Proposition 2.F.3 from Propositions 2.E.1–2.E.3.
-/
theorem exercise_2_F_7 {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w)) :
    Matrix.vecMul p (slutskyMatrix D (x p w)) = 0 ∧
      Matrix.mulVec (slutskyMatrix D (x p w)) p = 0 :=
  proposition_2_F_3 hH hW hd hD

/-- **Section 2.F** (MWG, p. 35). Under the hypotheses of Proposition 2.F.3 (with at least one
good), `S(p, w)` is singular. -/
theorem slutsky_det_eq_zero {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : (slutskyMatrix D (x p w)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨p, fun h => ?_, (proposition_2_F_3 hH hW hd hD).2⟩
  have := hd.1 l
  rw [h] at this
  exact lt_irrefl _ this

/-- **Section 2.F** (MWG, p. 35). Under the hypotheses of Proposition 2.F.3 (with at least one
good), `S(p, w)` is not negative definite: `p·S(p, w) p = 0` with `p ≠ 0`. -/
theorem slutsky_not_negDef {L : ℕ} {x : DemandFunction L} (hH : HomogeneousZero x)
    (hW : WalrasLaw x) {p : Fin L → ℝ} {w : ℝ} (hd : PWDomain p w)
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry x) D (p, w))
    (l : Fin L) : ¬ NegDef (slutskyMatrix D (x p w)) := by
  intro h
  have hp : p ≠ 0 := fun h0 => by have := hd.1 l; rw [h0] at this; exact lt_irrefl _ this
  have := h p hp
  rw [(proposition_2_F_3 hH hW hd hD).2, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- **Exercise 2.F.11** (MWG, p. 38), matrix form. A `2 × 2` matrix with `S p = 0` and
`p·S = 0` for some `p` with `p₂ ≠ 0` is symmetric. -/
theorem symmetric_of_two_by_two {S : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ} (hp : p 1 ≠ 0)
    (h1 : Matrix.vecMul p S = 0) (h2 : Matrix.mulVec S p = 0) : S.IsSymm := by
  have a := congrFun h1 0
  have b := congrFun h2 0
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at a b
  have h01 : S 0 1 = S 1 0 := by
    have : p 1 * (S 0 1 - S 1 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp
    · linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, h01]

/-- **Exercise 2.F.11** (MWG, p. 38) and the remark on p. 34. For `L = 2`, under the
hypotheses of Proposition 2.F.3, `S(p, w)` is symmetric. -/
theorem exercise_2_F_11 {x : DemandFunction 2} (hH : HomogeneousZero x) (hW : WalrasLaw x)
    {p : Fin 2 → ℝ} {w : ℝ} (hd : PWDomain p w) {D : ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 2 → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) : (slutskyMatrix D (x p w)).IsSymm :=
  symmetric_of_two_by_two (hd.1 1).ne' (proposition_2_F_3 hH hW hd hD).1
    (proposition_2_F_3 hH hW hd hD).2

/-- **Exercise 2.F.9(b)** (MWG, p. 38). For `L = 2`, a matrix `S` with `S p = 0` and `p·S = 0`
for some `p ≫ 0` (as the Slutsky matrix, by Proposition 2.F.3) and of rank 1 is negative
semidefinite iff any diagonal entry is negative. -/
theorem exercise_2_F_9b {S : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) (h1 : Matrix.vecMul p S = 0) (h2 : Matrix.mulVec S p = 0)
    (hrank : S.rank = 1) :
    (NegSemidef S ↔ S 0 0 < 0) ∧ (NegSemidef S ↔ S 1 1 < 0) := by
  have hp0 := hp 0
  have hp1 := hp 1
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    at a0 a1 b0 b1
  -- all entries are determined by `S 0 0`
  have e01 : S 0 1 = -(p 0 / p 1) * S 0 0 := by field_simp; linarith
  have e10 : S 1 0 = -(p 0 / p 1) * S 0 0 := by field_simp; linarith
  have e11 : S 1 1 = (p 0 / p 1) ^ 2 * S 0 0 := by
    field_simp
    have : p 1 * S 1 1 = -(p 0 * S 1 0) := by linarith
    rw [e10] at this
    field_simp at this
    nlinarith
  have hS0 : S 0 0 ≠ 0 := by
    intro h0
    have hz : S = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, e01, e10, e11]
    rw [hz, Matrix.rank_zero] at hrank
    exact zero_ne_one hrank
  have hq : ∀ z : Fin 2 → ℝ, z ⬝ᵥ S.mulVec z = S 0 0 * (z 0 - (p 0 / p 1) * z 1) ^ 2 := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, e01, e10, e11]
    ring
  have hns : NegSemidef S ↔ S 0 0 < 0 := by
    constructor
    · intro h
      have := h ![1, 0]
      have e : ((![1, 0] : Fin 2 → ℝ) 0 - p 0 / p 1 * (![1, 0] : Fin 2 → ℝ) 1) ^ 2 = 1 := by
        simp
      rw [hq, e, mul_one] at this
      exact lt_of_le_of_ne this hS0
    · intro h z
      rw [hq]
      exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
  refine ⟨hns, hns.trans ?_⟩
  rw [e11]
  have : 0 < (p 0 / p 1) ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h
    by_contra hc
    push Not at hc
    nlinarith

/-- **Exercise 2.F.8** (MWG, p. 38). Substitution terms in elasticity form:
`s̃_ℓk = (p_k/x_ℓ) s_ℓk = ε_ℓk + ε_ℓw b_k`. -/
theorem exercise_2_F_8 {L : ℕ} (D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (p xv : Fin L → ℝ)
    {w : ℝ} (hw : w ≠ 0) (l k : Fin L) :
    p k / xv l * slutskyMatrix D xv l k =
      priceElasticity D p xv l k + wealthElasticity D w xv l * budgetShare p xv w k := by
  simp only [slutskyMatrix, Matrix.of_apply, priceElasticity, wealthElasticity, budgetShare]
  field_simp

/-- **Exercise 2.F.5** (MWG, p. 38). If a demand function satisfying the weak axiom, Walras'
law (with values in `ℝ^L_+`) is homogeneous of degree one in wealth, then the law of demand
holds for uncompensated price changes: `(p' - p)·[x(p', w) - x(p, w)] ≤ 0`. -/
theorem exercise_2_F_5 {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x) (hWA : WeakAxiom x)
    (hX : ValuesInOrthant x) (h1 : HomogeneousOneInWealth x) {p p' : Fin L → ℝ} {w : ℝ}
    (hd : PWDomain p w) (hp' : StrictlyPositive p') :
    (p' - p) ⬝ᵥ (x p' w - x p w) ≤ 0 := by
  have hw := hd.2
  have hd' : PWDomain p' w := ⟨hp', hw⟩
  have hcw : 0 < compensatedWealth x p w p' := compensatedWealth_pos hW hX hd hp'
  set a := compensatedWealth x p w p' / w with ha
  have ha0 : 0 < a := div_pos hcw hw
  have hcwa : compensatedWealth x p w p' = a * w := by rw [ha]; field_simp
  obtain ⟨hc, _⟩ := proposition_2_F_1_i hW hWA p w p' hd hp' hcw
  rw [hcwa, h1 p' w a hd' ha0] at hc
  have hWp := hW p w hd
  have hWp' := hW p' w hd'
  set b := p ⬝ᵥ x p' w / w with hb
  have hpx' : p ⬝ᵥ x p' w = b * w := by rw [hb]; field_simp
  have hp'x : p' ⬝ᵥ x p w = a * w := hcwa
  -- the compensated law gives `1 ≤ a b`
  have hab : w * (1 - a * b) ≤ 0 := by
    have : (p' - p) ⬝ᵥ (a • x p' w - x p w) = w * (1 - a * b) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hWp', hp'x, hpx', hWp]
      ring
    linarith
  have hab' : 1 ≤ a * b := by nlinarith
  have hb0 : 0 < b := by
    by_contra hb0
    push Not at hb0
    nlinarith
  have hexp : (p' - p) ⬝ᵥ (x p' w - x p w) = w * (2 - a - b) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hWp', hp'x, hpx', hWp]
    ring
  rw [hexp]
  have : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  nlinarith

/-- **Exercise 2.F.5** (MWG, p. 38), infinitesimal version: under the same hypotheses and
differentiability, `dp·D_p x(p, w) dp ≤ 0` for every `dp`. -/
theorem exercise_2_F_5_infinitesimal {L : ℕ} {x : DemandFunction L} (hW : WalrasLaw x)
    (hWA : WeakAxiom x) (h1 : HomogeneousOneInWealth x) {p : Fin L → ℝ} {w : ℝ}
    (hd : PWDomain p w) {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry x) D (p, w)) (v : Fin L → ℝ) :
    v ⬝ᵥ Matrix.mulVec (priceJacobian D) v ≤ 0 := by
  have hS := proposition_2_F_2 hW hWA hd hD v
  have hDw := exercise_2_E_4_wealthJacobian h1 hd hD
  rw [slutskyMatrix_mulVec, deriv_apply_eq_mulVec, dotProduct_add, dotProduct_smul, hDw,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hS
  have hw := hd.2
  have : 0 ≤ (v ⬝ᵥ x p w) * (w⁻¹ * (v ⬝ᵥ x p w)) := by
    rw [mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr hw.le) (mul_self_nonneg _)
  linarith

end Kreps.CompetitiveFirms.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean`.

# Relationships between demand, indirect utility and expenditure functions

MWG, Section 3.G, pp. 67-75. Throughout, `u` is continuous on `ℝ^L_+` and represents a
strictly convex `≿` (so it is strictly quasiconcave and the Hicksian demand is single-valued).

* **Proposition 3.G.1** (Shephard's lemma): `h(p, ū) = ∇_p e(p, ū)`, proved through the duality
  theorem (the book's Proof 1). Local nonsatiation is not needed.
* **Proposition 3.G.2**: if a Hicksian demand function `h(·, ū)` is differentiable at `p̄`
  (the book asks for continuous differentiability), then `D_p h = D²_p e`, it is negative
  semidefinite (from the compensated law of demand), symmetric (Schwarz's theorem for `e`) and
  `D_p h(p̄, ū) p̄ = 0`; every good has a weak substitute.
* **Proposition 3.G.3** (the Slutsky equation): if a Walrasian demand function is differentiable
  at `(p̄, w̄)`, the Hicksian demand at `ū = v(p̄, w̄)` is differentiable at `p̄` with derivative
  matrix `S(p̄, w̄) = D_p x + D_w x xᵀ` (MWG Chapter 2's `slutskyMatrix`). Hence `S` is negative
  semidefinite, symmetric and `S p̄ = 0`.
* **Proposition 3.G.4** (Roy's identity): `∇_p v + (∂v/∂w) x = 0`; dividing requires
  `∂v/∂w ≠ 0`, which the book omits (correction B4, `proposition_3_G_4_printed_counterexample`).
* Exercise 3.G.1 (Shephard's lemma from Roy's identity), Hicksian versus Slutsky compensation
  (p. 72).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- The set of strictly positive price vectors is open. -/
theorem relations_isOpen_strictlyPositive (L : ℕ) :
    IsOpen {p : Fin L → ℝ | StrictlyPositive p} := by
  have : {p : Fin L → ℝ | StrictlyPositive p} = ⋂ l, {p : Fin L → ℝ | 0 < p l} := by
    ext p; simp [StrictlyPositive]
  rw [this]
  exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)

/-- Strictly positive prices remain strictly positive nearby. -/
theorem relations_eventually_strictlyPositive {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, StrictlyPositive q :=
  (relations_isOpen_strictlyPositive L).mem_nhds hp

/-- A strictly quasiconcave utility has convex upper level sets, so the EMP constraint set is
convex. -/
theorem convex_empConstraintSet {u : (Fin L → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) (ub : ℝ) :
    Convex ℝ (empConstraintSet u ub) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hq.1 hx.1 hy.1 ha hb hab, ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [← add_smul, hab, one_smul]
    exact hx.2
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have hb1 : b = 1 - a := by linarith
      have := hq.2 x hx.1 y hy.1 hxy a ha' (by linarith) ub hx.2 hy.2
      rw [hb1]
      exact this.le
    · subst hb'
      have : a = 1 := by linarith
      subst this
      simpa using hx.2
  · subst ha'
    have : b = 1 := by linarith
    subst this
    simpa using hy.2

/-- Shephard's lemma in terms of the utility: for `u` continuous and strictly quasiconcave on
`ℝ^L_+`, `p ≫ 0` and `x ∈ h(p, ū)`, `e(·, ū)` has derivative `q ↦ x·q` at `p`. -/
theorem shephard_lemma {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} {x : Fin L → ℝ} (hx : x ∈ hicksianDemand u p ub) :
    HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM x) p :=
  (duality_differentiable_of_unique (isClosed_empConstraintSet hu ub)
    (convex_empConstraintSet hq ub) hx
    fun _ hy => exercise_3_E_4_unique hu hq hp ub hy hx).2

/-- **Proposition 3.G.1** (MWG, p. 68; Shephard's lemma). Let `u` be continuous on `ℝ^L_+`,
representing a strictly convex `≿`, `p ≫ 0`, and `ū` attainable. Then `h(p, ū) = {x}` for a
single `x`, and `x = ∇_p e(p, ū)`: `h_l(p, ū) = ∂e(p, ū)/∂p_l` for every `l`. (Local nonsatiation
is not needed.) -/
theorem proposition_3_G_1 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub : ℝ} (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    ∃ x, hicksianDemand u p ub = {x} ∧
      HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM x) p ∧
      ∀ l, x l = gradientVec (fderiv ℝ (fun q => expenditure u q ub) p) l := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
  have hd := shephard_lemma hu hq hp hx
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun _ hy =>
    exercise_3_E_4_unique hu hq hp ub hy hx⟩, hd, fun l => ?_⟩
  rw [hd.fderiv, gradientVec_dualityDotCLM]

/-- The linear map `g ↦ (q ↦ g·q)`. -/
noncomputable def dualityDotLin : (Fin L → ℝ) →L[ℝ] ((Fin L → ℝ) →L[ℝ] ℝ) :=
  ∑ l, (ContinuousLinearMap.proj l).smulRight (ContinuousLinearMap.proj l)

/-- `dualityDotLin g = dualityDotCLM g`. -/
theorem dualityDotLin_apply (g : Fin L → ℝ) : dualityDotLin g = dualityDotCLM g := by
  ext q
  simp [dualityDotLin, dualityDotCLM]

/-- A Hicksian demand selection at `ū` (on `p ≫ 0`) is the gradient of `e(·, ū)` near any
`p̄ ≫ 0`. -/
theorem eventually_hasFDerivAt_expenditure {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u)
    {ub : ℝ} {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub) {p : Fin L → ℝ}
    (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q ub) (dualityDotCLM (hf q)) q := by
  filter_upwards [relations_eventually_strictlyPositive hp] with q hq'
  exact shephard_lemma hu hq hq' (hhf q hq')

/-- **Proposition 3.G.2(i)** (MWG, p. 69). If a Hicksian demand function `h(·, ū)` (a selection
from `h(p, ū)` for all `p ≫ 0`) has derivative `D` at `p̄ ≫ 0`, then `D_p h(p̄, ū) = D²_p e(p̄, ū)`:
the Hessian of `e(·, ū)` at `p̄` is the derivative matrix of `h(·, ū)`. -/
theorem proposition_3_G_2_i {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) :
    Kreps.CompetitiveFirms.ConsumerChoice.hessianMatrix (fun q => expenditure u q ub) p =
      jacobian D := by
  have heq : (fun y => gradientVec (fderiv ℝ (fun q => expenditure u q ub) y)) =ᶠ[𝓝 p] hf := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with y hy
    rw [hy.fderiv, gradientVec_dualityDotCLM]
  rw [Kreps.CompetitiveFirms.ConsumerChoice.hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]

/-- **Proposition 3.G.2(ii)** (MWG, pp. 69-70). The derivative matrix `D_p h(p̄, ū)` of a
Hicksian demand function is negative semidefinite: the differential form of the compensated law
of demand (3.E.5). -/
theorem proposition_3_G_2_ii (u : (Fin L → ℝ) → ℝ) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : NegSemidef (jacobian D) := by
  intro z
  rw [jacobian_mulVec]
  set γ : ℝ → Fin L → ℝ := fun t => p + t • z with hγ
  have hγd : HasDerivAt γ z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => hf (γ t)) (D z) 0 := by
    rw [← hγ0] at hD
    exact hD.comp_hasDerivAt 0 hγd
  have hg : HasDerivAt (fun t => ∑ l, z l * hf (γ t) l) (∑ l, z l * D z l) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (z l)
  apply hasDerivAt_nonpos_of_right_le hg
  have hcont : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (relations_eventually_strictlyPositive hp), self_mem_nhdsWithin]
    with t ht htpos
  have hlaw := proposition_3_E_4 u (hhf p hp) (hhf (γ t) ht)
  have hsub : γ t - p = t • z := by simp [γ]
  rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
  rw [hγ0]
  have : z ⬝ᵥ hf (γ t) - z ⬝ᵥ hf p ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have := mul_pos (show (0 : ℝ) < t from htpos) h
    linarith
  simp only [dotProduct] at this
  linarith

/-- **Proposition 3.G.2(iii)** (MWG, pp. 69-70). The derivative matrix `D_p h(p̄, ū)` is
symmetric: it is the Hessian of `e(·, ū)`, whose cross-partials agree (Schwarz's theorem). -/
theorem proposition_3_G_2_iii {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : ∀ i j, jacobian D i j = jacobian D j i := by
  have h1 : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q ub)
      (dualityDotLin (hf q)) q := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with q hq'
    rwa [dualityDotLin_apply]
  have h2 : HasFDerivAt (fun q => dualityDotLin (hf q)) (dualityDotLin.comp D) p :=
    dualityDotLin.hasFDerivAt.comp p hD
  intro i j
  have := second_derivative_symmetric_of_eventually h1 h2 (Pi.single j 1) (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one] at this
  simpa [jacobian] using this

/-- **Proposition 3.G.2(iv)** (MWG, pp. 69-70). `D_p h(p̄, ū) p̄ = 0`, from homogeneity of degree
zero of `h(·, ū)`. -/
theorem proposition_3_G_2_iv {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant L) u) {ub : ℝ}
    {hf : (Fin L → ℝ) → (Fin L → ℝ)} (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q ub)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : D p = 0 := by
  set γ : ℝ → Fin L → ℝ := fun t => p + t • p with hγ
  have hγd : HasDerivAt γ p 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => hf (γ t)) (D p) 0 := by
    have hD' := hD
    rw [← hγ0] at hD'
    exact hD'.comp_hasDerivAt 0 hγd
  have hconst : (fun t => hf (γ t)) =ᶠ[𝓝 0] fun _ => hf p := by
    have : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := lt_mem_nhds (by norm_num)
    filter_upwards [this] with t ht
    have hpos : 0 < 1 + t := by linarith
    have hγt : γ t = (1 + t) • p := by simp [γ, add_smul]
    have hmem := hhf (γ t) (by rw [hγt]; exact fun l => mul_pos hpos (hp l))
    rw [hγt, proposition_3_E_3_i u p ub hpos] at hmem
    rw [hγt]
    exact exercise_3_E_4_unique hu hq hp ub hmem (hhf p hp)
  have h0 : HasDerivAt (fun t => hf (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (hf p)).congr_of_eventuallyEq hconst
  exact hcomp.unique h0

/-- **Section 3.G** (MWG, p. 70). Every good has at least one (weak) substitute: if
`D_p h(p̄, ū)` is negative semidefinite with `D_p h(p̄, ū) p̄ = 0`, `p̄ ≫ 0` and there is a good
`k₀ ≠ l`, then `∂h_l/∂p_k ≥ 0` for some `k ≠ l`. -/
theorem every_good_has_substitute {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} {p : Fin L → ℝ}
    (hp : StrictlyPositive p) (hnsd : NegSemidef (jacobian D)) (hDp : D p = 0) (l : Fin L)
    {k₀ : Fin L} (hk₀ : k₀ ≠ l) : ∃ k, k ≠ l ∧ 0 ≤ jacobian D l k := by
  by_contra h
  push Not at h
  have hdiag : jacobian D l l ≤ 0 := by
    have := hnsd (Pi.single l 1)
    simpa [jacobian_mulVec, jacobian] using this
  have hrow : ∑ k, jacobian D l k * p k = 0 := by
    have := congrFun (jacobian_mulVec D p) l
    rw [hDp] at this
    simpa [Matrix.mulVec, dotProduct] using this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hrow
  have hneg : ∑ k ∈ Finset.univ.erase l, jacobian D l k * p k < 0 :=
    Finset.sum_neg (fun k hk => mul_neg_of_neg_of_pos (h k (Finset.ne_of_mem_erase hk)) (hp k))
      ⟨k₀, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩⟩
  have := mul_nonpos_of_nonpos_of_nonneg hdiag (hp l).le
  linarith

/-- The derivative of `q ↦ x(q, e(q, ū))` composed from `D_x` and Shephard's lemma has
derivative matrix equal to the Slutsky matrix `S = D_p x + D_w x xᵀ`. -/
theorem jacobian_slutsky_comp (Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)) (x : Fin L → ℝ) :
    jacobian (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM x))) =
      slutskyMatrix Dx x := by
  ext l k
  simp only [jacobian, slutskyMatrix, Matrix.of_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one, priceEffect, wealthEffect]
  have : ((Pi.single k 1 : Fin L → ℝ), x k) = (Pi.single k 1, 0) + x k • ((0 : Fin L → ℝ), 1) := by
    ext <;> simp
  rw [this, map_add, map_smul]
  simp [mul_comm]

/-- `v(p, w) > u(0)` at `p ≫ 0`, `w > 0` under local nonsatiation. -/
theorem relations_indirectUtility_gt_zero {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hrep : RepresentsOn (nonnegOrthant L) u r)
    (hu : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    u 0 < indirectUtility u p w :=
  (exp_indirectUtility_ge_zero hu hp le_rfl).trans_lt
    (proposition_3_D_3_ii_wealth hrep hu hlns hp le_rfl hw)

/-- **Proposition 3.G.3** (MWG, p. 71; the Slutsky equation). Let `u` be continuous on `ℝ^L_+`,
representing a locally nonsatiated, strictly convex `≿`; let `x(·, ·)` be a Walrasian demand
function (a selection from `x(p, w)` on `p ≫ 0`, `w > 0`) with derivative `D_x` at `(p̄, w̄)`,
and `ū = v(p̄, w̄)`. Then any Hicksian demand function `h(·, ū)` is differentiable at `p̄` with
derivative `q ↦ D_x(q, x(p̄, w̄)·q)`, whose matrix is the Slutsky matrix:
`∂h_l/∂p_k = ∂x_l/∂p_k + (∂x_l/∂w) x_k` (3.G.3)-(3.G.4). -/
theorem proposition_3_G_3 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {xf : DemandFunction L} (hxf : ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀))
    {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ q, StrictlyPositive q → hf q ∈ hicksianDemand u q (indirectUtility u p₀ w₀)) :
    HasFDerivAt hf
        (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM (xf p₀ w₀)))) p₀ ∧
      jacobian (Dx.comp ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod
        (dualityDotCLM (xf p₀ w₀)))) = slutskyMatrix Dx (xf p₀ w₀) := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀ with hub_def
  have hx₀ := hxf p₀ w₀ hpw
  have hub : u 0 < ub := relations_indirectUtility_gt_zero hrep hu hlns hpw.1 hpw.2
  have huxf : u (xf p₀ w₀) = ub := (indirectUtility_eq_of_mem hx₀).symm
  have hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x := ⟨xf p₀ w₀, hx₀.1.1, huxf.ge⟩
  have hepos : ∀ q, StrictlyPositive q → 0 < expenditure u q ub := by
    intro q hq'
    obtain ⟨y, hy⟩ := exercise_3_E_3 hu hq' hne
    have hy0 : y ≠ 0 := by
      rintro rfl
      linarith [hy.1.2]
    rw [expenditure_eq_of_mem hy]
    exact exp_dotProduct_pos hq' hy.1.1 hy0
  have hcomp : ∀ q, StrictlyPositive q → xf q (expenditure u q ub) ∈ hicksianDemand u q ub := by
    intro q hq'
    rw [equation_3_E_4_left hrep hu hlns hq' hub hne]
    exact hxf q _ ⟨hq', hepos q hq'⟩
  have he₀ : expenditure u p₀ ub = w₀ := by
    rw [hub_def]; exact equation_3_E_1_left hrep hu hlns hpw.1 hpw.2.le
  have hx₀h : xf p₀ w₀ ∈ hicksianDemand u p₀ ub := by
    have := hcomp p₀ hpw.1
    rwa [he₀] at this
  have hsh := shephard_lemma hu hq hpw.1 hx₀h
  have hφ : HasFDerivAt (fun q => (q, expenditure u q ub))
      ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM (xf p₀ w₀))) p₀ :=
    (hasFDerivAt_id p₀).prodMk hsh
  have hD' : HasFDerivAt (Function.uncurry xf) Dx (p₀, expenditure u p₀ ub) := by
    rw [he₀]; exact hD
  have hchain := hD'.comp p₀ hφ
  refine ⟨?_, jacobian_slutsky_comp Dx _⟩
  apply hchain.congr_of_eventuallyEq
  filter_upwards [relations_eventually_strictlyPositive hpw.1] with q hq'
  exact exercise_3_E_4_unique hu hq hq' ub (hhf q hq') (hcomp q hq')

/-- **Section 3.G** (MWG, p. 72). When demand is generated by preference maximization, the
Slutsky matrix `S(p̄, w̄)` is negative semidefinite, symmetric and satisfies `S(p̄, w̄) p̄ = 0`. -/
theorem slutsky_matrix_properties {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {xf : DemandFunction L} (hxf : ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀)) :
    NegSemidef (slutskyMatrix Dx (xf p₀ w₀)) ∧
      (∀ i j, slutskyMatrix Dx (xf p₀ w₀) i j = slutskyMatrix Dx (xf p₀ w₀) j i) ∧
      (slutskyMatrix Dx (xf p₀ w₀)).mulVec p₀ = 0 := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀
  have hx₀ := hxf p₀ w₀ hpw
  have hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x :=
    ⟨xf p₀ w₀, hx₀.1.1, (indirectUtility_eq_of_mem hx₀).le⟩
  have hsel : ∀ q, ∃ y, StrictlyPositive q → y ∈ hicksianDemand u q ub := by
    intro q
    by_cases hq' : StrictlyPositive q
    · obtain ⟨y, hy⟩ := exercise_3_E_3 hu hq' hne
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hq'⟩
  choose hf hhf using hsel
  obtain ⟨hdiff, hjac⟩ := proposition_3_G_3 hrep hu hlns hsc hxf hpw hD hhf
  rw [← hjac]
  refine ⟨proposition_3_G_2_ii u hhf hpw.1 hdiff, proposition_3_G_2_iii hu hq hhf hpw.1 hdiff, ?_⟩
  rw [jacobian_mulVec]
  exact proposition_3_G_2_iv hu hq hhf hpw.1 hdiff

/-- **Section 3.G** (MWG, p. 73). It is impossible to find (continuous, locally nonsatiated,
strictly convex) preferences that rationalize a differentiable demand function whose Slutsky
matrix is not symmetric at some `(p̄, w̄)`. -/
theorem no_rationalization_of_asymmetric_slutsky {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop} (hrep : RepresentsOn (nonnegOrthant L) u r)
    (hu : ContinuousOn u (nonnegOrthant L)) (hlns : LocallyNonsatiated (nonnegOrthant L) r)
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {xf : DemandFunction L}
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dx : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry xf) Dx (p₀, w₀)) {i j : Fin L}
    (hasym : slutskyMatrix Dx (xf p₀ w₀) i j ≠ slutskyMatrix Dx (xf p₀ w₀) j i) :
    ¬ ∀ p w, PWDomain p w → xf p w ∈ walrasianDemand u p w :=
  fun hxf => hasym ((slutsky_matrix_properties hrep hu hlns hsc hxf hpw hD).2.1 i j)

/-- **Section 3.G** (MWG, p. 72; Figure 3.G.2). Hicksian versus Slutsky wealth compensation:
for `x̄ ∈ x(p̄, w̄)` and `ū = u(x̄)`, `Δw_Hicks = e(p', ū) - w̄ ≤ p'·x̄ - w̄ = Δw_Slutsky`. -/
theorem hicks_le_slutsky_compensation (u : (Fin L → ℝ) → ℝ) {p₀ p' : Fin L → ℝ} {w₀ : ℝ}
    (hp' : StrictlyPositive p') {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p₀ w₀) :
    expenditure u p' (u x) - w₀ ≤ p' ⬝ᵥ x - w₀ := by
  have := supportFn_le (exp_bddBelow hp' (u x)) (⟨hx.1.1, le_rfl⟩ : x ∈ empConstraintSet u (u x))
  change expenditure u p' (u x) ≤ _ at this
  linarith

/-- **Proposition 3.G.4** (MWG, p. 73; Roy's identity), in the form that holds without extra
assumptions: if `v` is differentiable at `(p̄, w̄) ≫ 0` with derivative `D_v`, then
`∂v/∂p_l + (∂v/∂w) x_l(p̄, w̄) = 0` for every `l`; if moreover `∂v/∂w ≠ 0`,
`x_l(p̄, w̄) = -(∂v/∂p_l)/(∂v/∂w)`. -/
theorem proposition_3_G_4 {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) (hsc : PrefStrictlyConvex (nonnegOrthant L) r)
    {p₀ : Fin L → ℝ} {w₀ : ℝ} (hpw : PWDomain p₀ w₀)
    {Dv : ((Fin L → ℝ) × ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) Dv (p₀, w₀))
    {x : Fin L → ℝ} (hx : x ∈ walrasianDemand u p₀ w₀) :
    (∀ l, Dv (Pi.single l 1, 0) + Dv (0, 1) * x l = 0) ∧
      (Dv (0, 1) ≠ 0 → ∀ l, x l = -(Dv (Pi.single l 1, 0) / Dv (0, 1))) := by
  have hq := (prefStrictlyConvex_iff_strictlyQuasiconcaveOn (convex_nonnegOrthant L) hrep).mp hsc
  set ub := indirectUtility u p₀ w₀ with hub_def
  have huxf : u x = ub := (indirectUtility_eq_of_mem hx).symm
  have hub : u 0 < ub := relations_indirectUtility_gt_zero hrep hu hlns hpw.1 hpw.2
  have hne : ∃ y ∈ nonnegOrthant L, ub ≤ u y := ⟨x, hx.1.1, huxf.ge⟩
  obtain ⟨hxh, he₀⟩ := proposition_3_E_1_i hrep hlns hx
  rw [huxf] at hxh he₀
  have hsh := shephard_lemma hu hq hpw.1 hxh
  have hφ : HasFDerivAt (fun q => (q, expenditure u q ub))
      ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod (dualityDotCLM x)) p₀ :=
    (hasFDerivAt_id p₀).prodMk hsh
  have hD' : HasFDerivAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) Dv
      (p₀, expenditure u p₀ ub) := by
    rw [he₀]; exact hD
  have hchain := hD'.comp p₀ hφ
  have hconst : (fun q => indirectUtility u q (expenditure u q ub)) =ᶠ[𝓝 p₀] fun _ => ub := by
    filter_upwards [relations_eventually_strictlyPositive hpw.1] with q hq'
    exact equation_3_E_1_right hu hq' hub hne
  have h0 : HasFDerivAt (fun q => indirectUtility u q (expenditure u q ub)) 0 p₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) ub p₀).congr_of_eventuallyEq hconst
  have heq := hchain.unique h0
  have key : ∀ l, Dv (Pi.single l 1, 0) + Dv (0, 1) * x l = 0 := by
    intro l
    have := congrArg (fun f : (Fin L → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
      zero_apply] at this
    have hsplit : ((Pi.single l 1 : Fin L → ℝ), x l) =
        (Pi.single l 1, 0) + x l • ((0 : Fin L → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at this
    linarith
  refine ⟨key, fun hw l => ?_⟩
  have := key l
  field_simp
  linarith

/-- The utility `(x₁ - 1)³` on `ℝ¹_+` of correction B4. -/
def royCounterexampleUtility (x : Fin 1 → ℝ) : ℝ := (x 0 - 1) ^ 3

/-- The cube is strictly increasing. -/
theorem relations_cube_strictMono : StrictMono fun t : ℝ => t ^ 3 :=
  Odd.strictMono_pow (by decide)

/-- For the utility `(x₁ - 1)³` on `ℝ¹_+`, `v(p, w) = (w/p - 1)³` and `x(p, w) = w/p`. -/
theorem royCounterexample_demand {p : Fin 1 → ℝ} (hp : 0 < p 0) {w : ℝ} (hw : 0 ≤ w) :
    (fun _ => w / p 0) ∈ walrasianDemand royCounterexampleUtility p w ∧
      indirectUtility royCounterexampleUtility p w = (w / p 0 - 1) ^ 3 := by
  have hdot : ∀ y : Fin 1 → ℝ, p ⬝ᵥ y = p 0 * y 0 := by intro y; simp [dotProduct]
  have hmem : (fun _ => w / p 0) ∈ walrasianDemand royCounterexampleUtility p w := by
    refine ⟨⟨fun _ => div_nonneg hw hp.le, ?_⟩, fun y hy => ?_⟩
    · rw [hdot, mul_div_cancel₀ _ hp.ne']
    · have h1 := hy.2
      rw [hdot] at h1
      have h2 : y 0 ≤ w / p 0 := by rw [le_div_iff₀ hp]; linarith
      exact relations_cube_strictMono.monotone (by linarith : y 0 - 1 ≤ w / p 0 - 1)
  exact ⟨hmem, (indirectUtility_eq_of_mem hmem).trans rfl⟩

/-- **Proposition 3.G.4** as printed (MWG, p. 73) is false when `∂v/∂w = 0` (correction B4).
For `L = 1` and `u(x) = (x - 1)³` (continuous, locally nonsatiated, strictly convex on `ℝ¹_+`),
`v(p, w) = (w/p - 1)³` is differentiable at `(1, 1)` with zero derivative, so
`-(∂v/∂p)/(∂v/∂w)` is `0/0` (in Lean, `0`), while `x(1, 1) = 1`. -/
theorem proposition_3_G_4_printed_counterexample :
    RepresentsOn (nonnegOrthant 1) royCounterexampleUtility (utilityPref royCounterexampleUtility) ∧
      ContinuousOn royCounterexampleUtility (nonnegOrthant 1) ∧
      LocallyNonsatiated (nonnegOrthant 1) (utilityPref royCounterexampleUtility) ∧
      PrefStrictlyConvex (nonnegOrthant 1) (utilityPref royCounterexampleUtility) ∧
      HasFDerivAt (fun q : (Fin 1 → ℝ) × ℝ => indirectUtility royCounterexampleUtility q.1 q.2)
        (0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (1, 1) ∧
      walrasianDemand royCounterexampleUtility 1 1 = {1} ∧
      (1 : Fin 1 → ℝ) 0 ≠ -((0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (Pi.single 0 1, 0) /
        (0 : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ) (0, 1)) := by
  have hmono : ∀ a b : Fin 1 → ℝ, a 0 < b 0 →
      royCounterexampleUtility a < royCounterexampleUtility b := by
    intro a b h
    exact relations_cube_strictMono (by linarith : a 0 - 1 < b 0 - 1)
  have hle : ∀ a b : Fin 1 → ℝ, royCounterexampleUtility a ≤ royCounterexampleUtility b →
      a 0 ≤ b 0 := by
    intro a b h
    by_contra h'
    exact absurd h (not_le.mpr (hmono b a (not_le.mp h')))
  refine ⟨representsOn_utilityPref _ _, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · exact (by unfold royCounterexampleUtility; fun_prop :
      Continuous royCounterexampleUtility).continuousOn
  · intro x hx ε hε
    refine ⟨x + fun _ => ε, fun l => add_nonneg (hx l) hε.le, ?_, ?_⟩
    · rw [euclidDist_add_const]
      simp [abs_of_pos hε]
    · exact ⟨(hmono _ _ (by simp [hε])).le, not_le.mpr (hmono _ _ (by simp [hε]))⟩
  · intro x _ y _ z _ hy hz hyz α hα0 hα1
    have hy' := hle x y hy
    have hz' := hle x z hz
    have hyz' : y 0 ≠ z 0 := by
      intro h
      apply hyz
      funext i
      fin_cases i
      exact h
    have hmix : x 0 < (α • y + (1 - α) • z) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hyz' with h | h
      · nlinarith
      · nlinarith
    exact ⟨(hmono _ _ hmix).le, not_le.mpr (hmono _ _ hmix)⟩
  · have hev : (fun q : (Fin 1 → ℝ) × ℝ => indirectUtility royCounterexampleUtility q.1 q.2)
        =ᶠ[𝓝 (1, 1)]
        fun q => (q.2 / q.1 0 - 1) ^ 3 := by
      have h1 : ∀ᶠ q : (Fin 1 → ℝ) × ℝ in 𝓝 (1, 1), 0 < q.1 0 :=
        (continuous_apply 0 |>.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp))
      have h2 : ∀ᶠ q : (Fin 1 → ℝ) × ℝ in 𝓝 (1, 1), 0 < q.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds (by simp))
      filter_upwards [h1, h2] with q hq1 hq2
      exact (royCounterexample_demand hq1 hq2.le).2
    apply HasFDerivAt.congr_of_eventuallyEq _ hev
    have hg : DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × ℝ => q.2 / q.1 0 - 1) (1, 1) := by
      fun_prop (disch := simp)
    have := hg.hasFDerivAt.pow 3
    convert this using 1
    simp
  · have hone : (fun _ : Fin 1 => (1 : ℝ) / (1 : Fin 1 → ℝ) 0) = 1 := by
      funext; simp
    have := (royCounterexample_demand (p := 1) (by simp) zero_le_one).1
    rw [hone] at this
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨this, fun y hy => ?_⟩
    have h1 := hy.2 1 this.1
    have h2 := hy.1.2
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Pi.one_apply, one_mul,
      Finset.sum_singleton] at h2
    have h3 := hle _ _ h1
    funext i
    rw [Subsingleton.elim i 0]
    simp only [Pi.one_apply] at h3 ⊢
    linarith

/-- **Exercise 3.G.1** (MWG, p. 99). Proposition 3.G.1 follows from Roy's identity: if `v` is
differentiable at `(p̄, e(p̄))` with `∂v/∂w ≠ 0`, `e` is differentiable at `p̄`, `v(p, e(p)) = ū`
near `p̄`, and Roy's identity holds for `x̄ = x(p̄, e(p̄)) = h(p̄, ū)`, then `∇e(p̄) = x̄`. -/
theorem exercise_3_G_1 {E : (Fin L → ℝ) → ℝ} {V : (Fin L → ℝ) × ℝ → ℝ} {p₀ x : Fin L → ℝ}
    {ub : ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ} {Dv : ((Fin L → ℝ) × ℝ) →L[ℝ] ℝ}
    (hE : HasFDerivAt E E' p₀) (hV : HasFDerivAt V Dv (p₀, E p₀))
    (hid : ∀ᶠ q in 𝓝 p₀, V (q, E q) = ub) (hw : Dv (0, 1) ≠ 0)
    (hroy : ∀ l, x l = -(Dv (Pi.single l 1, 0) / Dv (0, 1))) : gradientVec E' = x := by
  have hφ : HasFDerivAt (fun q => (q, E q)) ((ContinuousLinearMap.id ℝ (Fin L → ℝ)).prod E') p₀ :=
    (hasFDerivAt_id p₀).prodMk hE
  have hchain := hV.comp p₀ hφ
  have h0 : HasFDerivAt (fun q => V (q, E q)) 0 p₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) ub p₀).congr_of_eventuallyEq hid
  have heq := hchain.unique h0
  funext l
  have := congrArg (fun f : (Fin L → ℝ) →L[ℝ] ℝ => f (Pi.single l 1)) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at this
  have hsplit : ((Pi.single l 1 : Fin L → ℝ), E' (Pi.single l 1)) =
      (Pi.single l 1, 0) + E' (Pi.single l 1) • ((0 : Fin L → ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at this
  rw [hroy l, gradientVec]
  field_simp
  linarith

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/Profit.lean`.

# The profit maximization problem (MWG Section 5.C, pp. 135-139)

The profit function and supply correspondence of a production set `Y ⊆ ℝ^L`:

* `profitFn Y p = sup {p·y : y ∈ Y}` with values in `[-∞, +∞]` (footnote 5), its real version
  `profit Y p` (where `p·y` is bounded above on `Y`), and `supply Y p`, the set of
  profit-maximizing plans. The bridge `profit_eq_neg_supportFn` gives `π(p) = -μ_{-Y}(p)`
  (p. 137) in terms of Chapter 3's support function.
* The constant-returns example on p. 136, **Exercise 5.C.1**, the law of supply (5.C.3).
* **Proposition 5.C.1** (i)-(vii), with **Exercise 5.C.2** (= (ii)).

Departures (see `docs/corrections.md`): (iii) is false as printed with prices `p ≫ 0`
(`proposition_5_C_1_iii_counterexample`); it holds with all `p ≥ 0`
(`proposition_5_C_1_iii_nonneg`) and with `p ≫ 0` when profits are bounded at some `p₀ ≫ 0`
(`proposition_5_C_1_iii`). Hotelling's lemma (vi) needs convexity
(`proposition_5_C_1_vi_nonconvex_counterexample`); (vii) is proved for convex `Y`, with the
semidefiniteness and `Dy(p̄)p̄ = 0` parts for every `Y`.
-/

namespace Kreps.CompetitiveFirms

open Kreps.CompetitiveFirms.ClassicalDemand Kreps.CompetitiveFirms.ConsumerChoice Filter Topology

variable {L : ℕ}

/-- **Section 5.C** (MWG, p. 136, footnote 5). The profit function
`π(p) = sup {p·y : y ∈ Y}`, with values in `[-∞, +∞]`. -/
noncomputable def profitFn (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : EReal :=
  ⨆ y ∈ Y, ((p ⬝ᵥ y : ℝ) : EReal)

/-- The real profit function `sup {p·y : y ∈ Y}`, meaningful where `p·y` is bounded above on a
nonempty `Y` (there it equals `profitFn`, `profitFn_eq_coe`). -/
noncomputable def profit (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' Y)

/-- **Section 5.C** (MWG, p. 136). The supply correspondence `y(p) = {y ∈ Y : p·y = π(p)}`, the
set of profit-maximizing production plans. -/
def supply (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) : Set (Fin L → ℝ) :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, p ⬝ᵥ y' ≤ p ⬝ᵥ y}

/-- `p·y ≤ π(p)` for every `y ∈ Y`. -/
theorem le_profitFn {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} (hy : y ∈ Y) :
    ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p :=
  le_iSup₂ (f := fun y (_ : y ∈ Y) => ((p ⬝ᵥ y : ℝ) : EReal)) y hy

/-- An upper bound for profits bounds the profit function. -/
theorem profitFn_le {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ} {c : EReal}
    (h : ∀ y ∈ Y, ((p ⬝ᵥ y : ℝ) : EReal) ≤ c) : profitFn Y p ≤ c :=
  iSup₂_le h

/-- Where profits are bounded above on a nonempty `Y`, the two profit functions agree. -/
theorem profitFn_eq_coe {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty) {p : Fin L → ℝ}
    (hb : BddAbove ((fun y => p ⬝ᵥ y) '' Y)) : profitFn Y p = (profit Y p : EReal) := by
  apply le_antisymm
  · exact profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨y, hy, rfl⟩)
  · by_contra h
    rw [not_le] at h
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have : profit Y p ≤ r := by
      apply csSup_le (hne.image _)
      rintro _ ⟨y, hy, rfl⟩
      exact (EReal.coe_le_coe_iff.mp ((le_profitFn hy).trans hr1.le))
    have := EReal.coe_lt_coe_iff.mp hr2
    linarith

/-- **Footnote 5** (MWG, p. 136). Where profits are unbounded, `π(p) = +∞`. -/
theorem profitFn_eq_top {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ}
    (hb : ¬ BddAbove ((fun y => p ⬝ᵥ y) '' Y)) : profitFn Y p = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  rw [not_bddAbove_iff] at hb
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hb r
  exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_profitFn hy)

/-- `π(p) < +∞` exactly when profits are bounded above. -/
theorem profitFn_lt_top_iff {Y : Set (Fin L → ℝ)} {p : Fin L → ℝ} :
    profitFn Y p < ⊤ ↔ BddAbove ((fun y => p ⬝ᵥ y) '' Y) := by
  constructor
  · intro h
    by_contra hb
    rw [profitFn_eq_top hb] at h
    exact lt_irrefl _ h
  · rintro ⟨m, hm⟩
    exact (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hm ⟨y, hy, rfl⟩)).trans_lt
      (EReal.coe_lt_top m)

/-- A profit-maximizing plan gives the value of the profit function. -/
theorem profit_eq_of_mem_supply {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} (hy : y ∈ supply Y p) :
    profit Y p = p ⬝ᵥ y :=
  IsGreatest.csSup_eq ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩

/-- A profit-maximizing plan gives the value of the extended profit function. -/
theorem profitFn_eq_of_mem_supply {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ}
    (hy : y ∈ supply Y p) : profitFn Y p = ((p ⬝ᵥ y : ℝ) : EReal) :=
  le_antisymm (profitFn_le fun y' hy' => EReal.coe_le_coe_iff.mpr (hy.2 y' hy'))
    (le_profitFn hy.1)

/-- `y ∈ y(p)` iff `y ∈ Y` and `p·y = π(p)`, the book's definition (p. 136). -/
theorem mem_supply_iff {Y : Set (Fin L → ℝ)} {p y : Fin L → ℝ} :
    y ∈ supply Y p ↔ y ∈ Y ∧ ((p ⬝ᵥ y : ℝ) : EReal) = profitFn Y p := by
  constructor
  · intro hy
    exact ⟨hy.1, (profitFn_eq_of_mem_supply hy).symm⟩
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun y' hy' => ?_⟩
    have := le_profitFn (p := p) hy'
    rw [← h] at this
    exact EReal.coe_le_coe_iff.mp this

open scoped Pointwise in
/-- **Section 5.C** (MWG, p. 137). `π(p) = -μ_{-Y}(p)`, where `μ_{-Y}` is Chapter 3's support
function (Definition 3.F.1) of `-Y`. -/
theorem profit_eq_neg_supportFn (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    profit Y p = -supportFn (-Y) p := by
  unfold profit supportFn
  have : (fun x => p ⬝ᵥ x) '' (-Y) = -((fun y => p ⬝ᵥ y) '' Y) := by
    ext t
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, by simp [dotProduct_neg]⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨-y, by rwa [neg_neg], by rw [dotProduct_neg, h, neg_neg]⟩
  rw [this, Real.sInf_neg, neg_neg]

open scoped Pointwise in
/-- **Section 5.C** (MWG, p. 137). The supply correspondence is `-` the set of minimizers of
`p·x` on `-Y`. -/
theorem supply_eq_neg_supportArgmin (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    supply Y p = -supportArgmin (-Y) p := by
  ext y
  simp only [supply, supportArgmin, Set.mem_neg, Set.mem_ofPred_eq, neg_neg]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, fun x hx => ?_⟩
    have := hmax (-x) hx
    simp only [dotProduct_neg] at this ⊢
    linarith
  · rintro ⟨hy, hmin⟩
    refine ⟨hy, fun y' hy' => ?_⟩
    have := hmin (-y') (by rwa [neg_neg])
    simp only [dotProduct_neg] at this ⊢
    linarith

open scoped Pointwise in
/-- Boundedness of profits on `Y` is boundedness below of `p·x` on `-Y`. -/
theorem bddAbove_iff_bddBelow_neg (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    BddAbove ((fun y => p ⬝ᵥ y) '' Y) ↔ BddBelow ((fun x => p ⬝ᵥ x) '' (-Y)) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hm ⟨-x, hx, rfl⟩
    simp only [dotProduct_neg] at this
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hm ⟨-y, by rwa [Set.mem_neg, neg_neg], rfl⟩
    simp only [dotProduct_neg] at this
    linarith

/-! ### The example on p. 136 and Exercise 5.C.1 -/

/-- The constant-returns technology of p. 136: one unit of good 2 per unit of good 1 used,
with free disposal: `{y ∈ ℝ² : y₁ ≤ 0, y₁ + y₂ ≤ 0}`. -/
def oneForOneTech : Set (Fin 2 → ℝ) := {y | y 0 ≤ 0 ∧ y 0 + y 1 ≤ 0}

/-- **Section 5.C** (MWG, p. 136). For the one-for-one constant-returns technology and `p ≫ 0`,
`π(p) = 0` if `p₂ ≤ p₁` and `π(p) = +∞` if `p₂ > p₁`. -/
theorem example_5_C_profit_oneForOne {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    (p 1 ≤ p 0 → profitFn oneForOneTech p = 0) ∧
      (p 0 < p 1 → profitFn oneForOneTech p = ⊤) := by
  constructor
  · intro h
    apply le_antisymm
    · apply profitFn_le
      rintro y ⟨h0, h1⟩
      rw [EReal.coe_nonpos]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [hp 0, hp 1]
    · have := le_profitFn (Y := oneForOneTech) (p := p) (y := 0)
        ⟨le_rfl, by simp⟩
      simpa using this
  · intro h
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set t := (|r| + 1) / (p 1 - p 0) with ht
    have hpos : 0 < p 1 - p 0 := by linarith
    refine ⟨_, ⟨![-t, t], ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, neg_nonpos]
      exact div_nonneg (by positivity) hpos.le
    · simp
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : p 0 * -t + p 1 * t = |r| + 1 := by
        rw [ht]
        field_simp
        ring
      rw [this]
      linarith [le_abs_self r]

/-- **Exercise 5.C.1** (MWG, p. 136). With nondecreasing returns to scale, either `π(p) ≤ 0` or
`π(p) = +∞`. -/
theorem exercise_5_C_1 {Y : Set (Fin L → ℝ)} (h : NondecreasingReturns Y) (p : Fin L → ℝ) :
    profitFn Y p ≤ 0 ∨ profitFn Y p = ⊤ := by
  by_cases hpos : ∃ y ∈ Y, 0 < p ⬝ᵥ y
  · right
    obtain ⟨y, hy, hpy⟩ := hpos
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set α := max 1 ((|r| + 1) / (p ⬝ᵥ y)) with hα
    refine ⟨_, ⟨α • y, h y hy α (le_max_left _ _), rfl⟩, ?_⟩
    change r < p ⬝ᵥ (α • y)
    rw [dotProduct_smul, smul_eq_mul]
    have h1 : (|r| + 1) / (p ⬝ᵥ y) ≤ α := le_max_right _ _
    have h2 : |r| + 1 ≤ α * (p ⬝ᵥ y) := by
      rwa [div_le_iff₀ hpy] at h1
    linarith [le_abs_self r]
  · left
    push Not at hpos
    exact profitFn_le fun y hy => EReal.coe_nonpos.mpr (hpos y hy)

/-! ### Proposition 5.C.1 -/

/-- **Proposition 5.C.1(i)** (MWG, p. 138). The profit function is homogeneous of degree one:
`π(αp) = απ(p)` for `α > 0`. -/
theorem proposition_5_C_1_i (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 < α) :
    profitFn Y (α • p) = (α : EReal) * profitFn Y p := by
  have key : ∀ (β : ℝ), 0 < β → ∀ q : Fin L → ℝ,
      profitFn Y (β • q) ≤ (β : EReal) * profitFn Y q := by
    intro β hβ q
    apply profitFn_le
    intro y hy
    rw [smul_dotProduct, smul_eq_mul, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr hβ.le)
  apply le_antisymm (key α hα p)
  have h2 := key α⁻¹ (inv_pos.mpr hα) (α • p)
  rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h2
  calc (α : EReal) * profitFn Y p ≤ (α : EReal) * ((α⁻¹ : ℝ) * profitFn Y (α • p)) :=
        mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.mpr hα.le)
    _ = profitFn Y (α • p) := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]

/-- **Proposition 5.C.1(ii)** and **Exercise 5.C.2** (MWG, p. 138). The profit function is
convex: `π(αp + (1-α)p') ≤ απ(p) + (1-α)π(p')` for `α ∈ [0, 1]`, in `[-∞, +∞]`. -/
theorem proposition_5_C_1_ii (Y : Set (Fin L → ℝ)) (p p' : Fin L → ℝ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    profitFn Y (α • p + (1 - α) • p') ≤
      (α : EReal) * profitFn Y p + ((1 - α : ℝ) : EReal) * profitFn Y p' := by
  apply profitFn_le
  intro y hy
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr h0))
    (mul_le_mul_of_nonneg_left (le_profitFn hy) (EReal.coe_nonneg.mpr (by linarith)))

/-- **Exercise 5.C.2** (MWG, p. 138), the hint's argument for a maximizer `y ∈ y(αp + (1-α)p')`. -/
theorem exercise_5_C_2 (Y : Set (Fin L → ℝ)) (p p' : Fin L → ℝ) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    profitFn Y (α • p + (1 - α) • p') ≤
      (α : EReal) * profitFn Y p + ((1 - α : ℝ) : EReal) * profitFn Y p' :=
  proposition_5_C_1_ii Y p p' h0 h1

/-- **Proposition 5.C.1(ii)** (MWG, p. 138), real form: `π` is convex on the convex set of
prices at which profits are bounded, from the concavity of Chapter 3's support function. -/
theorem proposition_5_C_1_ii_real {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty) :
    ConvexOn ℝ {p : Fin L → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)} (profit Y) := by
  have hne' : (-Y).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨-y, by rwa [Set.mem_neg, neg_neg]⟩
  have hc := supportFn_concaveOn hne'
  have hdom : {p : Fin L → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)} =
      {p : Fin L → ℝ | BddBelow ((fun x => p ⬝ᵥ x) '' (-Y))} := by
    ext p
    exact bddAbove_iff_bddBelow_neg Y p
  rw [hdom]
  have : profit Y = -supportFn (-Y) := funext fun p => profit_eq_neg_supportFn Y p
  rw [this]
  exact hc.neg

/-- A nonzero vector of `ℝ^L` with a negative coordinate is unbounded against free disposal:
if `Y` is nonempty with free disposal and `p·y ≤ c` on `Y`, then `p ≥ 0`. -/
theorem nonneg_of_bdd_freeDisposal {Y : Set (Fin L → ℝ)} (hne : Y.Nonempty)
    (hfd : FreeDisposal Y) {p : Fin L → ℝ} {c : ℝ} (hc : ∀ y ∈ Y, p ⬝ᵥ y ≤ c) : 0 ≤ p := by
  intro l
  by_contra hl0
  have hl : p l < 0 := not_le.mp hl0
  have hpl : p l ≠ 0 := hl.ne
  obtain ⟨y, hy⟩ := hne
  set t := (|c| + |p ⬝ᵥ y| + 1) / (-p l) with ht
  have htpos : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have hmem : y - t • Pi.single l 1 ∈ Y := by
    apply hfd y hy
    exact sub_le_self y (smul_nonneg htpos (Pi.single_nonneg.mpr zero_le_one))
  have := hc _ hmem
  rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at this
  have h2 : t * p l = -(|c| + |p ⬝ᵥ y| + 1) := by
    rw [ht, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hpl, mul_one]
  rw [h2] at this
  linarith [le_abs_self c, neg_abs_le (p ⬝ᵥ y)]

/-- **Proposition 5.C.1(iii)**, corrected (MWG, p. 138). If `Y` is closed, convex and has free
disposal, then `Y = {y : p·y ≤ π(p) for all p ≥ 0}`. -/
theorem proposition_5_C_1_iii_nonneg {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    (hc : Convex ℝ Y) (hfd : FreeDisposal Y) :
    Y = {y | ∀ p : Fin L → ℝ, 0 ≤ p → ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p} := by
  ext x
  constructor
  · intro hx p _
    exact le_profitFn hx
  · intro hx
    by_contra hxY
    rcases Y.eq_empty_or_nonempty with hY | hne
    · have := hx 0 le_rfl
      rw [hY] at this
      simp [profitFn] at this
    obtain ⟨q, c, hqx, hqY⟩ := separation_section_3_F hcl hc hxY
    have hb : ∀ y ∈ Y, (-q) ⬝ᵥ y ≤ -c := by
      intro y hy
      rw [neg_dotProduct]
      linarith [hqY y hy]
    have hp0 := nonneg_of_bdd_freeDisposal hne hfd hb
    have h1 := (hx (-q) hp0).trans (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hb y hy))
    have h2 := EReal.coe_le_coe_iff.mp h1
    rw [neg_dotProduct] at h2
    linarith

/-- **Proposition 5.C.1(iii)** (MWG, p. 138) with prices `p ≫ 0`, under the extra hypothesis
that profits are bounded at some `p₀ ≫ 0` (or `Y = ∅`): if `Y` is closed, convex and has free
disposal, then `Y = {y : p·y ≤ π(p) for all p ≫ 0}`. -/
theorem proposition_5_C_1_iii {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    (hfd : FreeDisposal Y) {p₀ : Fin L → ℝ} (hp₀ : StrictlyPositive p₀)
    (hb₀ : BddAbove ((fun y => p₀ ⬝ᵥ y) '' Y)) :
    Y = {y | ∀ p : Fin L → ℝ, StrictlyPositive p → ((p ⬝ᵥ y : ℝ) : EReal) ≤ profitFn Y p} := by
  ext x
  constructor
  · intro hx p _
    exact le_profitFn hx
  · intro hx
    by_contra hxY
    rcases Y.eq_empty_or_nonempty with hY | hne
    · have := hx p₀ hp₀
      rw [hY] at this
      simp [profitFn] at this
    obtain ⟨m, hm⟩ := hb₀
    obtain ⟨q, c, hqx, hqY⟩ := separation_section_3_F hcl hc hxY
    have hb : ∀ y ∈ Y, (-q) ⬝ᵥ y ≤ -c := by
      intro y hy
      rw [neg_dotProduct]
      linarith [hqY y hy]
    have hp0 := nonneg_of_bdd_freeDisposal hne hfd hb
    set δ := (-q) ⬝ᵥ x + c with hδ
    have hδpos : 0 < δ := by rw [hδ, neg_dotProduct]; linarith
    set A := |m - p₀ ⬝ᵥ x| with hA
    set ε := δ / (2 * (δ + A)) with hε
    have hδA : 0 < δ + A := by positivity
    have hεpos : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [hε, div_lt_one (by positivity)]
      have : 0 ≤ A := abs_nonneg _
      linarith
    set p := (1 - ε) • (-q) + ε • p₀ with hp
    have hppos : StrictlyPositive p := by
      intro l
      simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hp0 l
      have := hp₀ l
      have : 0 ≤ (1 - ε) * (-q) l := mul_nonneg (by linarith) (hp0 l)
      nlinarith
    have hbound : ∀ y ∈ Y, p ⬝ᵥ y ≤ (1 - ε) * (-c) + ε * m := by
      intro y hy
      simp only [hp, add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb y hy) (by linarith))
        (mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) hεpos.le)
    have h1 := (hx p hppos).trans
      (profitFn_le fun y hy => EReal.coe_le_coe_iff.mpr (hbound y hy))
    have h2 := EReal.coe_le_coe_iff.mp h1
    simp only [hp, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
    have hkey : ε * (δ + A) < δ := by
      have : ε * (δ + A) = δ / 2 := by
        rw [hε]
        field_simp
      linarith
    have hAge : m - p₀ ⬝ᵥ x ≤ A := le_abs_self _
    have : (1 - ε) * ((-q) ⬝ᵥ x) + ε * (p₀ ⬝ᵥ x) - ((1 - ε) * (-c) + ε * m) =
        (1 - ε) * δ - ε * (m - p₀ ⬝ᵥ x) := by
      rw [hδ]; ring
    nlinarith

/-- **Proposition 5.C.1(iii)** is false as printed (correction): `Y = {y ∈ ℝ² : y₂ ≤ 0}` is
nonempty, closed, convex and has free disposal, `π(p) = +∞` for every `p ≫ 0`, so
`{y : p·y ≤ π(p) for all p ≫ 0} = ℝ² ≠ Y`. -/
theorem proposition_5_C_1_iii_counterexample :
    let Y : Set (Fin 2 → ℝ) := {y | y 1 ≤ 0}
    Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ FreeDisposal Y ∧
      (∀ p : Fin 2 → ℝ, StrictlyPositive p → profitFn Y p = ⊤) ∧
      ![0, 1] ∉ Y ∧
      ∀ p : Fin 2 → ℝ, StrictlyPositive p →
        ((p ⬝ᵥ ![0, 1] : ℝ) : EReal) ≤ profitFn Y p := by
  intro Y
  have htop : ∀ p : Fin 2 → ℝ, StrictlyPositive p → profitFn Y p = ⊤ := by
    intro p hp
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    refine ⟨_, ⟨![(|r| + 1) / p 0, 0], by simp [Y], rfl⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero]
    rw [mul_div_cancel₀ _ (hp 0).ne']
    linarith [le_abs_self r]
  refine ⟨⟨0, by simp [Y]⟩, isClosed_le (continuous_apply 1) continuous_const, ?_, ?_, htop,
    by simp [Y], fun p hp => by rw [htop p hp]; exact le_top⟩
  · intro y hy y' hy' a b ha hb _
    simp only [Y, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hy' ⊢
    nlinarith
  · intro y hy y' hy'
    exact (hy' 1).trans hy

/-- **Proposition 5.C.1(iv)** (MWG, p. 138). The supply correspondence is homogeneous of degree
zero: `y(αp) = y(p)` for `α > 0`. -/
theorem proposition_5_C_1_iv (Y : Set (Fin L → ℝ)) (p : Fin L → ℝ) {α : ℝ} (hα : 0 < α) :
    supply Y (α • p) = supply Y p := by
  ext y
  simp only [supply, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun y' hy' => le_of_mul_le_mul_left (h y' hy') hα⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun y' hy' => mul_le_mul_of_nonneg_left (h y' hy') hα.le⟩

/-- **Proposition 5.C.1(v)** (MWG, p. 138), first part. If `Y` is convex, `y(p)` is convex. -/
theorem proposition_5_C_1_v_convex {Y : Set (Fin L → ℝ)} (hc : Convex ℝ Y) (p : Fin L → ℝ) :
    Convex ℝ (supply Y p) := by
  rintro y ⟨hy, hmax⟩ y' ⟨hy', hmax'⟩ a b ha hb hab
  refine ⟨hc hy hy' ha hb hab, fun z hz => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hmax z hz
  have h2 := hmax' z hz
  calc p ⬝ᵥ z = a * p ⬝ᵥ z + b * p ⬝ᵥ z := by rw [← add_mul, hab, one_mul]
    _ ≤ a * p ⬝ᵥ y + b * p ⬝ᵥ y' :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Proposition 5.C.1(v)** (MWG, p. 138), second part. If `Y` is strictly convex, `y(p)` has
at most one element (for `p ≠ 0`). -/
theorem proposition_5_C_1_v_strict {Y : Set (Fin L → ℝ)} (hsc : StrictConvex ℝ Y)
    {p : Fin L → ℝ} (hp : p ≠ 0) : (supply Y p).Subsingleton := by
  intro y hy y' hy'
  by_contra hne
  have hint := hsc hy.1 hy'.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  set m := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'
  have hnhds : Y ∈ 𝓝 m := mem_interior_iff_mem_nhds.mp hint
  have hg : Continuous fun t : ℝ => m + t • p := by fun_prop
  have hpre := hg.continuousAt (x := 0) (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hin : m + (ε / 2) • p ∈ Y := hball hmem
  have hle := hy.2 _ hin
  have hle' := hy'.2 y hy.1
  have hle'' := hy.2 y' hy'.1
  have hpp : 0 < p ⬝ᵥ p := by
    have h0 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
    exact lt_of_le_of_ne h0 (Ne.symm fun h => hp (dotProduct_self_eq_zero.mp h))
  simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
  nlinarith

/-- **Proposition 5.C.1(vi), Hotelling's lemma** (MWG, p. 138), for closed convex `Y`: if
`y(p̄) = {ȳ}`, then profits are finite near `p̄` and `π` is differentiable at `p̄` with
`∇π(p̄) = ȳ`. Proof: Proposition 3.F.1 (Chapter 3) applied to `-Y`. -/
theorem proposition_5_C_1_vi {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    {p y : Fin L → ℝ} (hy : supply Y p = {y}) :
    (∀ᶠ q in 𝓝 p, BddAbove ((fun y => q ⬝ᵥ y) '' Y)) ∧
      HasFDerivAt (profit Y) (dualityDotCLM y) p := by
  have hmem : -y ∈ supportArgmin (-Y) p := by
    have : y ∈ supply Y p := by rw [hy]; rfl
    rw [supply_eq_neg_supportArgmin] at this
    exact this
  have huniq : ∀ x ∈ supportArgmin (-Y) p, x = -y := by
    intro x hx
    have : -x ∈ supply Y p := by
      rw [supply_eq_neg_supportArgmin, Set.mem_neg, neg_neg]
      exact hx
    rw [hy] at this
    rw [← neg_neg x, show -x = y from this]
  have hcl' : IsClosed (-Y) := hcl.neg
  have hc' : Convex ℝ (-Y) := hc.neg
  obtain ⟨hb, hd⟩ := duality_differentiable_of_unique hcl' hc' hmem huniq
  refine ⟨?_, ?_⟩
  · filter_upwards [hb] with q hq
    exact (bddAbove_iff_bddBelow_neg Y q).mpr hq
  · have : profit Y = fun q => -supportFn (-Y) q := funext fun q => profit_eq_neg_supportFn Y q
    rw [this]
    have h2 := hd.neg
    have heq : -dualityDotCLM (-y) = dualityDotCLM (L := L) y := by
      ext q
      simp [dualityDotCLM_apply]
    rwa [heq] at h2

/-- The nonconvex production set `ℝ²_- ∪ {y : y₁ + y₂ ≤ -1}` (closed, free disposal). -/
def hotellingCounterexampleSet : Set (Fin 2 → ℝ) :=
  {y | y ≤ 0} ∪ {y | y 0 + y 1 ≤ -1}

/-- **Proposition 5.C.1(vi)** needs convexity (correction): `Y = ℝ²_- ∪ {y : y₁ + y₂ ≤ -1}` is
nonempty, closed and has free disposal, `y(1, 1) = {0}`, but `π(1 + δ, 1) = +∞` for every
`δ > 0`, so `π` is not finite near `(1, 1)`, let alone differentiable. -/
theorem proposition_5_C_1_vi_nonconvex_counterexample :
    IsClosed hotellingCounterexampleSet ∧ FreeDisposal hotellingCounterexampleSet ∧
      supply hotellingCounterexampleSet ![1, 1] = {0} ∧
      ∀ δ : ℝ, 0 < δ → profitFn hotellingCounterexampleSet ![1 + δ, 1] = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isClosed_le continuous_id continuous_const).union
      (isClosed_le (by fun_prop) continuous_const)
  · rintro y (hy | hy) y' hy'
    · exact Or.inl (hy'.trans hy)
    · right
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith [hy' 0, hy' 1]
  · ext y
    simp only [supply, hotellingCounterexampleSet, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    constructor
    · rintro ⟨hy, hmax⟩
      have h0 := hmax 0 (Or.inl le_rfl)
      simp only [Pi.zero_apply, add_zero] at h0
      rcases hy with hy | hy
      · funext i
        fin_cases i
        · have h0' : y 0 ≤ 0 := hy 0
          have h1' : y 1 ≤ 0 := hy 1
          simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
          linarith
        · have h0' : y 0 ≤ 0 := hy 0
          have h1' : y 1 ≤ 0 := hy 1
          simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
          linarith
      · linarith
    · rintro rfl
      refine ⟨Or.inl le_rfl, fun y' hy' => ?_⟩
      simp only [Pi.zero_apply, add_zero]
      rcases hy' with hy' | hy'
      · have h0' : y' 0 ≤ 0 := hy' 0
        have h1' : y' 1 ≤ 0 := hy' 1
        linarith
      · linarith
  · intro δ hδ
    apply profitFn_eq_top
    rw [not_bddAbove_iff]
    intro r
    set t := (|r| + 2) / δ with ht
    refine ⟨_, ⟨![t, -1 - t], Or.inr (by simp), rfl⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : δ * t = |r| + 2 := by rw [ht]; field_simp
    nlinarith [le_abs_self r]

/-- **Section 5.C** (MWG, p. 138), the law of supply (5.C.3): `(p - p')·(y - y') ≥ 0` for
`y ∈ y(p)` and `y' ∈ y(p')`, by the revealed preference argument. -/
theorem law_of_supply {Y : Set (Fin L → ℝ)} {p p' y y' : Fin L → ℝ} (hy : y ∈ supply Y p)
    (hy' : y' ∈ supply Y p') : 0 ≤ (p - p') ⬝ᵥ (y - y') := by
  have h1 := hy.2 y' hy'.1
  have h2 := hy'.2 y hy.1
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), semidefiniteness, for any `Y`: if `y(·)` is a
selection from the supply correspondence near `p̄` with derivative `Dy` at `p̄`, then
`Dy(p̄)` is positive semidefinite (the law of supply in differential form). -/
theorem proposition_5_C_1_vii_psd {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    PosSemidefMWG (jacobian D) := by
  intro z
  rw [jacobian_mulVec]
  set γ : ℝ → Fin L → ℝ := fun t => p + t • z with hγ
  have hγd : HasDerivAt γ z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => ys (γ t)) (D z) 0 := by
    rw [← hγ0] at hD
    exact hD.comp_hasDerivAt 0 hγd
  have hg : HasDerivAt (fun t => ∑ l, z l * ys (γ t) l) (∑ l, z l * D z l) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (z l)
  rw [← neg_nonpos]
  apply hasDerivAt_nonpos_of_right_le hg.neg
  have hcont : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually hys, self_mem_nhdsWithin] with t ht htpos
  have hlaw := law_of_supply ht hys.self_of_nhds
  have hsub : γ t - p = t • z := by simp [γ]
  rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
  have : 0 ≤ z ⬝ᵥ ys (γ t) - z ⬝ᵥ ys p := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_pos_of_neg (show (0 : ℝ) < t from htpos) h
    linarith
  simp only [dotProduct] at this
  simp only [Pi.neg_apply, hγ0]
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), `Dy(p̄)p̄ = 0`, for any `Y`: if `y(q) = {ys q}` for
`q` near `p̄` and `ys` has derivative `Dy` at `p̄`, then `Dy(p̄)p̄ = 0` (from (iv)). -/
theorem proposition_5_C_1_vii_euler {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) : D p = 0 := by
  set γ : ℝ → Fin L → ℝ := fun t => p + t • p with hγ
  have hγd : HasDerivAt γ p 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => ys (γ t)) (D p) 0 := by
    have hD' := hD
    rw [← hγ0] at hD'
    exact hD'.comp_hasDerivAt 0 hγd
  have hcont : Tendsto γ (𝓝 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto
  have hconst : (fun t => ys (γ t)) =ᶠ[𝓝 0] fun _ => ys p := by
    have : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := lt_mem_nhds (by norm_num)
    filter_upwards [this, hcont.eventually hys] with t ht hst
    have hpos : 0 < 1 + t := by linarith
    have hγt : γ t = (1 + t) • p := by simp [γ, add_smul]
    have h1 := hys.self_of_nhds
    rw [hγt, proposition_5_C_1_iv Y p hpos, h1] at hst
    rw [hγt]
    have : ys ((1 + t) • p) ∈ ({ys p} : Set (Fin L → ℝ)) := by rw [hst]; rfl
    exact this
  have h0 : HasDerivAt (fun t => ys (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ys p)).congr_of_eventuallyEq hconst
  exact hcomp.unique h0

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), `Dy(p̄) = D²π(p̄)` and symmetry, for closed convex
`Y`: if `y(q) = {ys q}` for `q` near `p̄` and `ys` has derivative `Dy` at `p̄`, then `∇π = ys`
near `p̄`, the Hessian of `π` at `p̄` is the Jacobian of `ys`, and it is symmetric. -/
theorem proposition_5_C_1_vii {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y) (hc : Convex ℝ Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    hessianMatrix (profit Y) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ PosSemidefMWG (jacobian D) ∧ D p = 0 := by
  have hgrad : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q := by
    filter_upwards [hys] with q hq
    exact (proposition_5_C_1_vi hcl hc hq).2
  refine ⟨?_, ?_, ?_, proposition_5_C_1_vii_euler hys hD⟩
  · have heq : (fun q => gradientVec (fderiv ℝ (profit Y) q)) =ᶠ[𝓝 p] ys := by
      filter_upwards [hgrad] with q hq
      rw [hq.fderiv, gradientVec_dualityDotCLM]
    rw [hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]
  · have h1 : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotLin (ys q)) q := by
      filter_upwards [hgrad] with q hq
      rwa [dualityDotLin_apply]
    have h2 : HasFDerivAt (fun q => dualityDotLin (ys q)) (dualityDotLin.comp D) p :=
      dualityDotLin.hasFDerivAt.comp p hD
    intro i j
    have := second_derivative_symmetric_of_eventually h1 h2 (Pi.single j 1) (Pi.single i 1)
    simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
      dotProduct_single, mul_one] at this
    simpa [jacobian] using this
  · exact proposition_5_C_1_vii_psd (hys.mono fun q hq => by rw [hq]; rfl) hD

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Production possibilities and profit maximization

Kreps, Chapter 9, pp. 198–204. The book permits zero-scale contractions and constant
returns. Strictly positive scaling is separately named as an auxiliary convention.
Profit and supply are the attributed local definitions in `Profit`.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Kreps p. 198: every enlargement of a feasible plan is feasible. -/
def IncreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 1 < a → a • z ∈ Z

/-- Auxiliary convention: every strictly positive contraction of a feasible plan is feasible. -/
def PositiveDecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a < 1 → a • z ∈ Z

/-- Auxiliary convention: scaling by any strictly positive number preserves feasibility. -/
def PositiveConstantReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a • z ∈ Z

/-- Kreps p. 198: every contraction, including scale zero, of a feasible plan is feasible. -/
def DecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 ≤ a → a < 1 → a • z ∈ Z

/-- The book's contraction convention agrees with the weak-endpoint MWG convention. -/
theorem decreasingReturns_iff (Z : Set (Fin k → ℝ)) :
    DecreasingReturns Z ↔ NonincreasingReturns Z := by
  constructor
  · intro h z hz a ha ha1
    rcases ha1.eq_or_lt with he | he
    · simpa only [he, one_smul] using hz
    · exact h z hz a ha he
  · intro h z hz a ha ha1
    exact h z hz a ha ha1.le

/-- The strict enlargement convention agrees with the weak enlargement convention. -/
theorem increasingReturns_iff (Z : Set (Fin k → ℝ)) :
    IncreasingReturns Z ↔ NondecreasingReturns Z := by
  constructor
  · intro h z hz a ha
    rcases ha.eq_or_lt with h1 | h1
    · simpa [← h1] using hz
    · exact h z hz a h1
  · intro h z hz a ha
    exact h z hz a ha.le

/-- Constant returns combine the two scale properties, including the scale-one case. -/
theorem positiveConstantReturns_iff (Z : Set (Fin k → ℝ)) :
    PositiveConstantReturns Z ↔ IncreasingReturns Z ∧ PositiveDecreasingReturns Z := by
  constructor
  · intro h
    exact ⟨fun z hz a ha => h z hz a (lt_trans zero_lt_one ha),
      fun z hz a ha _ => h z hz a ha⟩
  · rintro ⟨hi, hd⟩ z hz a ha
    rcases lt_trichotomy a 1 with h | h | h
    · exact hd z hz a ha h
    · simpa [h] using hz
    · exact hi z hz a h

/-- The book's zero-scale constant returns are equivalent to increasing and decreasing returns. -/
theorem constantReturns_iff_book (Z : Set (Fin k → ℝ)) :
    ConstantReturns Z ↔ IncreasingReturns Z ∧ DecreasingReturns Z := by
  rw [constantReturns_iff, increasingReturns_iff, decreasingReturns_iff]
  exact and_comm

/-- Zero-scale feasibility distinguishes constant returns from the positive-scale auxiliary. -/
theorem constantReturns_iff_positive_and_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ConstantReturns Z ↔ PositiveConstantReturns Z ∧ (0 : Fin k → ℝ) ∈ Z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    exact ⟨fun z hz a ha => h z hz a ha.le, by simpa using h z hz 0 le_rfl⟩
  · rintro ⟨h, hzero⟩ z hz a ha
    rcases ha.eq_or_lt with he | he
    · simp only [← he, zero_smul]
      exact hzero
    · exact h z hz a he

/-- Proposition 9.1: strictly positive profit under increasing returns is infinite. -/
theorem proposition_9_1 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    {p : Fin k → ℝ} (hprofit : 0 < profitFn Z p) : profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · exact (not_le_of_gt hprofit h).elim
  · exact h

/-- Corollary 9.2: shutdown and increasing returns imply zero or infinite profit. -/
theorem corollary_9_2 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    (hzero : 0 ∈ Z) (p : Fin k → ℝ) : profitFn Z p = 0 ∨ profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · left
    exact le_antisymm h (by simpa using le_profitFn (p := p) hzero)
  · exact Or.inr h

/-- Proposition 9.3, homogeneity at strictly positive scales, including infinite profit. -/
theorem proposition_9_3_homogeneity (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : profitFn Z (a • p) = (a : EReal) * profitFn Z p :=
  proposition_5_C_1_i Z p ha

/-- The zero-price value is zero for every nonempty production set. -/
theorem profitFn_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    profitFn Z 0 = 0 := by
  apply le_antisymm
  · exact profitFn_le fun _ _ => by simp
  · obtain ⟨z, hz⟩ := hne
    simpa using le_profitFn (p := 0) hz

/-- Proposition 9.3, convexity with the extended-real conventions of p. 202. -/
theorem proposition_9_3_convex (Z : Set (Fin k → ℝ)) (p q : Fin k → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    profitFn Z (a • p + (1 - a) • q) ≤
      (a : EReal) * profitFn Z p + ((1 - a : ℝ) : EReal) * profitFn Z q :=
  proposition_5_C_1_ii Z p q ha ha1

/-- The linear supporting-functional formulation of a profit subgradient, p. 203. -/
def ProfitSubgradient (Z : Set (Fin k → ℝ)) (p z : Fin k → ℝ) : Prop :=
  ((p ⬝ᵥ z : ℝ) : EReal) = profitFn Z p ∧
    ∀ q : Fin k → ℝ, StrictlyPositive q → ((q ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z q

/-- Proposition 9.3, subgradient characterization for a feasible candidate. -/
theorem proposition_9_3_subgradient {Z : Set (Fin k → ℝ)} {p z : Fin k → ℝ}
    (hz : z ∈ Z) : z ∈ supply Z p ↔ ProfitSubgradient Z p z := by
  rw [mem_supply_iff]
  exact ⟨fun h => ⟨h.2, fun _ _ => le_profitFn hz⟩, fun h => ⟨hz, h.1⟩⟩

/-- Proposition 9.4: a convex technology has a convex optimal-netput correspondence. -/
theorem proposition_9_4 {Z : Set (Fin k → ℝ)} (hZ : Convex ℝ Z)
    (p : Fin k → ℝ) : Convex ℝ (supply Z p) :=
  proposition_5_C_1_v_convex hZ p

/-- The precise one-improved-combination assumption of Proposition 9.5. -/
def ImprovedCombination (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → ∃ a : ℝ, ∃ d : Fin k → ℝ,
    0 < a ∧ a < 1 ∧ 0 ≤ d ∧ d ≠ 0 ∧ d + a • z + (1 - a) • w ∈ Z

/-- Strictly positive prices value every nonzero nonnegative vector strictly positively. -/
theorem dot_pos_of_nonneg_ne_zero {p d : Fin k → ℝ} (hp : StrictlyPositive p)
    (hd : 0 ≤ d) (hne : d ≠ 0) : 0 < p ⬝ᵥ d := by
  have hex : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => le_antisymm (h i) (hd i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hd j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩

/-- Proposition 9.5: the book's weak strict-convexity condition implies uniqueness. -/
theorem proposition_9_5 {Z : Set (Fin k → ℝ)} (hZ : ImprovedCombination Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : (supply Z p).Subsingleton := by
  intro z hz w hw
  by_contra hne
  obtain ⟨a, d, ha, ha1, hd, hd0, hmem⟩ := hZ z hz.1 w hw.1 hne
  have heq : p ⬝ᵥ z = p ⬝ᵥ w := le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)
  have hmax := hz.2 _ hmem
  have hpos := dot_pos_of_nonneg_ne_zero hp hd hd0
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmax
  rw [heq] at hmax
  nlinarith

/-- Proposition 9.6: optimal plans are homogeneous of degree zero in prices. -/
theorem proposition_9_6 (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : supply Z (a • p) = supply Z p :=
  proposition_5_C_1_iv Z p ha

/-- Lemma 9.12: the law of supply holds between any two optimal production plans. -/
theorem lemma_9_12 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) : 0 ≤ (p - q) ⬝ᵥ (z - w) :=
  law_of_supply hz hw

/-- Corollary 9.13: an increase in one price weakly increases that good's net output. -/
theorem corollary_9_13 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) (i : Fin k)
    (hother : ∀ j, j ≠ i → p j = q j) (hi : q i < p i) : w i ≤ z i := by
  have hsum : (p - q) ⬝ᵥ (z - w) = (p i - q i) * (z i - w i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp [hother j hji]
    · simp
  have h := lemma_9_12 hz hw
  rw [hsum] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hi)).mp h)

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/SupplySymmetry.lean`.

# Proposition 5.C.1(vii) without convexity (MWG, p. 138)

`Profit` proves Proposition 5.C.1(vii) for closed convex `Y` (via Hotelling's lemma, which
needs convexity, correction 4). Here the symmetry of `Dy(p̄)` is proved for an arbitrary
production set `Y`, under the book's hypothesis that `y(·)` is a function (indeed any selection
from the supply correspondence near `p̄`) differentiable at `p̄`.

The proof does not go through `π`. A selection `y(·)` from the supply correspondence is
*cyclically monotone*: around any closed cycle of prices `p⁰, …, p^N = p⁰`,
`Σ (p^{i+1} - p^i)·y(p^i) ≤ 0` (`supply_cyclic`). Rescaling a cycle around `p̄` and letting the
scale tend to zero, the derivative `D = Dy(p̄)` inherits cyclic monotonicity
(`deriv_cyclic`). Along a long thin rectangle (`n` steps along `a`, one step along `b`) this
gives `b·Da - a·Db ≤ a·Da/n + b·Db`, and rescaling `a`, `b` and letting `n → ∞` gives
`b·Da = a·Db` (`cyclic_symm`).

`Dy(p̄) = D²π(p̄)` also holds: Hotelling's lemma holds at every price where the selection is
continuous (`hotelling_of_continuousAt`, no convexity), so `∇π(p̄) = y(p̄)`; when `y(·)` is
continuous near `p̄` the Hessian of `π` at `p̄` is `Dy(p̄)` (`proposition_5_C_1_vii_general`).
-/

namespace Kreps.CompetitiveFirms

open Kreps.CompetitiveFirms.ClassicalDemand Kreps.CompetitiveFirms.ConsumerChoice Filter Topology

variable {L : ℕ}

/-- A selection from the supply correspondence is cyclically monotone: for prices
`P 0, …, P N` with `P N = P 0`, `Σ_{i<N} (P(i+1) - P i)·y(P i) ≤ 0`. -/
theorem supply_cyclic {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)} {N : ℕ}
    (P : ℕ → Fin L → ℝ) (hP : ∀ i ≤ N, ys (P i) ∈ supply Y (P i)) (hcyc : P N = P 0) :
    ∑ i ∈ Finset.range N, (P (i + 1) - P i) ⬝ᵥ ys (P i) ≤ 0 := by
  have key : ∀ i < N, (P (i + 1) - P i) ⬝ᵥ ys (P i) ≤
      P (i + 1) ⬝ᵥ ys (P (i + 1)) - P i ⬝ᵥ ys (P i) := by
    intro i hi
    have := (hP (i + 1) hi).2 _ (hP i hi.le).1
    rw [sub_dotProduct]
    linarith
  calc _ ≤ ∑ i ∈ Finset.range N, (P (i + 1) ⬝ᵥ ys (P (i + 1)) - P i ⬝ᵥ ys (P i)) :=
        Finset.sum_le_sum fun i hi => key i (Finset.mem_range.mp hi)
    _ = P N ⬝ᵥ ys (P N) - P 0 ⬝ᵥ ys (P 0) :=
        Finset.sum_range_sub (fun i => P i ⬝ᵥ ys (P i)) N
    _ = 0 := by rw [hcyc, sub_self]

/-- The derivative of a supply selection at `p̄` is cyclically monotone: for any cycle
`Q 0, …, Q N = Q 0`, `Σ_{i<N} (Q(i+1) - Q i)·D(Q i) ≤ 0`. -/
theorem deriv_cyclic {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ}
    (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q) {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt ys D p) (N : ℕ) (Q : ℕ → Fin L → ℝ) (hcyc : Q N = Q 0) :
    ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0 := by
  have hline : ∀ v : Fin L → ℝ, HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    intro v
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simp only [id, one_smul] at h
    exact h
  have hlim : ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (ys (p + t • Q i) - ys p)) (𝓝[>] 0)
      (𝓝 (D (Q i))) := by
    intro i
    have hD' := hD
    rw [← show p + (0 : ℝ) • Q i = p by simp] at hD'
    have hc := (hD'.comp_hasDerivAt (0 : ℝ) (hline (Q i))).tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using hc
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range N,
      (Q (i + 1) - Q i) ⬝ᵥ (t⁻¹ • (ys (p + t • Q i) - ys p))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i))) :=
    tendsto_finsetSum _ fun i _ =>
      ((continuous_const.dotProduct continuous_id).tendsto _).comp (hlim i)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (N + 1),
      ys (p + t • Q i) ∈ supply Y (p + t • Q i) := by
    rw [Finset.eventually_all]
    intro i _
    have hc : Tendsto (fun t : ℝ => p + t • Q i) (𝓝[>] 0) (𝓝 p) := by
      have := (hline (Q i)).continuousAt.tendsto
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.eventually hys
  refine le_of_tendsto hsum ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have htpos' : (0 : ℝ) < t := htpos
  have hcyc' := supply_cyclic (Y := Y) (ys := ys) (N := N) (fun i => p + t • Q i)
    (fun i hi => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (by simp [hcyc])
  have hzero : ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ ys p = 0 := by
    simp only [sub_dotProduct]
    rw [Finset.sum_range_sub (fun i => Q i ⬝ᵥ ys p) N, hcyc, sub_self]
  have hterm : ∀ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ (t⁻¹ • (ys (p + t • Q i) - ys p)) =
      t⁻¹ * t⁻¹ * ((p + t • Q (i + 1) - (p + t • Q i)) ⬝ᵥ ys (p + t • Q i)) -
        t⁻¹ * ((Q (i + 1) - Q i) ⬝ᵥ ys p) := by
    intro i _
    have e : p + t • Q (i + 1) - (p + t • Q i) = t • (Q (i + 1) - Q i) := by
      rw [smul_sub]; abel
    rw [e, dotProduct_smul, smul_dotProduct, dotProduct_sub, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hzero, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcyc'

/-- `Σ_{i<n} i = n(n-1)/2` in `ℝ`. -/
theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The thin-rectangle cycle: `n` steps from `0` to `a`, one step to `a + b`, `n` steps back to
`b`, one step back to `0`. -/
noncomputable def thinCycle (n : ℕ) (a b : Fin L → ℝ) (i : ℕ) : Fin L → ℝ :=
  if i ≤ n then ((i : ℝ) / n) • a
  else if i ≤ 2 * n + 1 then (1 - ((i : ℝ) - n - 1) / n) • a + b else 0

/-- Along the thin rectangle, a cyclically monotone linear map satisfies
`b·Da - a·Db ≤ a·Da/n + b·Db`. -/
theorem thinCycle_bound (D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ))
    (hD : ∀ (N : ℕ) (Q : ℕ → Fin L → ℝ), Q N = Q 0 →
      ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0)
    (a b : Fin L → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    b ⬝ᵥ D a - a ⬝ᵥ D b ≤ a ⬝ᵥ D a / n + b ⬝ᵥ D b := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set Q := thinCycle n a b with hQdef
  have hQ0 : Q 0 = 0 := by simp [hQdef, thinCycle]
  have hQN : Q (2 * n + 2) = 0 := by
    simp only [hQdef, thinCycle]
    simp only [show ¬ (2 * n + 2 ≤ n) by omega, show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega,
      ↓reduceIte]
  have h := hD (2 * n + 2) Q (by rw [hQN, hQ0])
  set f := fun i => (Q (i + 1) - Q i) ⬝ᵥ D (Q i) with hf
  -- the four pieces of the cycle
  have h1 : ∀ i ∈ Finset.range n, f i = (i : ℝ) * (a ⬝ᵥ D a / (n * n)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [hf, hQdef, thinCycle]
    simp only [show i + 1 ≤ n by omega, show i ≤ n by omega, ↓reduceIte]
    rw [← sub_smul, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : f n = b ⬝ᵥ D a := by
    simp only [hf, hQdef, thinCycle]
    simp only [le_refl, show ¬ (n + 1 ≤ n) by omega, show n + 1 ≤ 2 * n + 1 by omega,
      ↓reduceIte]
    rw [div_self hn0, one_smul]
    push_cast
    simp
  have h3 : ∀ j ∈ Finset.range n, f (n + 1 + j) =
      -(1 / n) * ((1 - (j : ℝ) / n) * (a ⬝ᵥ D a) + a ⬝ᵥ D b) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [hf, hQdef, thinCycle]
    simp only [show ¬ (n + 1 + j + 1 ≤ n) by omega, show n + 1 + j + 1 ≤ 2 * n + 1 by omega,
      show ¬ (n + 1 + j ≤ n) by omega, show n + 1 + j ≤ 2 * n + 1 by omega, ↓reduceIte]
    have e : (1 - ((↑(n + 1 + j + 1) : ℝ) - n - 1) / n) • a + b -
        ((1 - ((↑(n + 1 + j) : ℝ) - n - 1) / n) • a + b) = (-(1 / n) : ℝ) • a := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [e, map_add, map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have e2 : (1 - ((↑(n + 1 + j) : ℝ) - n - 1) / n) = 1 - (j : ℝ) / n := by
      push_cast; ring
    rw [e2]
  have h4 : f (2 * n + 1) = -(b ⬝ᵥ D b) := by
    simp only [hf, hQdef, thinCycle]
    simp only [show ¬ (2 * n + 1 + 1 ≤ n) by omega, show ¬ (2 * n + 1 + 1 ≤ 2 * n + 1) by omega,
      show ¬ (2 * n + 1 ≤ n) by omega, le_refl, ↓reduceIte]
    have e2 : (1 - ((↑(2 * n + 1) : ℝ) - n - 1) / n) = 0 := by
      push_cast
      field_simp
      ring
    rw [e2, zero_smul, zero_add, zero_sub, neg_dotProduct]
  have hsplit : ∑ i ∈ Finset.range (2 * n + 2), f i =
      (∑ i ∈ Finset.range n, f i) + f n + (∑ j ∈ Finset.range n, f (n + 1 + j)) +
        f (2 * n + 1) := by
    rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add, Finset.sum_range_succ]
    congr 2
    omega
  have hs1 : ∑ i ∈ Finset.range n, f i = (n * (n - 1) / 2) * (a ⬝ᵥ D a / (n * n)) := by
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_range_cast_id]
  have hs3 : ∑ j ∈ Finset.range n, f (n + 1 + j) =
      -(1 / n) * ((n - n * (n - 1) / (2 * n)) * (a ⬝ᵥ D a) + n * (a ⬝ᵥ D b)) := by
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_cast_id]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  have htot : ∑ i ∈ Finset.range (2 * n + 2), f i =
      -(a ⬝ᵥ D a) / n + b ⬝ᵥ D a - a ⬝ᵥ D b - b ⬝ᵥ D b := by
    rw [hsplit, hs1, h2, hs3, h4]
    field_simp
    ring
  have h' : ∑ i ∈ Finset.range (2 * n + 2), f i ≤ 0 := h
  rw [htot] at h'
  have : a ⬝ᵥ D a / n = (a ⬝ᵥ D a) / n := rfl
  rw [neg_div] at h'
  linarith

/-- A cyclically monotone linear map is symmetric: `b·Da = a·Db`. -/
theorem cyclic_symm (D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ))
    (hD : ∀ (N : ℕ) (Q : ℕ → Fin L → ℝ), Q N = Q 0 →
      ∑ i ∈ Finset.range N, (Q (i + 1) - Q i) ⬝ᵥ D (Q i) ≤ 0)
    (a b : Fin L → ℝ) : b ⬝ᵥ D a = a ⬝ᵥ D b := by
  have half : ∀ a b : Fin L → ℝ, b ⬝ᵥ D a - a ⬝ᵥ D b ≤ 0 := by
    intro a b
    set X := b ⬝ᵥ D a - a ⬝ᵥ D b
    set A := a ⬝ᵥ D a
    set B := b ⬝ᵥ D b
    -- rescaled bound: `X ≤ s A / n + B / s` for `s > 0`, `n ≥ 1`
    have hres : ∀ s : ℝ, 0 < s → ∀ n : ℕ, 1 ≤ n → X ≤ s * A / n + B / s := by
      intro s hs n hn
      set μ := Real.sqrt s
      have hμ : 0 < μ := Real.sqrt_pos.mpr hs
      have hμ2 : μ * μ = s := Real.mul_self_sqrt hs.le
      have h := thinCycle_bound D hD (μ • a) (μ⁻¹ • b) hn
      simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
      have e1 : μ * (μ⁻¹ * (b ⬝ᵥ D a)) = b ⬝ᵥ D a := by field_simp
      have e2 : μ⁻¹ * (μ * (a ⬝ᵥ D b)) = a ⬝ᵥ D b := by field_simp
      have e3 : μ * (μ * A) = s * A := by rw [← hμ2]; ring
      have e4 : μ⁻¹ * (μ⁻¹ * B) = B / s := by rw [← hμ2]; field_simp
      rw [e1, e2, e3, e4] at h
      exact h
    by_contra hX
    push Not at hX
    set s := 2 * (|B| + 1) / X with hs
    have hs0 : 0 < s := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * s * |A| / X + 1)
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < n := by
        have : 0 ≤ 2 * s * |A| / X := by positivity
        linarith
      exact_mod_cast this.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h := hres s hs0 n hn1
    have hB : B / s < X / 2 := by
      rw [div_lt_iff₀ hs0, hs]
      field_simp
      nlinarith [le_abs_self B, abs_nonneg B]
    have hA : s * A / n < X / 2 := by
      rw [div_lt_iff₀ hnpos]
      have h1 : s * A ≤ s * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hs0.le
      have h2 : 2 * s * |A| < X * n := by
        have h3 : 2 * s * |A| / X < n := by linarith
        rw [div_lt_iff₀ hX] at h3; linarith
      nlinarith
    linarith
  have h1 := half a b
  have h2 := half b a
  linarith

/-- **Proposition 5.C.1(vii)** (MWG, p. 138), symmetry, for an arbitrary production set `Y`: if
`y(·)` is a selection from the supply correspondence near `p̄` (in particular if `y(·)` is a
function) and is differentiable at `p̄`, then `Dy(p̄)` is symmetric. No closedness, free
disposal or convexity is needed. -/
theorem proposition_5_C_1_vii_symm {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    ∀ i j, jacobian D i j = jacobian D j i := by
  intro i j
  have h := cyclic_symm D (deriv_cyclic hys hD) (Pi.single j 1) (Pi.single i 1)
  simpa [jacobian] using h

/-- `|h·v| ≤ L‖h‖‖v‖` for the sup norm. -/
theorem abs_dotProduct_le_norm (h v : Fin L → ℝ) : |h ⬝ᵥ v| ≤ L * (‖h‖ * ‖v‖) := by
  calc |h ⬝ᵥ v| ≤ ∑ l, |h l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin L, ‖h‖ * ‖v‖ := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm h l) (norm_le_pi_norm v l) (abs_nonneg _)
          (norm_nonneg _)
    _ = L * (‖h‖ * ‖v‖) := by simp

/-- **Hotelling's lemma** (Proposition 5.C.1(vi), MWG, p. 138) without convexity, at a price
where a supply selection is continuous: if `y(q) ∈ y(q)` for `q` near `p̄` and `y(·)` is
continuous at `p̄`, then `π` is differentiable at `p̄` with `∇π(p̄) = y(p̄)`. -/
theorem hotelling_of_continuousAt {Y : Set (Fin L → ℝ)} {ys : (Fin L → ℝ) → (Fin L → ℝ)}
    {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q) (hc : ContinuousAt ys p) :
    HasFDerivAt (profit Y) (dualityDotCLM (ys p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  have hp := hys.self_of_nhds
  have hshift : Tendsto (fun h : Fin L → ℝ => p + h) (𝓝 0) (𝓝 p) := by
    have := (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : Fin L → ℝ)))
    simpa using this
  have hcl : ∀ᶠ h in 𝓝 (0 : Fin L → ℝ), ‖ys (p + h) - ys p‖ ≤ c / (L + 1) := by
    have := (hc.tendsto.comp hshift)
    have hball := Metric.tendsto_nhds.mp this (c / (L + 1)) (by positivity)
    filter_upwards [hball] with h hh
    rw [dist_eq_norm] at hh
    exact hh.le
  filter_upwards [hshift.eventually hys, hcl] with h hh hcl'
  rw [profit_eq_of_mem_supply hh, profit_eq_of_mem_supply hp, dualityDotCLM_apply]
  have hup := hh.2 _ hp.1
  have hlow := hp.2 _ hh.1
  have hb := abs_dotProduct_le_norm h (ys (p + h) - ys p)
  rw [Real.norm_eq_abs, abs_le]
  have hL : (L : ℝ) * (‖h‖ * ‖ys (p + h) - ys p‖) ≤ c * ‖h‖ := by
    have h1 : ‖h‖ * ‖ys (p + h) - ys p‖ ≤ ‖h‖ * (c / (L + 1)) :=
      mul_le_mul_of_nonneg_left hcl' (norm_nonneg h)
    have h2 : (L : ℝ) * (‖h‖ * (c / (L + 1))) ≤ c * ‖h‖ := by
      rw [show (L : ℝ) * (‖h‖ * (c / (L + 1))) = (L / (L + 1)) * (c * ‖h‖) by ring]
      have : (L : ℝ) / (L + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_left (by positivity) this
    calc _ ≤ (L : ℝ) * (‖h‖ * (c / (L + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h2
  rw [abs_le] at hb
  simp only [add_dotProduct, dotProduct_sub, dotProduct_comm (ys p) h] at hup hlow hb ⊢
  constructor <;> nlinarith [norm_nonneg h]

/-- If `Y` is closed and the supply correspondence is single-valued, `y(q) = {ys q}`, for `q`
near `p̄`, then `ys` is continuous near `p̄`. Proof: `π` is convex and finite near `p̄`, hence
locally Lipschitz (Mathlib), which bounds `ys` locally; a limit point of `ys(q_n)` along
`q_n → q` lies in `Y` (closed) and maximizes profit at `q`, so it is `ys q`. -/
theorem supply_continuousAt_of_single {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ}
    (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q}) : ∀ᶠ q in 𝓝 p, ContinuousAt ys q := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp hys
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p hpU
  set C := Metric.ball p r with hC
  have hmem : ∀ q ∈ C, ys q ∈ supply Y q := fun q hq => by rw [hU q (hball hq)]; rfl
  have hprof : ∀ q ∈ C, profit Y q = q ⬝ᵥ ys q := fun q hq => profit_eq_of_mem_supply (hmem q hq)
  have hconv : ConvexOn ℝ C (profit Y) := by
    refine ⟨convex_ball p r, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : a • x + b • y ∈ C := convex_ball p r hx hy ha hb hab
    rw [hprof _ hz, hprof x hx, hprof y hy, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 := (hmem x hx).2 _ (hmem _ hz).1
    have h2 := (hmem y hy).2 _ (hmem _ hz).1
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hlip := hconv.locallyLipschitzOn Metric.isOpen_ball
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with q hq
  -- local bound on `ys`
  obtain ⟨K, t, ht, hK⟩ := hlip hq
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hq)] at ht
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht
    (Metric.isOpen_ball.mem_nhds hq))
  have hbound : ∀ q' ∈ Metric.ball q (δ / 2), ‖ys q'‖ ≤ K := by
    intro q' hq'
    have hq'C : q' ∈ C := (hδt (Metric.ball_subset_ball (by linarith) hq')).2
    refine (pi_norm_le_iff_of_nonneg K.coe_nonneg).mpr fun i => ?_
    have hdir : ∀ c : ℝ, |c| ≤ δ / 4 → c * ys q' i ≤ K * |c| := by
      intro c hc
      set h : Fin L → ℝ := Pi.single i c with hh
      have hnh : ‖h‖ = |c| := by rw [hh, Pi.norm_single, Real.norm_eq_abs]
      have hin : q' + h ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hq' ⊢
        calc ‖q' + h - q‖ ≤ ‖q' - q‖ + ‖h‖ := by
              rw [show q' + h - q = (q' - q) + h by abel]; exact norm_add_le _ _
          _ < δ := by rw [hnh]; linarith
      have hin' := hδt hin
      have hq'in := hδt (Metric.ball_subset_ball (by linarith) hq')
      have hle := (hmem _ hin'.2).2 _ (hmem q' hq'C).1
      have hl := hK.dist_le_mul _ hin'.1 _ hq'in.1
      rw [hprof _ hin'.2, hprof _ hq'C, Real.dist_eq, dist_eq_norm,
        show q' + h - q' = h by abel, hnh] at hl
      have : (q' + h) ⬝ᵥ ys q' = q' ⬝ᵥ ys q' + c * ys q' i := by
        rw [add_dotProduct, hh, single_dotProduct]
      rw [abs_le] at hl
      linarith [hl.2]
    have hpos := hdir (δ / 4) (by rw [abs_of_pos (by positivity)])
    have hneg := hdir (-(δ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rw [abs_of_pos (by positivity)] at hpos
    rw [abs_neg, abs_of_pos (by positivity)] at hneg
    have hδ4 : 0 < δ / 4 := by positivity
    have u1 : ys q' i ≤ K := (mul_le_mul_iff_of_pos_left hδ4).mp (by linarith)
    have u2 : -ys q' i ≤ K := (mul_le_mul_iff_of_pos_left hδ4).mp (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- sequential continuity
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u hu
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set v := u ∘ ns with hv
  have hvt : Tendsto v atTop (𝓝 q) := hu.comp hns
  have hevC : ∀ᶠ n in atTop, v n ∈ Metric.ball q (δ / 2) ∧ v n ∈ C :=
    hvt.eventually_mem (Filter.inter_mem (Metric.ball_mem_nhds q (by linarith : (0 : ℝ) < δ / 2))
      (Metric.isOpen_ball.mem_nhds hq))
  have hfreq : ∃ᶠ n in atTop, ys (v n) ∈ Metric.closedBall (0 : Fin L → ℝ) K :=
    (hevC.mono fun n hn => by
      rw [mem_closedBall_zero_iff]; exact hbound _ hn.1).frequently
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
    Metric.isBounded_closedBall hfreq
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 q) := hvt.comp hφ.tendsto_atTop
  have hevφ : ∀ᶠ n in atTop, v (φ n) ∈ C := (hφ.tendsto_atTop.eventually hevC).mono
    fun n hn => hn.2
  have haY : a ∈ Y := hcl.mem_of_tendsto hlim (hevφ.mono fun n hn => (hmem _ hn).1)
  have hdotlim : ∀ (x : ℕ → Fin L → ℝ) (y : ℕ → Fin L → ℝ) (x₀ y₀ : Fin L → ℝ),
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n => x n ⬝ᵥ y n) atTop (𝓝 (x₀ ⬝ᵥ y₀)) := by
    intro x y x₀ y₀ hx hy
    exact ((continuous_fst.dotProduct continuous_snd).tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)
  have hsup : a ∈ supply Y q := by
    refine ⟨haY, fun y hy => ?_⟩
    refine le_of_tendsto_of_tendsto (hdotlim _ _ _ _ hvφ tendsto_const_nhds)
      (hdotlim _ _ _ _ hvφ hlim) ?_
    filter_upwards [hevφ] with n hn
    exact (hmem _ hn).2 y hy
  have hqU : supply Y q = {ys q} := hU q (hball hq)
  rw [hqU, Set.mem_singleton_iff] at hsup
  rw [← hsup]
  exact ⟨φ, hlim⟩

/-- **Proposition 5.C.1(vii)** (MWG, p. 138) for a closed, not necessarily convex, production set
`Y`: if `y(·)` is a function near `p̄` (`y(q) = {ys q}`) differentiable at `p̄`, then `∇π = ys`
near `p̄` (`ys` is continuous there, `supply_continuousAt_of_single`, and Hotelling's lemma holds,
`hotelling_of_continuousAt`), `D²π(p̄) = Dy(p̄)`, and this matrix is symmetric and positive
semidefinite with `Dy(p̄)p̄ = 0`. Free disposal is not needed; symmetry and semidefiniteness need
neither closedness nor single-valuedness (`proposition_5_C_1_vii_symm`,
`proposition_5_C_1_vii_psd`). -/
theorem proposition_5_C_1_vii_general {Y : Set (Fin L → ℝ)} (hcl : IsClosed Y)
    {ys : (Fin L → ℝ) → (Fin L → ℝ)} {p : Fin L → ℝ} (hys : ∀ᶠ q in 𝓝 p, supply Y q = {ys q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt ys D p) :
    (∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q) ∧
      hessianMatrix (profit Y) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ PosSemidefMWG (jacobian D) ∧ D p = 0 := by
  have hcont := supply_continuousAt_of_single hcl hys
  have hsel : ∀ᶠ q in 𝓝 p, ys q ∈ supply Y q := hys.mono fun q hq => by rw [hq]; rfl
  have hgrad : ∀ᶠ q in 𝓝 p, HasFDerivAt (profit Y) (dualityDotCLM (ys q)) q := by
    filter_upwards [hsel.eventually_nhds, hcont] with q hq hcq
    exact hotelling_of_continuousAt hq hcq
  refine ⟨hgrad, ?_, proposition_5_C_1_vii_symm hsel hD, proposition_5_C_1_vii_psd hsel hD,
    proposition_5_C_1_vii_euler hys hD⟩
  have heq : (fun q => gradientVec (fderiv ℝ (profit Y) q)) =ᶠ[𝓝 p] ys := by
    filter_upwards [hgrad] with q hq
    rw [hq.fderiv, gradientVec_dualityDotCLM]
  rw [hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]

/-- A nonconvex production set: the decreasing-returns technology `{y₁ ≤ 0, y₂ ≤ √(-y₁)}`
together with the isolated plan `(-4, 5/2)`. -/
def ssY : Set (Fin 2 → ℝ) :=
  {y | y 0 ≤ 0 ∧ y 1 ≤ Real.sqrt (-y 0)} ∪ {![-4, 5 / 2]}

/-- The supply function `y(p) = (-(p₂/2p₁)², p₂/2p₁)` of `ssY` near `p̄ = (1, 1)`. -/
noncomputable def ssSupply (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(p 1 / (2 * p 0)) ^ 2, p 1 / (2 * p 0)]

/-- For `0 < q₂ < 2q₁`, `ssSupply q` maximizes profit on `ssY` at `q`. -/
theorem ssSupply_mem_supply {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : 0 < q 1) (h2 : q 1 < 2 * q 0) :
    ssSupply q ∈ supply ssY q := by
  have hdot : ∀ y : Fin 2 → ℝ, q ⬝ᵥ y = q 0 * y 0 + q 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  have hval : q ⬝ᵥ ssSupply q = q 1 ^ 2 / (4 * q 0) := by
    rw [hdot]
    simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  refine ⟨Or.inl ⟨?_, ?_⟩, fun y hy => ?_⟩
  · simp only [ssSupply, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (q 1 / (2 * q 0))]
  · simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
    rw [Real.sqrt_sq (by positivity)]
  · rw [hval, hdot]
    rcases hy with ⟨hy0, hy1⟩ | hy
    · set x := Real.sqrt (-y 0) with hx
      have hx2 : x ^ 2 = -y 0 := Real.sq_sqrt (by linarith)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      rw [le_div_iff₀ (by positivity)]
      have h3 : q 1 * y 1 ≤ q 1 * x := mul_le_mul_of_nonneg_left hy1 h1.le
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * q 0)
      have hy0' : y 0 = -x ^ 2 := by linarith
      rw [hy0']
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * q 0 - q 1)
        (by linarith : (0 : ℝ) < 8 * q 0 - q 1)]

/-- **Proposition 5.C.1(vii)** (MWG, p. 138): the hypotheses of `proposition_5_C_1_vii_symm`
hold for the nonconvex production set `ssY`: `ssY` is not convex, `y(p) = ssSupply p` is
profit maximizing for `p` near `(1, 1)` and is differentiable at `(1, 1)`; so `Dy(1, 1)` is
symmetric. -/
theorem proposition_5_C_1_vii_symm_instance :
    ¬ Convex ℝ ssY ∧ (∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), ssSupply q ∈ supply ssY q) ∧
      DifferentiableAt ℝ ssSupply ![1, 1] ∧
      ∀ i j, jacobian (fderiv ℝ ssSupply ![1, 1]) i j =
        jacobian (fderiv ℝ ssSupply ![1, 1]) j i := by
  have hsel : ∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), ssSupply q ∈ supply ssY q := by
    have hopen : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * q 0} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0))))
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    exact ssSupply_mem_supply hq.1 hq.2.1 hq.2.2
  have hdiff : DifferentiableAt ℝ ssSupply ![1, 1] := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun p : Fin 2 → ℝ => -(p 1 / (2 * p 0)) ^ 2) _
      fun_prop (disch := simp)
    · change DifferentiableAt ℝ (fun p : Fin 2 → ℝ => p 1 / (2 * p 0)) _
      fun_prop (disch := simp)
  refine ⟨fun hc => ?_, hsel, hdiff,
    proposition_5_C_1_vii_symm hsel hdiff.hasFDerivAt⟩
  have ha : (![-4, 5 / 2] : Fin 2 → ℝ) ∈ ssY := Or.inr rfl
  have hb : (![-25 / 4, 5 / 2] : Fin 2 → ℝ) ∈ ssY := by
    refine Or.inl ⟨by simp; norm_num, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(-25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmid := hc ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨_, h⟩ | h
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have hlt : Real.sqrt (-(1 / 2 * -4 + 1 / 2 * (-25 / 4))) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have := congrFun (Set.mem_singleton_iff.mp h) 0
    simp at this
    norm_num at this

/-- For `0 < q₂ < 2q₁` the supply of `ssY` is single-valued: `y(q) = {ssSupply q}`. -/
theorem ss_supply_eq {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : 0 < q 1) (h2 : q 1 < 2 * q 0) :
    supply ssY q = {ssSupply q} := by
  have hm := ssSupply_mem_supply h0 h1 h2
  ext y
  refine ⟨fun hy => ?_, fun hy => by rw [Set.mem_singleton_iff.mp hy]; exact hm⟩
  have hge := hy.2 _ hm.1
  have hdot : ∀ y : Fin 2 → ℝ, q ⬝ᵥ y = q 0 * y 0 + q 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  have hval : q ⬝ᵥ ssSupply q = q 1 ^ 2 / (4 * q 0) := by
    rw [hdot]
    simp only [ssSupply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [hval, hdot, div_le_iff₀ (by positivity)] at hge
  rw [Set.mem_singleton_iff]
  rcases hy.1 with ⟨hy0, hy1⟩ | hpt
  · set x := Real.sqrt (-y 0) with hx
    have hx2 : x ^ 2 = -y 0 := Real.sq_sqrt (by linarith)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have h3 : q 1 * y 1 ≤ q 1 * x := mul_le_mul_of_nonneg_left hy1 h1.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * q 0)
    have hy0' : y 0 = -x ^ 2 := by linarith
    rw [hy0'] at hge
    have hA : (2 * q 0 * x - q 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    have hxr : x = q 1 / (2 * q 0) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hA
      field_simp
      linarith
    have hB : 4 * q 0 * (q 1 * y 1) = 4 * q 0 * (q 1 * x) := by
      nlinarith [sq_nonneg (2 * q 0 * x - q 1)]
    have hy1x : y 1 = x := by
      have h40 : (4 * q 0 * q 1) ≠ 0 := by positivity
      have : 4 * q 0 * q 1 * y 1 = 4 * q 0 * q 1 * x := by linarith
      exact mul_left_cancel₀ h40 this
    funext i
    fin_cases i
    · simp only [ssSupply, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hy0', hxr]
    · simp only [ssSupply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hy1x, hxr]
  · rw [Set.mem_singleton_iff] at hpt
    subst hpt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hge
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * q 0 - q 1)
      (by linarith : (0 : ℝ) < 8 * q 0 - q 1)]

/-- **Proposition 5.C.1(vii)** (MWG, p. 138): the hypotheses of `proposition_5_C_1_vii_general`
hold for the closed nonconvex production set `ssY` at `p̄ = (1, 1)`, so `D²π(1, 1) = Dy(1, 1)`,
symmetric. -/
theorem proposition_5_C_1_vii_general_instance :
    IsClosed ssY ∧ (∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), supply ssY q = {ssSupply q}) ∧
      hessianMatrix (profit ssY) ![1, 1] = jacobian (fderiv ℝ ssSupply ![1, 1]) ∧
      ∀ i j, jacobian (fderiv ℝ ssSupply ![1, 1]) i j =
        jacobian (fderiv ℝ ssSupply ![1, 1]) j i := by
  have hcl : IsClosed ssY := by
    refine IsClosed.union ?_ isClosed_singleton
    exact (isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le (continuous_apply 1) (Real.continuous_sqrt.comp (continuous_apply 0).neg))
  have hopen : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * q 0} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0))))
  have hys : ∀ᶠ q in 𝓝 (![1, 1] : Fin 2 → ℝ), supply ssY q = {ssSupply q} := by
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    exact ss_supply_eq hq.1 hq.2.1 hq.2.2
  have hdiff := proposition_5_C_1_vii_symm_instance.2.2.1
  have h := proposition_5_C_1_vii_general hcl hys hdiff.hasFDerivAt
  exact ⟨hcl, hys, h.2.1, h.2.2.1⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The recession condition and finite profits

Kreps, pp. 199 and 204–207. Normalized limits of divergent feasible sequences lie in
the nonpositive orthant exactly when profit is finite at every strictly positive price.
The definition quantifies over convergent normalized sequences; subsequences give the
book's equivalent accumulation-point formulation.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- The normalized production plan used in the recession-cone condition. -/
noncomputable def normalizedPlan (z : Fin k → ℝ) : Fin k → ℝ := ‖z‖⁻¹ • z

/-- Kreps's recession-cone condition, expressed using all convergent subsequences. -/
def RecessionProperty (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ (z : ℕ → Fin k → ℝ) (v : Fin k → ℝ), (∀ n, z n ∈ Z) →
    Tendsto (fun n => ‖z n‖) atTop atTop →
    Tendsto (fun n => normalizedPlan (z n)) atTop (𝓝 v) → v ≤ 0

/-- Finiteness of profit at every strictly positive price. -/
def FinitePositiveProfit (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ p : Fin k → ℝ, StrictlyPositive p → BddAbove ((fun z => p ⬝ᵥ z) '' Z)

/-- Positive linear tests characterize the nonpositive orthant. -/
theorem nonpos_of_positive_tests {v : Fin k → ℝ}
    (h : ∀ p : Fin k → ℝ, StrictlyPositive p → p ⬝ᵥ v ≤ 0) : v ≤ 0 := by
  intro i
  by_contra hv
  have hi : 0 < v i := lt_of_not_ge hv
  let t : ℝ := (|((1 : Fin k → ℝ) ⬝ᵥ v)| + 1) / v i
  have ht : 0 < t := div_pos (by positivity) hi
  have hp : StrictlyPositive ((1 : Fin k → ℝ) + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hb := h _ hp
  rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hb
  have htval : t * v i = |((1 : Fin k → ℝ) ⬝ᵥ v)| + 1 := by
    exact div_mul_cancel₀ _ hi.ne'
  rw [htval] at hb
  linarith [neg_abs_le ((1 : Fin k → ℝ) ⬝ᵥ v)]

/-- Finite profits imply the recession condition, without requiring closedness. -/
theorem recession_of_finitePositiveProfit {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) : RecessionProperty Z := by
  intro z v hz hn hv
  apply nonpos_of_positive_tests
  intro p hp
  obtain ⟨M, hM⟩ := hfin p hp
  have hinv : Tendsto (fun n => ‖z n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hdot : Tendsto (fun n => p ⬝ᵥ normalizedPlan (z n)) atTop (𝓝 (p ⬝ᵥ v)) :=
    (by fun_prop : Continuous fun x => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hbound : ∀ n, p ⬝ᵥ normalizedPlan (z n) ≤ ‖z n‖⁻¹ * M := by
    intro n
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨z n, hz n, rfl⟩) (inv_nonneg.mpr (norm_nonneg _))
  have := le_of_tendsto_of_tendsto hdot (hinv.mul_const M) (Eventually.of_forall hbound)
  simpa using this

/-- Every nonzero production plan normalizes to the unit sphere. -/
theorem norm_normalizedPlan {z : Fin k → ℝ} (hz : z ≠ 0) : ‖normalizedPlan z‖ = 1 := by
  rw [normalizedPlan, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- The recession condition rules out unbounded profit at every positive price. -/
theorem finitePositiveProfit_of_recession {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) : FinitePositiveProfit Z := by
  intro p hp
  by_contra hb
  rw [not_bddAbove_iff] at hb
  have hex : ∀ n : ℕ, ∃ z ∈ Z, 0 < p ⬝ᵥ z ∧ (n : ℝ) + 1 < ‖z‖ := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hbig⟩ := hb (((n : ℝ) + 1) * (k * ‖p‖ + 1))
    have hbnd := duality_abs_dotProduct_le p z
    have hcoef : 0 ≤ (k : ℝ) * ‖p‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hprofit : 0 < p ⬝ᵥ z := by nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    refine ⟨z, hz, hprofit, ?_⟩
    rw [abs_of_pos hprofit] at hbnd
    nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  choose z hz hprof hnorm using hex
  have hz0 : ∀ n, z n ≠ 0 := by
    intro n h
    have := hnorm n
    simp only [h, norm_zero] at this
    linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hball : ∀ n, normalizedPlan (z n) ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, norm_normalizedPlan (hz0 n)]
  obtain ⟨v, _, s, hs, hv⟩ := (isCompact_closedBall (0 : Fin k → ℝ) 1).tendsto_subseq hball
  have hn : Tendsto (fun n => ‖z n‖) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact le_of_lt (by linarith [hnorm n])
  have hv0 : v ≤ 0 := hrec (fun n => z (s n)) v (fun n => hz (s n))
    (hn.comp hs.tendsto_atTop) hv
  have hnormv : ‖v‖ = 1 := by
    have heq : (fun n => ‖normalizedPlan (z (s n))‖) = fun _ => (1 : ℝ) :=
      funext fun n => norm_normalizedPlan (hz0 (s n))
    have ht := hv.norm
    change Tendsto (fun n => ‖normalizedPlan (z (s n))‖) atTop (𝓝 ‖v‖) at ht
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvne : v ≠ 0 := by intro h; simp [h] at hnormv
  have hneg : p ⬝ᵥ v < 0 := by
    have h := dot_pos_of_nonneg_ne_zero hp (neg_nonneg.mpr hv0) (neg_ne_zero.mpr hvne)
    rw [dotProduct_neg] at h
    linarith
  have hdot := (by fun_prop : Continuous fun x : Fin k → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hnonneg : 0 ≤ p ⬝ᵥ v := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (Eventually.of_forall fun n => by
    change 0 ≤ p ⬝ᵥ normalizedPlan (z (s n))
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hprof _).le)
  exact (not_lt_of_ge hnonneg) hneg

/-- The recession property is equivalent to finiteness of every positive-price profit. -/
theorem recession_iff_finitePositiveProfit (Z : Set (Fin k → ℝ)) :
    RecessionProperty Z ↔ FinitePositiveProfit Z :=
  ⟨finitePositiveProfit_of_recession, recession_of_finitePositiveProfit⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Observed production choices

Kreps, Propositions 9.10–9.11, pp. 207–210, and Problem 9.6, pp. 230–231.
The rationalization criterion works for any index type, and finite data admit a closed
convex free-disposal rationalizer.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice
open scoped Pointwise

variable {k : ℕ} {I : Type*}

/-- The observed plans maximize profits at their respective observed prices. -/
def RationalizesProduction (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) : Prop :=
  ∀ i, z i ∈ supply Z (p i)

/-- The inequalities (9.1), preserving ties in observed production choices. -/
def ProductionInequalities (p z : I → Fin k → ℝ) : Prop :=
  ∀ i j, p i ⬝ᵥ z j ≤ p i ⬝ᵥ z i

/-- The upper identified technology in (9.2). -/
def ProductionUpperSet (p z : I → Fin k → ℝ) : Set (Fin k → ℝ) :=
  {w | ∀ i, p i ⬝ᵥ w ≤ p i ⬝ᵥ z i}

/-- Proposition 9.10: exact lower and upper set bounds on every rationalizing technology. -/
theorem proposition_9_10_bounds (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) :
    RationalizesProduction Z p z ↔ Set.range z ⊆ Z ∧ Z ⊆ ProductionUpperSet p z := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨i, rfl⟩; exact (h i).1,
      fun w hw i => (h i).2 w hw⟩
  · rintro ⟨hl, hu⟩ i
    exact ⟨hl ⟨i, rfl⟩, fun w hw => hu hw i⟩

/-- Proposition 9.10: the observed profit inequalities characterize rationalizability. -/
theorem proposition_9_10 (p z : I → Fin k → ℝ) :
    (∃ Z, RationalizesProduction Z p z) ↔ ProductionInequalities p z := by
  constructor
  · rintro ⟨Z, hZ⟩ i j
    exact (hZ i).2 (z j) (hZ j).1
  · intro h
    refine ⟨Set.range z, fun i => ⟨⟨i, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    exact h i j

/-- Definition 9.15: the free-disposal convex hull. -/
def FreeDisposalHull (Z : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {z | ∃ w ∈ convexHull ℝ Z, z ≤ w}

/-- The original production set is contained in its free-disposal convex hull. -/
theorem subset_freeDisposalHull (Z : Set (Fin k → ℝ)) : Z ⊆ FreeDisposalHull Z :=
  fun z hz => ⟨z, subset_convexHull ℝ Z hz, le_rfl⟩

/-- A free-disposal convex hull satisfies free disposal. -/
theorem freeDisposal_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    FreeDisposal (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' hz'
  exact ⟨w, hw, hz'.trans hzw⟩

/-- A free-disposal convex hull is convex. -/
theorem convex_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    Convex ℝ (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' ⟨w', hw', hz'w'⟩ a b ha hb hab
  refine ⟨a • w + b • w', convex_convexHull ℝ Z hw hw' ha hb hab, ?_⟩
  intro j
  exact add_le_add (mul_le_mul_of_nonneg_left (hzw j) ha)
    (mul_le_mul_of_nonneg_left (hz'w' j) hb)

/-- The hull is the smallest convex free-disposal set containing its argument. -/
theorem freeDisposalHull_min {Z W : Set (Fin k → ℝ)} (hsub : Z ⊆ W)
    (hc : Convex ℝ W) (hfd : FreeDisposal W) : FreeDisposalHull Z ⊆ W := by
  rintro z ⟨w, hw, hzw⟩
  exact hfd w (convexHull_min hsub hc hw) z hzw

/-- The hull is the sum of the ordinary convex hull and the negative orthant. -/
theorem freeDisposalHull_eq_add (Z : Set (Fin k → ℝ)) :
    FreeDisposalHull Z = convexHull ℝ Z + Set.Iic 0 := by
  ext z
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, z - w, sub_nonpos.mpr hzw, by abel⟩
  · rintro ⟨w, hw, d, hd, rfl⟩
    exact ⟨w, hw, add_le_of_nonpos_right hd⟩

/-- A finite data set has a closed free-disposal convex hull. -/
theorem isClosed_freeDisposalHull {Z : Set (Fin k → ℝ)} (hZ : Z.Finite) :
    IsClosed (FreeDisposalHull Z) := by
  rw [freeDisposalHull_eq_add]
  exact isClosed_Iic.add_left_of_isCompact (hZ.isCompact_convexHull ℝ)

/-- Nonnegative prices preserve upper profit bounds when taking the hull. -/
theorem profit_bound_freeDisposalHull {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : 0 ≤ p) {c : ℝ} (hc : ∀ z ∈ Z, p ⬝ᵥ z ≤ c) :
    ∀ z ∈ FreeDisposalHull Z, p ⬝ᵥ z ≤ c := by
  have hconv : Convex ℝ {z : Fin k → ℝ | p ⬝ᵥ z ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
    calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hbound := convexHull_min (show Z ⊆ {z | p ⬝ᵥ z ≤ c} from hc) hconv
  rintro z ⟨w, hw, hzw⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i)).trans
    (hbound hw)

/-- Proposition 9.11: the explicitly constructed hull rationalizes consistent data. -/
theorem proposition_9_11_rationalizes (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z := by
  intro i
  refine ⟨subset_freeDisposalHull _ ⟨i, rfl⟩, ?_⟩
  apply profit_bound_freeDisposalHull (hp i)
  rintro _ ⟨j, rfl⟩
  exact hdata i j

/-- Proposition 9.11: finite consistent data have a closed convex free-disposal rationalizer. -/
theorem proposition_9_11 [Finite I] (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z ∧
      IsClosed (FreeDisposalHull (Set.range z)) ∧
      Convex ℝ (FreeDisposalHull (Set.range z)) ∧
      FreeDisposal (FreeDisposalHull (Set.range z)) :=
  ⟨proposition_9_11_rationalizes p z hp hdata,
    isClosed_freeDisposalHull (Set.finite_range z), convex_freeDisposalHull _,
    freeDisposal_freeDisposalHull _⟩

/-- Proposition 9.11: the constructed hull is contained in every convex disposal rationalizer. -/
theorem proposition_9_11_minimal {Z : Set (Fin k → ℝ)} {p z : I → Fin k → ℝ}
    (hr : RationalizesProduction Z p z) (hc : Convex ℝ Z) (hfd : FreeDisposal Z) :
    FreeDisposalHull (Set.range z) ⊆ Z :=
  freeDisposalHull_min ((proposition_9_10_bounds Z p z).mp hr).1 hc hfd

/-- Problem 9.6: expanding technologies are characterized by comparisons with earlier plans. -/
theorem problem_9_6 {T : Type*} [Preorder T] (p z : T → Fin k → ℝ) :
    (∃ Z : T → Set (Fin k → ℝ), Monotone Z ∧ ∀ t, z t ∈ supply (Z t) (p t)) ↔
      ∀ t s, s ≤ t → p t ⬝ᵥ z s ≤ p t ⬝ᵥ z t := by
  constructor
  · rintro ⟨Z, hmono, hopt⟩ t s hst
    exact (hopt t).2 (z s) (hmono hst (hopt s).1)
  · intro h
    refine ⟨fun t => z '' Set.Iic t, ?_, ?_⟩
    · intro t u htu
      exact Set.image_mono (Set.Iic_subset_Iic.mpr htu)
    · intro t
      refine ⟨⟨t, le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨s, hst, rfl⟩
      exact h t s hst

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of optimal production plans

Kreps, Proposition 9.7 and the compact-generator construction of pp. 206–209.
Local finiteness of profits supplies compact upper sections even for unbounded technologies.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Local finiteness of profit bounds every upper profit section coordinatewise. -/
theorem bounded_profit_upper_section {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    ∃ R : ℝ, ∀ z ∈ Z, L ≤ p ⬝ᵥ z → ∀ i, |z i| ≤ R := by
  have hn : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' (-Z)) :=
    hb.mono fun q hq => (bddAbove_iff_bddBelow_neg Z q).mp hq
  obtain ⟨R, hR⟩ := supportFn_bounded_sublevel hn (-L)
  refine ⟨R, fun z hz hL i => ?_⟩
  have hz' : -z ∈ -Z := by simpa only [Set.mem_neg, neg_neg] using hz
  have hL' : p ⬝ᵥ (-z) ≤ -L := by rw [dotProduct_neg]; exact neg_le_neg hL
  simpa only [Pi.neg_apply, abs_neg] using hR (-z) hz' hL' i

/-- Upper profit sections of a closed technology are compact wherever profit is locally finite. -/
theorem compact_profit_upper_section {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    IsCompact (Z ∩ {z | L ≤ p ⬝ᵥ z}) := by
  obtain ⟨R, hR⟩ := bounded_profit_upper_section hb L
  apply (isCompact_closedBall (0 : Fin k → ℝ) (max R 0)).of_isClosed_subset
  · exact hcl.inter (isClosed_le continuous_const (by fun_prop))
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    rw [Real.norm_eq_abs]
    exact (hR z hz.1 hz.2 i).trans (le_max_left R 0)

/-- A nonempty closed technology attains profit whenever profit is finite in a neighborhood. -/
theorem supply_nonempty_of_locally_finite {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) : (supply Z p).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hK := compact_profit_upper_section hcl hb (p ⬝ᵥ z₀)
  have hn : (Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}).Nonempty :=
    ⟨z₀, hz₀, by change p ⬝ᵥ z₀ ≤ p ⬝ᵥ z₀; exact le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hn
    (by fun_prop : Continuous fun z => p ⬝ᵥ z).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  by_cases h : p ⬝ᵥ z₀ ≤ p ⬝ᵥ y
  · exact hmax ⟨hy, h⟩
  · exact (not_le.mp h).le.trans hz.2

/-- Positive-price finiteness holds locally inside the open positive orthant. -/
theorem finitePositiveProfit_eventually {Z : Set (Fin k → ℝ)} (hfin : FinitePositiveProfit Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) := by
  filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
  exact hfin q hq

/-- Proposition 9.7: for a nonempty closed technology, the exact recession condition is
necessary and sufficient for existence at every strictly positive price. -/
theorem proposition_9_7 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty) :
    (∀ p : Fin k → ℝ, StrictlyPositive p → (supply Z p).Nonempty) ↔ RecessionProperty Z := by
  constructor
  · intro h
    apply recession_of_finitePositiveProfit
    intro p hp
    obtain ⟨z, hz⟩ := h p hp
    exact ⟨p ⬝ᵥ z, by rintro _ ⟨y, hy, rfl⟩; exact hz.2 y hy⟩
  · intro h p hp
    exact supply_nonempty_of_locally_finite hcl hne
      (finitePositiveProfit_eventually (finitePositiveProfit_of_recession h) hp)

/-- The compact-generator condition of pp. 206–207 implies the recession condition. -/
theorem recession_of_compact_generator {Z K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (hdom : ∀ z ∈ Z, ∃ w ∈ K, z ≤ w) : RecessionProperty Z := by
  apply recession_of_finitePositiveProfit
  intro p hp
  obtain ⟨M, hM⟩ := (hK.image (by fun_prop : Continuous fun w => p ⬝ᵥ w)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hzw⟩ := hdom z hz
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i).le).trans
    (hM ⟨w, hw, rfl⟩)

/-- Proposition 9.11, remaining recession conclusion for the finite-data hull. -/
theorem proposition_9_11_recession {I : Type*} [Finite I] (z : I → Fin k → ℝ) :
    RecessionProperty (FreeDisposalHull (Set.range z)) :=
  recession_of_compact_generator ((Set.finite_range z).isCompact_convexHull ℝ)
    (fun _ hz => hz)

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `MWGClassicalDemand.ExpContinuity` at commit `c87ef8f`.
Only namespace/import substitutions and attribution have changed.

# Continuity of the expenditure function

MWG, Proposition 3.E.2(iv), p. 59 (proof omitted in the book). The expenditure function
`e(p, ū)` of a continuous utility representing a locally nonsatiated `≿` on `ℝ^L_+` is jointly
continuous on `{(p, ū) : p ≫ 0, ū attainable}`.

The proof runs through the indirect utility function (Proposition 3.D.3(iv), proved in part A
with Berge's theorem): for `c ≥ 0`, `c < e(p, ū) ⟺ v(p, c) < ū`, and for `c > 0`,
`e(p, ū) < c ⟺ ū < v(p, c)` (`lt_expenditure_iff`, `expenditure_lt_iff`).
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- The domain `{(p, ū) : p ≫ 0, ū ≤ u(x) for some x ∈ ℝ^L_+}` of the expenditure function. -/
def expDomain (u : (Fin L → ℝ) → ℝ) : Set ((Fin L → ℝ) × ℝ) :=
  {z | StrictlyPositive z.1 ∧ ∃ x ∈ nonnegOrthant L, z.2 ≤ u x}

/-- For `c ≥ 0`: `c < e(p, ū) ⟺ v(p, c) < ū`. -/
theorem lt_expenditure_iff {u : (Fin L → ℝ) → ℝ} (hu : ContinuousOn u (nonnegOrthant L))
    {p : Fin L → ℝ} (hp : StrictlyPositive p) {ub c : ℝ} (hc : 0 ≤ c)
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    c < expenditure u p ub ↔ indirectUtility u p c < ub := by
  obtain ⟨y, hy⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hy]
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hc
    rw [indirectUtility_eq_of_mem hx] at hge
    have := hy.2 x ⟨hx.1.1, hge⟩
    linarith [hx.1.2]
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    have := le_indirectUtility hu hp (⟨hy.1.1, hge⟩ : y ∈ budgetSet p c)
    linarith [hy.1.2]

/-- For `c > 0` and locally nonsatiated `≿`: `e(p, ū) < c ⟺ ū < v(p, c)`. -/
theorem expenditure_lt_iff {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {ub c : ℝ} (hc : 0 < c) (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) :
    expenditure u p ub < c ↔ ub < indirectUtility u p c := by
  obtain ⟨y, hy⟩ := exercise_3_E_3 hu hp hne
  rw [expenditure_eq_of_mem hy]
  constructor
  · intro hlt
    obtain ⟨z, hz, hpz, hs⟩ := exists_better_affordable hlns p hy.1.1 hlt
    have h1 := (hrep.strict_iff hz hy.1.1).mp hs
    have h2 := le_indirectUtility hu hp (⟨hz, hpz.le⟩ : z ∈ budgetSet p c)
    linarith [hy.1.2]
  · intro hlt
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hc.le
    rw [indirectUtility_eq_of_mem hx] at hlt
    obtain ⟨α, hα0, hα1, hα⟩ := exp_exists_scale_down hu hx.1.1 hlt
    have h1 := hy.2 (α • x) ⟨fun l => mul_nonneg hα0.le (hx.1.1 l), hα.le⟩
    rw [dotProduct_smul, smul_eq_mul] at h1
    have h2 := hx.1.2
    nlinarith

/-- `v(p, 0) = u(0)` for `p ≫ 0`: the only affordable bundle is `0`. -/
theorem exp_indirectUtility_zero_wealth (u : (Fin L → ℝ) → ℝ) {p : Fin L → ℝ}
    (hp : StrictlyPositive p) : indirectUtility u p 0 = u 0 := by
  have hb : ∀ x ∈ budgetSet p 0, x = 0 := by
    intro x hx
    by_contra hne
    have := exp_dotProduct_pos hp hx.1 hne
    linarith [hx.2]
  have hmem : (0 : Fin L → ℝ) ∈ walrasianDemand u p 0 :=
    ⟨zero_mem_budgetSet p le_rfl, fun y hy => by rw [hb y hy]⟩
  exact indirectUtility_eq_of_mem hmem

/-- `q ↦ v(q, c)` is continuous at `p ≫ 0` for every `c ≥ 0`. -/
theorem exp_continuousAt_indirectUtility_prices {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) {c : ℝ}
    (hc : 0 ≤ c) : ContinuousAt (fun q => indirectUtility u q c) p := by
  rcases hc.lt_or_eq with hc' | hc'
  · have hopen : IsOpen (pwDomainSet L) := by
      have : pwDomainSet L = {q : (Fin L → ℝ) × ℝ | StrictlyPositive q.1} ∩ {q | 0 < q.2} := by
        ext q; rfl
      rw [this]
      refine IsOpen.inter ?_ (isOpen_lt continuous_const continuous_snd)
      have : {q : (Fin L → ℝ) × ℝ | StrictlyPositive q.1} =
          ⋂ l, {q : (Fin L → ℝ) × ℝ | 0 < q.1 l} := by
        ext q; simp [StrictlyPositive]
      rw [this]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const ((continuous_apply l).comp continuous_fst)
    have hca : ContinuousAt (fun q : (Fin L → ℝ) × ℝ => indirectUtility u q.1 q.2) (p, c) :=
      (proposition_3_D_3_iv hu).continuousAt (hopen.mem_nhds ⟨hp, hc'⟩)
    exact hca.comp (f := fun q => (q, c)) (continuous_id.prodMk continuous_const).continuousAt
  · subst hc'
    have hopen : IsOpen {q : Fin L → ℝ | StrictlyPositive q} := by
      have : {q : Fin L → ℝ | StrictlyPositive q} = ⋂ l, {q : Fin L → ℝ | 0 < q l} := by
        ext q; simp [StrictlyPositive]
      rw [this]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)
    apply (continuousAt_const (y := u 0)).congr
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (exp_indirectUtility_zero_wealth u hq).symm

/-- **Proposition 3.E.2(iv)** (MWG, p. 59). For `u` continuous on `ℝ^L_+` representing a
locally nonsatiated `≿`, the expenditure function is jointly continuous in `(p, ū)` on
`{(p, ū) : p ≫ 0, ū attainable}`. (The book omits the proof.) -/
theorem proposition_3_E_2_iv {u : (Fin L → ℝ) → ℝ} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) :
    ContinuousOn (fun z : (Fin L → ℝ) × ℝ => expenditure u z.1 z.2) (expDomain u) := by
  rintro ⟨p, ub⟩ ⟨hp, hne⟩
  have hfst : Tendsto (fun z : (Fin L → ℝ) × ℝ => z.1) (𝓝[expDomain u] (p, ub)) (𝓝 p) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun z : (Fin L → ℝ) × ℝ => z.2) (𝓝[expDomain u] (p, ub)) (𝓝 ub) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · simp only at ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ha0.trans_le (expenditure_nonneg u hz.1 z.2)
    have hv : indirectUtility u p a < ub := (lt_expenditure_iff hu hp ha0 hne).mp ha
    have hvt : Tendsto (fun z : (Fin L → ℝ) × ℝ => indirectUtility u z.1 a)
        (𝓝[expDomain u] (p, ub)) (𝓝 (indirectUtility u p a)) :=
      (exp_continuousAt_indirectUtility_prices hu hp ha0).tendsto.comp hfst
    filter_upwards [self_mem_nhdsWithin, hvt.eventually_lt hsnd hv] with z hz hlt
    exact (lt_expenditure_iff hu hz.1 ha0 hz.2).mpr hlt
  · simp only at hb
    have hb0 : 0 < b := (expenditure_nonneg u hp ub).trans_lt hb
    have hv : ub < indirectUtility u p b := (expenditure_lt_iff hrep hu hlns hp hb0 hne).mp hb
    have hvt : Tendsto (fun z : (Fin L → ℝ) × ℝ => indirectUtility u z.1 b)
        (𝓝[expDomain u] (p, ub)) (𝓝 (indirectUtility u p b)) :=
      (exp_continuousAt_indirectUtility_prices hu hp hb0.le).tendsto.comp hfst
    filter_upwards [self_mem_nhdsWithin, hsnd.eventually_lt hvt hv] with z hz hlt
    exact (expenditure_lt_iff hrep hu hlns hz.1 hb0 hz.2).mpr hlt

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `MWGClassicalDemand.IntegrabilityBasic` at commit `c87ef8f`.
Only namespace/import substitutions and attribution have changed.

# Integrability: recovering preferences from the expenditure function

MWG, Section 3.H, pp. 75-78 ("Recovering Preferences from the Expenditure Function").

* `recoveredSet E` is the book's at-least-as-good set `V_u = {x ∈ ℝ^L_+ : p·x ≥ e(p, u) for all
  p ≫ 0}` for the function `E = e(·, u)`.
* Proposition 3.H.1: if `E` is concave, homogeneous of degree one and nondecreasing on `p ≫ 0`
  and differentiable at `p̄ ≫ 0`, then `∇E(p̄) ∈ V_u` and `E(p̄) = p̄·∇E(p̄) = min {p̄·x : x ∈ V_u}`
  (`proposition_3_H_1`). Strict monotonicity in `u` and continuity are not needed.
* The small-type remark on p. 78 (the proposition holds without differentiability) is proved for
  `E` continuous on `p ≫ 0` through a supergradient (`integ_exists_supergradient`,
  `proposition_3_H_1_general`), and `V_u` generates the expenditure function of any continuous
  utility (`recoveredSet_generates_expenditure`).
* The claims after the proposition (p. 77): `V_u` is closed, convex and bounded below, and
  `V_{u'} ⊊ V_u` for `u' > u`.

The recovered utility (Exercise 3.H.1) is in `IntegrabilityUtility`; the closed-convex-hull remark
of p. 78 and Exercise 3.H.2 are in `IntegrabilityExercises`.
-/

namespace Kreps.CompetitiveFirms.ClassicalDemand

open Kreps.CompetitiveFirms.ConsumerChoice Kreps.CompetitiveFirms.Preference Filter Topology

variable {L : ℕ}

/-- **Section 3.H** (MWG, p. 77). The at-least-as-good set recovered from `E = e(·, u)`:
`V_u = {x ∈ ℝ^L_+ : p·x ≥ e(p, u) for all p ≫ 0}`. -/
def recoveredSet (E : (Fin L → ℝ) → ℝ) : Set (Fin L → ℝ) :=
  {x | x ∈ nonnegOrthant L ∧ ∀ p, StrictlyPositive p → E p ≤ p ⬝ᵥ x}

/-- Homogeneity of degree one on `p ≫ 0`: `E(αp) = αE(p)` for `α > 0`. -/
def HD1OnPos (E : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ p, StrictlyPositive p → ∀ α : ℝ, 0 < α → E (α • p) = α * E p

/-- `E` is nondecreasing on `p ≫ 0`: `p ≤ q` implies `E(p) ≤ E(q)`. -/
def MonotoneOnPos (E : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ p q, StrictlyPositive p → p ≤ q → E p ≤ E q

/-- The set `{p : p ≫ 0}` of strictly positive price vectors. -/
def posPrices (L : ℕ) : Set (Fin L → ℝ) := {p | StrictlyPositive p}

/-- A vector `≥` a strictly positive one is strictly positive. -/
theorem integ_strictlyPositive_of_le {p q : Fin L → ℝ} (hp : StrictlyPositive p) (h : p ≤ q) :
    StrictlyPositive q := fun l => (hp l).trans_le (h l)

/-- A linear functional applied to a vector is the dot product with its gradient. -/
theorem integ_apply_eq_dot (f : (Fin L → ℝ) →L[ℝ] ℝ) (z : Fin L → ℝ) :
    f z = gradientVec f ⬝ᵥ z := by
  conv_lhs => rw [← dualityDotCLM_gradientVec f]
  rw [dualityDotCLM_apply]

/-- **Section M.C** (MWG, p. 931), the pointwise form of Theorem M.C.1 used in the proof of
Proposition 3.H.1: a concave `E` on a convex set `A`, differentiable at `p ∈ A`, satisfies
`E(p') ≤ E(p) + ∇E(p)·(p' - p)` for every `p' ∈ A`. -/
theorem integ_concave_le_tangent {A : Set (Fin L → ℝ)} {E : (Fin L → ℝ) → ℝ}
    {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hc : ConcaveOn ℝ A E) {p p' : Fin L → ℝ} (hp : p ∈ A)
    (hp' : p' ∈ A) (hd : HasFDerivAt E E' p) : E p' ≤ E p + E' (p' - p) := by
  have hdl := mc_line_hasDerivAt hd (p' - p)
  have key : E p' - E p ≤ E' (p' - p) := by
    apply mc_le_deriv_of_slope hdl
    intro t ht0 ht1
    have hconc := hc.2 hp' hp ht0.le (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    have heq : t • p' + (1 - t) • p = p + t • (p' - p) := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [zero_smul, add_zero]
    rw [le_div_iff₀ ht0]
    linarith
  linarith

/-- **Euler's formula** (MWG, p. 77, proof of Proposition 3.H.1). If `E` is homogeneous of
degree one on `p ≫ 0` and differentiable at `p ≫ 0`, then `∇E(p)·p = E(p)`. -/
theorem integ_euler {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hh : HD1OnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p) : E' p = E p := by
  have h1 : HasDerivAt (fun t : ℝ => E (t • p)) (E' p) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have hd' : HasFDerivAt E E' ((1 : ℝ) • p) := by simpa using hd
    exact hd'.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => t * E p) (E p) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (E p)
  have heq : (fun t : ℝ => E (t • p)) =ᶠ[𝓝 1] fun t => t * E p := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hh p hp t ht
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

/-- **Section 3.H** (MWG, p. 77). A nondecreasing `E`, differentiable at `p ≫ 0`, has a
nonnegative gradient there. -/
theorem integ_gradient_nonneg {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hm : MonotoneOnPos E) {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p)
    (l : Fin L) : 0 ≤ gradientVec E' l := by
  have hdl := mc_line_hasDerivAt hd (Pi.single l 1)
  apply mc_le_deriv_of_slope hdl
  intro t ht0 _
  have hle : p ≤ p + t • (Pi.single l 1 : Fin L → ℝ) := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 ≤ (Pi.single l (1 : ℝ) : Fin L → ℝ) k := by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    nlinarith
  have := hm p _ hp hle
  simp only [zero_smul, add_zero]
  exact div_nonneg (by linarith) ht0.le

/-- The supergradient step of the proof of Proposition 3.H.1 (MWG, p. 77). If `g` is a
supergradient of `E` at `p ≫ 0` (on `p ≫ 0`), and `E` is homogeneous of degree one and
nondecreasing, then `g ∈ V_u` and `p·g = E(p)`. -/
theorem integ_supergradient_mem {E : (Fin L → ℝ) → ℝ} (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p g : Fin L → ℝ} (hp : StrictlyPositive p)
    (hg : ∀ q, StrictlyPositive q → E q ≤ E p + g ⬝ᵥ (q - p)) :
    g ∈ recoveredSet E ∧ p ⬝ᵥ g = E p := by
  have h2 := hg ((2 : ℝ) • p) (fun l => by
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp l])
  have hh2 := hh p hp 2 (by norm_num)
  have hhalf := hg ((1 / 2 : ℝ) • p) (fun l => by
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp l])
  have hhh := hh p hp (1 / 2) (by norm_num)
  rw [hh2, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  rw [hhh, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhalf
  have hpg : p ⬝ᵥ g = E p := by
    rw [dotProduct_comm]
    linarith
  refine ⟨⟨fun l => ?_, fun q hq => ?_⟩, hpg⟩
  · have hle : p ≤ p + Pi.single l 1 := by
      intro k
      simp only [Pi.add_apply]
      have : 0 ≤ (Pi.single l (1 : ℝ) : Fin L → ℝ) k := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      linarith
    have h1 := hm p _ hp hle
    have h3 := hg _ (integ_strictlyPositive_of_le hp hle)
    rw [add_sub_cancel_left] at h3
    have : g ⬝ᵥ Pi.single l 1 = g l := by simp
    linarith
  · have := hg q hq
    rw [dotProduct_sub] at this
    rw [dotProduct_comm] at hpg
    rw [dotProduct_comm]
    linarith

/-- **Proposition 3.H.1** (MWG, p. 77). Let `E = e(·, u)` be concave, homogeneous of degree one
and nondecreasing on `p ≫ 0`, and differentiable at `p ≫ 0`. Then `∇E(p) ∈ V_u` and
`E(p) = p·∇E(p) = min {p·x : x ∈ V_u}`. (Differentiability is used only at `p`; strict
monotonicity in `u` and continuity are not needed.) -/
theorem proposition_3_H_1 {E : (Fin L → ℝ) → ℝ} {E' : (Fin L → ℝ) →L[ℝ] ℝ}
    (hc : ConcaveOn ℝ (posPrices L) E) (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) (hd : HasFDerivAt E E' p) :
    gradientVec E' ∈ supportArgmin (recoveredSet E) p ∧
      E p = p ⬝ᵥ gradientVec E' ∧ supportFn (recoveredSet E) p = E p := by
  have hg : ∀ q, StrictlyPositive q → E q ≤ E p + gradientVec E' ⬝ᵥ (q - p) := by
    intro q hq
    have := integ_concave_le_tangent hc hp hq hd
    rwa [integ_apply_eq_dot] at this
  obtain ⟨hmem, hpg⟩ := integ_supergradient_mem hh hm hp hg
  have hargmin : gradientVec E' ∈ supportArgmin (recoveredSet E) p :=
    ⟨hmem, fun y hy => hpg ▸ hy.2 p hp⟩
  exact ⟨hargmin, hpg.symm, (supportFn_eq_of_mem_argmin hargmin).trans hpg⟩

/-- A concave function that is continuous on `p ≫ 0` has a supergradient at every `p ≫ 0`
(via the Hahn-Banach separation of `(p, E(p))` from the open strict hypograph). -/
theorem integ_exists_supergradient {E : (Fin L → ℝ) → ℝ} (hc : ConcaveOn ℝ (posPrices L) E)
    (hcont : ContinuousOn E (posPrices L)) {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    ∃ g : Fin L → ℝ, ∀ q, StrictlyPositive q → E q ≤ E p + g ⬝ᵥ (q - p) := by
  set S : Set ((Fin L → ℝ) × ℝ) := {z | StrictlyPositive z.1 ∧ z.2 < E z.1} with hS
  have hSc : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    refine ⟨exp_convex_strictlyPositive L hz.1 hz'.1 ha hb hab, ?_⟩
    have hconc := hc.2 hz.1 hz'.1 ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc ⊢
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [hz.2, hz'.2, mul_lt_mul_of_pos_left hz.2 ha',
        mul_le_mul_of_nonneg_left hz'.2.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul] at hconc ⊢
      simp only [zero_smul, one_smul, zero_add] at hconc ⊢
      exact hz'.2
  have hPo : IsOpen {z : (Fin L → ℝ) × ℝ | StrictlyPositive z.1} :=
    (relations_isOpen_strictlyPositive L).preimage continuous_fst
  have hgc : ContinuousOn (fun z : (Fin L → ℝ) × ℝ => E z.1 - z.2)
      {z : (Fin L → ℝ) × ℝ | StrictlyPositive z.1} :=
    (hcont.comp continuousOn_fst fun z hz => hz).sub continuousOn_snd
  have hSo : IsOpen S := by
    have := hgc.isOpen_inter_preimage hPo (isOpen_Ioi (a := (0 : ℝ)))
    convert this using 1
    ext z
    simp [hS, sub_pos]
  have hpS : ((p, E p) : (Fin L → ℝ) × ℝ) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hpS
  have hsplit : ∀ q : Fin L → ℝ, ∀ t : ℝ, f (q, t) = f (q, 0) + t * f (0, 1) := by
    intro q t
    have : ((q, t) : (Fin L → ℝ) × ℝ) = (q, 0) + t • ((0 : Fin L → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set c := f (0, 1) with hcdef
  have hc0 : 0 < c := by
    have := hf (p, E p - 1) ⟨hp, by linarith⟩
    rw [hsplit, hsplit p (E p)] at this
    nlinarith
  set a : (Fin L → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin L → ℝ) ℝ) with ha
  have haq : ∀ q, a q = f (q, 0) := fun q => rfl
  refine ⟨-(1 / c) • gradientVec a, fun q hq => ?_⟩
  have key : E q ≤ (f (p, 0) + E p * c - f (q, 0)) / c := by
    apply le_of_forall_lt
    intro t ht
    have := hf (q, t) ⟨hq, ht⟩
    rw [hsplit, hsplit p (E p)] at this
    rw [lt_div_iff₀ hc0]
    linarith
  have hdot : (-(1 / c) • gradientVec a) ⬝ᵥ (q - p) = (f (p, 0) - f (q, 0)) / c := by
    rw [smul_dotProduct, ← integ_apply_eq_dot, map_sub, haq, haq, smul_eq_mul]
    field_simp
    ring
  rw [hdot]
  have : (f (p, 0) + E p * c - f (q, 0)) / c = E p + (f (p, 0) - f (q, 0)) / c := by
    field_simp
    ring
  linarith

/-- **Proposition 3.H.1 without differentiability** (MWG, p. 78, small type). If `E = e(·, u)`
is continuous, concave, homogeneous of degree one and nondecreasing on `p ≫ 0`, then for every
`p ≫ 0` the minimum of `p·x` over `V_u` exists and equals `E(p)`. -/
theorem proposition_3_H_1_general {E : (Fin L → ℝ) → ℝ} (hc : ConcaveOn ℝ (posPrices L) E)
    (hcont : ContinuousOn E (posPrices L)) (hh : HD1OnPos E) (hm : MonotoneOnPos E)
    {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    (supportArgmin (recoveredSet E) p).Nonempty ∧ supportFn (recoveredSet E) p = E p := by
  obtain ⟨g, hg⟩ := integ_exists_supergradient hc hcont hp
  obtain ⟨hmem, hpg⟩ := integ_supergradient_mem hh hm hp hg
  have hargmin : g ∈ supportArgmin (recoveredSet E) p := ⟨hmem, fun y hy => hpg ▸ hy.2 p hp⟩
  exact ⟨⟨g, hargmin⟩, (supportFn_eq_of_mem_argmin hargmin).trans hpg⟩

/-- **Section 3.H** (MWG, p. 77). `V_u` is closed. -/
theorem isClosed_recoveredSet (E : (Fin L → ℝ) → ℝ) : IsClosed (recoveredSet E) := by
  have : recoveredSet E = nonnegOrthant L ∩
      ⋂ p ∈ posPrices L, {x : Fin L → ℝ | E p ≤ p ⬝ᵥ x} := by
    ext x
    simp [recoveredSet, posPrices]
  rw [this]
  refine (exp_isClosed_nonnegOrthant L).inter (isClosed_biInter fun p _ => ?_)
  exact isClosed_le continuous_const (by fun_prop)

/-- **Section 3.H** (MWG, p. 77). `V_u` is convex. -/
theorem convex_recoveredSet (E : (Fin L → ℝ) → ℝ) : Convex ℝ (recoveredSet E) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_nonnegOrthant L hx.1 hy.1 ha hb hab, fun p hp => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hx.2 p hp
  have h2 := hy.2 p hp
  have h3 : a * E p + b * E p = E p := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Section 3.H** (MWG, p. 77). `V_u` is bounded below (it lies in `ℝ^L_+`). -/
theorem recoveredSet_subset_orthant (E : (Fin L → ℝ) → ℝ) :
    recoveredSet E ⊆ nonnegOrthant L := fun _ hx => hx.1

/-- `V_u` is closed upward in `ℝ^L_+`: `x ∈ V_u` and `y ≥ x` give `y ∈ V_u`. -/
theorem recoveredSet_upward {E : (Fin L → ℝ) → ℝ} {x y : Fin L → ℝ} (hx : x ∈ recoveredSet E)
    (hxy : x ≤ y) : y ∈ recoveredSet E :=
  ⟨fun l => (hx.1 l).trans (hxy l), fun p hp =>
    (hx.2 p hp).trans (dotProduct_le_dotProduct_of_nonneg_left hxy fun l => (hp l).le)⟩

/-- **Section 3.H** (MWG, p. 77). If `e` is nondecreasing in `u`, then `u ≤ u'` gives
`V_{u'} ⊆ V_u`. -/
theorem recoveredSet_antitone {E : (Fin L → ℝ) → ℝ → ℝ} {u u' : ℝ}
    (hmono : ∀ p, StrictlyPositive p → E p u ≤ E p u') :
    recoveredSet (fun p => E p u') ⊆ recoveredSet (fun p => E p u) :=
  fun _ hx => ⟨hx.1, fun p hp => (hmono p hp).trans (hx.2 p hp)⟩

/-- **Section 3.H** (MWG, p. 77). If `e` is strictly increasing in `u` and `e(·, u)` has the
properties of Proposition 3.H.1 and is differentiable at some `p ≫ 0`, then `u < u'` gives
`V_{u'} ⊊ V_u`. -/
theorem recoveredSet_ssubset {E : (Fin L → ℝ) → ℝ → ℝ} {u u' : ℝ}
    (hmono : ∀ p, StrictlyPositive p → E p u < E p u')
    (hc : ConcaveOn ℝ (posPrices L) fun p => E p u) (hh : HD1OnPos fun p => E p u)
    (hm : MonotoneOnPos fun p => E p u) {p : Fin L → ℝ} (hp : StrictlyPositive p)
    {E' : (Fin L → ℝ) →L[ℝ] ℝ} (hd : HasFDerivAt (fun q => E q u) E' p) :
    recoveredSet (fun p => E p u') ⊂ recoveredSet (fun p => E p u) := by
  refine ⟨recoveredSet_antitone fun q hq => (hmono q hq).le, fun hsub => ?_⟩
  obtain ⟨hargmin, hval, -⟩ := proposition_3_H_1 hc hh hm hp hd
  have := (hsub hargmin.1).2 p hp
  have h2 := hmono p hp
  simp only at hval this
  linarith

/-- **Section 3.H** (MWG, pp. 77-78, Figure 3.H.1). If `x` lies in an expenditure-minimizing
set `K ⊆ ℝ^L_+` whose support function is `E`, then `x ∈ V_u`: the actual at-least-as-good set is
contained in `V_u`. -/
theorem subset_recoveredSet {K : Set (Fin L → ℝ)} (hK : K ⊆ nonnegOrthant L) :
    K ⊆ recoveredSet (supportFn K) := by
  intro x hx
  refine ⟨hK hx, fun p hp => supportFn_le ?_ hx⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l).le (hK hy l)

/-- **Section 3.H** (MWG, p. 78, small type). The expenditure function of any utility `u`
continuous on `ℝ^L_+` is generated by the convex set `V_u` as well: `V_u` contains the actual
at-least-as-good set `{x ≥ 0 : u(x) ≥ ū}`, and `min {p·x : x ∈ V_u} = e(p, ū)` for `p ≫ 0`
(for `ū` attainable, so that Proposition 3.E.2 applies). -/
theorem recoveredSet_generates_expenditure {u : (Fin L → ℝ) → ℝ}
    {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hrep : RepresentsOn (nonnegOrthant L) u r) (hu : ContinuousOn u (nonnegOrthant L))
    (hlns : LocallyNonsatiated (nonnegOrthant L) r) {ub : ℝ}
    (hne : ∃ x ∈ nonnegOrthant L, ub ≤ u x) {p : Fin L → ℝ} (hp : StrictlyPositive p) :
    empConstraintSet u ub ⊆ recoveredSet (fun q => expenditure u q ub) ∧
      (supportArgmin (recoveredSet fun q => expenditure u q ub) p).Nonempty ∧
      supportFn (recoveredSet fun q => expenditure u q ub) p = expenditure u p ub := by
  refine ⟨subset_recoveredSet fun _ hx => hx.1, ?_⟩
  have hcont : ContinuousOn (fun q => expenditure u q ub) (posPrices L) := by
    intro q hq
    have h := proposition_3_E_2_iv hrep hu hlns (q, ub) ⟨hq, hne⟩
    have hmap : Set.MapsTo (fun q : Fin L → ℝ => (q, ub)) (posPrices L) (expDomain u) :=
      fun q' hq' => ⟨hq', hne⟩
    exact ContinuousWithinAt.comp (g := fun z : (Fin L → ℝ) × ℝ => expenditure u z.1 z.2)
      (f := fun q : Fin L → ℝ => (q, ub)) h
      (continuous_id.prodMk continuous_const).continuousWithinAt hmap
  exact proposition_3_H_1_general (proposition_3_E_2_iii u ub) hcont
    (fun q _ α hα => proposition_3_E_2_i u q ub hα)
    (fun q q' hq hqq => proposition_3_E_2_ii_prices u hq hqq ub) hp

end Kreps.CompetitiveFirms.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity and local bounds of production choices

Kreps, Lemma 9.8 and Proposition 9.9, pp. 206–207. Convexity of the profit function
first yields continuity from finite profits. Price perturbations then bound every
plan that improves on a fixed feasible plan, uniformly over nearby prices.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

variable {k : ℕ}

/-- Finite profit functions are continuous on the open positive orthant. -/
theorem profit_continuousOn_of_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) : ContinuousOn (profit Z) (posPrices k) := by
  have hc : ConvexOn ℝ (posPrices k) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun p hp => hfin p hp)
      (exp_convex_strictlyPositive k)
  exact hc.continuousOn (relations_isOpen_strictlyPositive k)

/-- A profit function finite in a neighborhood is continuous at its center. -/
theorem profit_continuousAt_of_locally_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ContinuousAt (profit Z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  have hc : ConvexOn ℝ (Metric.ball p ε) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun _ hq => hball hq) (convex_ball p ε)
  exact (hc.continuousOn Metric.isOpen_ball).continuousAt (Metric.ball_mem_nhds p hε)

/-- An upper section contains the feasible plans that weakly improve on a baseline plan. -/
def ProfitUpperSection (Z : Set (Fin k → ℝ)) (z₀ p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}

/-- A fixed feasible baseline makes nearby profit upper sections uniformly bounded. -/
theorem locally_bounded_profit_upper_sections_of_locally_finite {Z : Set (Fin k → ℝ)}
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R := by
  have hcont : ContinuousAt (profit Z) p :=
    profit_continuousAt_of_locally_finite ⟨z₀, hz₀⟩ hfin
  have hevent : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) ∧
      profit Z q < profit Z p + 1 ∧
      p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z₀ := by
    have hd : ContinuousAt (fun q : Fin k → ℝ => q ⬝ᵥ z₀) p := by fun_prop
    filter_upwards [hfin,
      hcont.eventually (eventually_lt_nhds (show profit Z p < profit Z p + 1 by linarith)),
      hd.eventually (eventually_gt_nhds (show p ⬝ᵥ z₀ - 1 < p ⬝ᵥ z₀ by linarith))]
      with q hq hval hbase
    exact ⟨hq, hval, hbase⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  let R : ℝ := (profit Z p + 1 - (p ⬝ᵥ z₀ - 1)) / d
  refine ⟨max R 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < ε / 2 by positivity)] with q hq
  intro z hz
  have hqball : dist q p < ε := lt_trans hq (by linarith)
  have hlow : p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z := (hball hqball).2.2.trans_le hz.2
  have hshift : ∀ i : Fin k, ∀ a : ℝ, |a| = d →
      dist (q + a • Pi.single i 1) p < ε := by
    intro i a ha
    rw [dist_eq_norm]
    calc ‖q + a • Pi.single i 1 - p‖ ≤ ‖q - p‖ + ‖a • Pi.single i 1‖ := by
          rw [show q + a • Pi.single i 1 - p = (q - p) + a • Pi.single i 1 by abel]
          exact norm_add_le _ _
      _ < ε := by
          rw [norm_smul, Real.norm_eq_abs, ha, Pi.norm_single, Real.norm_eq_abs, abs_one, mul_one]
          rw [Metric.mem_ball, dist_eq_norm] at hq
          dsimp [d]
          linarith
  apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
  intro i
  have hcoord : ∀ a : ℝ, |a| = d → a * z i < profit Z p + 1 - (p ⬝ᵥ z₀ - 1) := by
    intro a ha
    have hprice := hball (hshift i a ha)
    have hub : (q + a • Pi.single i 1) ⬝ᵥ z ≤ profit Z (q + a • Pi.single i 1) :=
      le_csSup hprice.1 ⟨z, hz.1, rfl⟩
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hub
    linarith [hprice.2.1]
  have hplus := hcoord d (abs_of_pos hd)
  have hminus := hcoord (-d) (by rw [abs_neg, abs_of_pos hd])
  have hzbound : |z i| ≤ R := by
    rw [abs_le]
    dsimp [R]
    constructor
    · apply neg_le.mp
      apply (le_div_iff₀ hd).mpr
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      nlinarith
  exact (by simpa only [Real.norm_eq_abs] using hzbound.trans (le_max_left R 0))

/-- Positive-price finiteness supplies the same local bound. -/
theorem locally_bounded_profit_upper_sections {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R :=
  locally_bounded_profit_upper_sections_of_locally_finite hz₀
    (finitePositiveProfit_eventually hfin hp)

/-- Lemma 9.8, the sequential upper condition for profit upper sections. -/
theorem profit_upper_sections_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (z₀ : Fin k → ℝ) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  intro p z p₀ zlim hp hz hm
  have hpv := continuous_subtype_val.continuousAt.tendsto.comp hp
  refine ⟨hcl.mem_of_tendsto hz (Eventually.of_forall fun n => (hm n).1), ?_⟩
  have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
  exact le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds tendsto_const_nhds))
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).2)

/-- Lemma 9.8, the locally compact bound obtained from the primitive recession condition. -/
theorem lemma_9_8 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hrec : RecessionProperty Z)
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) ∧
      LocalCompactBound (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  refine ⟨profit_upper_sections_sequentialUpper hcl z₀, fun p => ?_⟩
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections
    (finitePositiveProfit_of_recession hrec) hz₀ p.property
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have ht := continuous_subtype_val.continuousAt.tendsto (x := p)
  filter_upwards [ht.eventually hR] with q hq
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z hz

/-- Proposition 9.9: primitive production assumptions imply the complete maximum theorem. -/
theorem proposition_9_9 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    (∀ p : posPrices k, (supply Z p.val).Nonempty) ∧
      SequentialUpper (fun p : posPrices k => supply Z p.val) ∧
      LocalCompactBound (fun p : posPrices k => supply Z p.val) ∧
      Continuous (fun p : posPrices k => profit Z p.val) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin := finitePositiveProfit_of_recession hrec
  have hupper : SequentialUpper (fun p : posPrices k => supply Z p.val) := by
    apply parametricMaxima_sequentialUpper (A := fun _ : posPrices k => Z)
      (F := fun p z => p.val ⬝ᵥ z)
    · intro p z p₀ zlim _ hz hm
      exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
    · intro p p₀ _ z hz
      exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
    · fun_prop
  refine ⟨fun p => (proposition_9_7 hcl ⟨z₀, hz₀⟩).mpr hrec p.val p.property, hupper, ?_, ?_⟩
  · apply (lemma_9_8 hcl hrec hz₀).2.mono
    intro p z hz
    exact ⟨hz.1, hz.2 z₀ hz₀⟩
  · exact (profit_continuousOn_of_finite ⟨z₀, hz₀⟩ hfin).domRestrict

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Identification of production technologies from profit

Kreps, Propositions 9.16–9.17 and Corollaries 9.18–9.19, pp. 213–216.
The profit function is extended-real valued throughout. Strictly positive prices
identify closed convex disposal technology whenever profit is finite at one such
price. Allowing all nonnegative prices removes this qualification.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The closed free-disposal convex hull of Definition 9.15. -/
def ClosedFreeDisposalHull (Z : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  closure (FreeDisposalHull Z)

/-- A technology is contained in its closed disposal hull. -/
theorem subset_closedFreeDisposalHull (Z : Set (Fin k → ℝ)) : Z ⊆ ClosedFreeDisposalHull Z :=
  (subset_freeDisposalHull Z).trans subset_closure

/-- The closed disposal hull is closed and convex. -/
theorem closedFreeDisposalHull_geometry (Z : Set (Fin k → ℝ)) :
    IsClosed (ClosedFreeDisposalHull Z) ∧ Convex ℝ (ClosedFreeDisposalHull Z) :=
  ⟨isClosed_closure, (convex_freeDisposalHull Z).closure⟩

/-- Closure preserves free disposal. -/
theorem freeDisposal_closure {Z : Set (Fin k → ℝ)} (hZ : FreeDisposal Z) :
    FreeDisposal (closure Z) := by
  have hl : IsLowerSet Z := fun _ _ hle hz => hZ _ hz _ hle
  intro z hz z' hz'
  exact hl.closure hz' hz

/-- The closed disposal hull has free disposal. -/
theorem closedFreeDisposalHull_disposal (Z : Set (Fin k → ℝ)) :
    FreeDisposal (ClosedFreeDisposalHull Z) :=
  freeDisposal_closure (freeDisposal_freeDisposalHull Z)

/-- Set inclusion weakly increases the extended profit function, including infinite values. -/
theorem profitFn_mono {Z W : Set (Fin k → ℝ)} (hZW : Z ⊆ W) (p : Fin k → ℝ) :
    profitFn Z p ≤ profitFn W p := profitFn_le fun _ hz => le_profitFn (hZW hz)

/-- A closed convex disposal technology already equals its closed disposal hull. -/
theorem closedFreeDisposalHull_eq {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) : ClosedFreeDisposalHull Z = Z :=
  Set.Subset.antisymm (closure_minimal (freeDisposalHull_min Set.Subset.rfl hc hfd) hcl)
    (subset_closedFreeDisposalHull Z)

/-- Taking the closed free-disposal convex hull preserves every nonnegative-price profit. -/
theorem profitFn_closedFreeDisposalHull (Z : Set (Fin k → ℝ)) {p : Fin k → ℝ}
    (hp : 0 ≤ p) : profitFn (ClosedFreeDisposalHull Z) p = profitFn Z p := by
  have hge := profitFn_mono (subset_closedFreeDisposalHull Z) p
  by_cases hb : BddAbove ((fun z => p ⬝ᵥ z) '' Z)
  · rcases Z.eq_empty_or_nonempty with hZ | hne
    · subst hZ
      simp [ClosedFreeDisposalHull, FreeDisposalHull, profitFn]
    have hbnd : ClosedFreeDisposalHull Z ⊆ {z | p ⬝ᵥ z ≤ profit Z p} :=
      closure_minimal (profit_bound_freeDisposalHull hp
        (fun z hz => le_csSup hb ⟨z, hz, rfl⟩))
        (isClosed_le (by fun_prop) continuous_const)
    apply le_antisymm _ hge
    rw [profitFn_eq_coe hne hb]
    exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (hbnd hz)
  · rw [profitFn_eq_top hb] at hge ⊢
    exact le_antisymm le_top hge

/-- Proposition 9.16: equality of closed disposal hulls implies equality of profit functions. -/
theorem proposition_9_16 {Z W : Set (Fin k → ℝ)}
    (heq : ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W)
    {p : Fin k → ℝ} (hp : 0 ≤ p) : profitFn Z p = profitFn W p := by
  rw [← profitFn_closedFreeDisposalHull Z hp, heq, profitFn_closedFreeDisposalHull W hp]

/-- Corollary 9.19: all nonnegative prices identify precisely the closed disposal hull. -/
theorem corollary_9_19 (Z W : Set (Fin k → ℝ)) :
    ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W ↔
      ∀ p : Fin k → ℝ, 0 ≤ p → profitFn Z p = profitFn W p := by
  constructor
  · intro h p hp
    exact proposition_9_16 h hp
  · intro h
    rw [proposition_5_C_1_iii_nonneg (closedFreeDisposalHull_geometry Z).1
      (closedFreeDisposalHull_geometry Z).2 (closedFreeDisposalHull_disposal Z),
      proposition_5_C_1_iii_nonneg (closedFreeDisposalHull_geometry W).1
      (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W)]
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hz p hp
    · rw [profitFn_closedFreeDisposalHull W hp, ← h p hp,
        ← profitFn_closedFreeDisposalHull Z hp]
      exact hz p hp
    · rw [profitFn_closedFreeDisposalHull Z hp, h p hp,
        ← profitFn_closedFreeDisposalHull W hp]
      exact hz p hp

/-- Positive prices identify the hull if the common profit is finite at one positive price. -/
theorem closedFreeDisposalHull_eq_of_positive_profit {Z W : Set (Fin k → ℝ)}
    (heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn W p)
    {p₀ : Fin k → ℝ} (hp₀ : StrictlyPositive p₀)
    (hfinite : profitFn Z p₀ < ⊤) : ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W := by
  have hbZ : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull Z) := by
    apply profitFn_lt_top_iff.mp
    rwa [profitFn_closedFreeDisposalHull Z (fun i => (hp₀ i).le)]
  have hbW : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull W) := by
    apply profitFn_lt_top_iff.mp
    rw [profitFn_closedFreeDisposalHull W (fun i => (hp₀ i).le), ← heq p₀ hp₀]
    exact hfinite
  rw [proposition_5_C_1_iii (closedFreeDisposalHull_geometry Z).1
    (closedFreeDisposalHull_geometry Z).2 (closedFreeDisposalHull_disposal Z) hp₀ hbZ,
    proposition_5_C_1_iii (closedFreeDisposalHull_geometry W).1
    (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W) hp₀ hbW]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hz p hp
  · rw [profitFn_closedFreeDisposalHull W (fun i => (hp i).le), ← heq p hp,
      ← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le)]
    exact hz p hp
  · rw [profitFn_closedFreeDisposalHull Z (fun i => (hp i).le), heq p hp,
      ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact hz p hp

/-- Proposition 9.17: different hulls have different profits, except when both are infinite
at every strictly positive price. -/
theorem proposition_9_17 {Z W : Set (Fin k → ℝ)}
    (hneq : ClosedFreeDisposalHull Z ≠ ClosedFreeDisposalHull W) :
    (∃ p : Fin k → ℝ, StrictlyPositive p ∧ profitFn Z p ≠ profitFn W p) ∨
      ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = ⊤ ∧ profitFn W p = ⊤ := by
  by_cases h : ∃ p : Fin k → ℝ, StrictlyPositive p ∧ profitFn Z p ≠ profitFn W p
  · exact Or.inl h
  have heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn W p := by
    intro p hp
    by_contra hn
    exact h ⟨p, hp, hn⟩
  right
  intro p hp
  have htop : profitFn Z p = ⊤ := by
    by_contra ht
    exact hneq (closedFreeDisposalHull_eq_of_positive_profit heq hp (lt_top_iff_ne_top.mpr ht))
  exact ⟨htop, (heq p hp).symm.trans htop⟩

/-- Corollary 9.18, recovery of a closed convex free-disposal technology from finite profit. -/
theorem corollary_9_18_recovery {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z) :
    Z = {z | ∀ p : Fin k → ℝ, StrictlyPositive p →
      ((p ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z p} :=
  proposition_5_C_1_iii hcl hc hfd (p₀ := 1) (fun _ => one_pos) (hfin 1 (fun _ => one_pos))

/-- Problem 9.8: positive-price profit dominance identifies hull inclusion whenever the
larger technology has a finite profit at some positive price. -/
theorem problem_9_8 {Z W : Set (Fin k → ℝ)} {p₀ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hW : profitFn W p₀ < ⊤) :
    ClosedFreeDisposalHull Z ⊆ ClosedFreeDisposalHull W ↔
      ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p ≤ profitFn W p := by
  constructor
  · intro h p hp
    rw [← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le),
      ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact profitFn_mono h p
  · intro h z hz
    have hb : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull W) := by
      apply profitFn_lt_top_iff.mp
      rwa [profitFn_closedFreeDisposalHull W (fun i => (hp₀ i).le)]
    rw [proposition_5_C_1_iii (closedFreeDisposalHull_geometry W).1
      (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W) hp₀ hb]
    intro p hp
    have hbound := le_profitFn (p := p) hz
    rw [profitFn_closedFreeDisposalHull Z (fun i => (hp i).le)] at hbound
    rw [profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact hbound.trans (h p hp)

/-- A supporting vector is feasible in a recovered closed convex disposal technology. -/
theorem profitSubgradient_iff_supply {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z)
    {p z : Fin k → ℝ} : ProfitSubgradient Z p z ↔ z ∈ supply Z p := by
  constructor
  · intro h
    have hz : z ∈ Z := by rw [corollary_9_18_recovery hcl hc hfd hfin]; exact h.2
    exact (proposition_9_3_subgradient hz).mpr h
  · intro h
    exact (proposition_9_3_subgradient h.1).mp h

/-- Corollary 9.18: the technology is the closed disposal hull of all its profit subgradients. -/
theorem corollary_9_18_subgradient_hull {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) :
    Z = ClosedFreeDisposalHull
      {z | ∃ p : Fin k → ℝ, StrictlyPositive p ∧ ProfitSubgradient Z p z} := by
  let S := {z | ∃ p : Fin k → ℝ, StrictlyPositive p ∧ ProfitSubgradient Z p z}
  have hsub : S ⊆ Z := by
    rintro z ⟨p, _, hz⟩
    exact ((profitSubgradient_iff_supply hcl hc hfd hfin).mp hz).1
  have heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn S p := by
    intro p hp
    obtain ⟨z, hz⟩ := supply_nonempty_of_locally_finite hcl hne
      (finitePositiveProfit_eventually hfin hp)
    apply le_antisymm
    · rw [profitFn_eq_of_mem_supply hz]
      exact le_profitFn (p := p) ⟨p, hp, (proposition_9_3_subgradient hz.1).mp hz⟩
    · exact profitFn_mono hsub p
  exact (closedFreeDisposalHull_eq hcl hc hfd).symm.trans
    (closedFreeDisposalHull_eq_of_positive_profit heq (p₀ := 1) (fun _ => one_pos)
      (profitFn_lt_top_iff.mpr (hfin 1 (fun _ => one_pos))))

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constructing technology from a candidate profit function

Kreps, Proposition 9.14, p. 212. Convexity and degree-one homogeneity on positive
prices imply that the supporting halfspaces form a closed convex disposal technology
with the proposed finite profit function. Continuity and attainment are derived.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The technology reconstructed from all positive-price bounds in Proposition 9.14. -/
def RecoveredTechnology (π : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ p : posPrices k, p.val ⬝ᵥ z ≤ π p.val}

/-- The reconstructed technology is closed. -/
theorem recoveredTechnology_closed (π : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredTechnology π) := by
  have heq : RecoveredTechnology π = ⋂ p : posPrices k, {z | p.val ⬝ᵥ z ≤ π p.val} := by
    ext z
    simp [RecoveredTechnology]
  rw [heq]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

/-- The reconstructed technology is convex. -/
theorem recoveredTechnology_convex (π : (Fin k → ℝ) → ℝ) :
    Convex ℝ (RecoveredTechnology π) := by
  intro z hz w hw a b ha hb hab p
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  calc a * (p.val ⬝ᵥ z) + b * (p.val ⬝ᵥ w) ≤ a * π p.val + b * π p.val :=
        add_le_add (mul_le_mul_of_nonneg_left (hz p) ha) (mul_le_mul_of_nonneg_left (hw p) hb)
    _ = π p.val := by rw [← add_mul, hab, one_mul]

/-- The reconstructed technology allows free disposal. -/
theorem recoveredTechnology_disposal (π : (Fin k → ℝ) → ℝ) :
    FreeDisposal (RecoveredTechnology π) := by
  intro z hz w hw p
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (p.property i).le).trans
    (hz p)

/-- A positive-domain affine subgradient of a homogeneous function has zero intercept. -/
theorem homogeneous_subgradient_linear {π : (Fin k → ℝ) → ℝ} (hh : HD1OnPos π)
    {p z : Fin k → ℝ} (hp : StrictlyPositive p)
    (hz : ∀ q, StrictlyPositive q → π p + z ⬝ᵥ (q - p) ≤ π q) :
    p ⬝ᵥ z = π p ∧ z ∈ RecoveredTechnology π := by
  have hp2 : StrictlyPositive ((2 : ℝ) • p) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hp i]
  have hph : StrictlyPositive ((1 / 2 : ℝ) • p) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hp i]
  have h2 := hz _ hp2
  have hhf := hz _ hph
  rw [hh p hp 2 (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  rw [hh p hp (1 / 2) (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhf
  have heq : z ⬝ᵥ p = π p := by linarith
  refine ⟨by rwa [dotProduct_comm], fun q => ?_⟩
  have hq := hz q.val q.property
  rw [dotProduct_sub, heq, add_sub_cancel] at hq
  rwa [dotProduct_comm] at hq

/-- Every convex homogeneous candidate attains its value on the reconstructed technology. -/
theorem recoveredTechnology_attainment {π : (Fin k → ℝ) → ℝ}
    (hc : ConvexOn ℝ (posPrices k) π) (hh : HD1OnPos π)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ z ∈ supply (RecoveredTechnology π) p, p ⬝ᵥ z = π p := by
  have hconc : ConcaveOn ℝ (posPrices k) (-π) := hc.neg
  obtain ⟨g, hg⟩ := integ_exists_supergradient hconc
    (hconc.continuousOn (relations_isOpen_strictlyPositive k)) hp
  have hsupport : ∀ q, StrictlyPositive q → π p + (-g) ⬝ᵥ (q - p) ≤ π q := by
    intro q hq
    have h := hg q hq
    simp only [Pi.neg_apply] at h
    rw [neg_dotProduct]
    linarith
  obtain ⟨heq, hmem⟩ := homogeneous_subgradient_linear hh hp hsupport
  refine ⟨-g, ⟨hmem, fun z hz => ?_⟩, heq⟩
  rw [heq]
  exact hz ⟨p, hp⟩

/-- Proposition 9.14: the candidate generates a closed convex disposal technology, its
finite profit is attained at every positive price, and it has the recession property. -/
theorem proposition_9_14 {π : (Fin k → ℝ) → ℝ}
    (hc : ConvexOn ℝ (posPrices k) π) (hh : HD1OnPos π) :
    IsClosed (RecoveredTechnology π) ∧ Convex ℝ (RecoveredTechnology π) ∧
      FreeDisposal (RecoveredTechnology π) ∧ RecessionProperty (RecoveredTechnology π) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supply (RecoveredTechnology π) p).Nonempty ∧
          profitFn (RecoveredTechnology π) p = (π p : EReal) := by
  refine ⟨recoveredTechnology_closed π, recoveredTechnology_convex π,
    recoveredTechnology_disposal π, ?_, ?_⟩
  · apply recession_of_finitePositiveProfit
    intro p hp
    exact ⟨π p, by rintro _ ⟨z, hz, rfl⟩; exact hz ⟨p, hp⟩⟩
  · intro p hp
    obtain ⟨z, hz, heq⟩ := recoveredTechnology_attainment hc hh hp
    exact ⟨⟨z, hz⟩, by rw [profitFn_eq_of_mem_supply hz, heq]⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/ProfitFOC.lean`.

# First-order conditions for profit maximization (MWG Section 5.C, pp. 136-137)

* (5.C.1): if `y* ∈ y(p)` for `Y = {y : F(y) ≤ 0}` with `F` differentiable at `y*` and
  `∇F(y*) ≠ 0`, then `p = λ∇F(y*)` for some `λ ≥ 0` (`foc_5_C_1`), and
  `p_l/p_k = MRT_{lk}(y*)` (`foc_5_C_1_ratio`). Sufficiency for convex `Y` (p. 137):
  `foc_5_C_1_sufficient`.
* (5.C.2): the single-output conditions `p ∂f(z*)/∂z_l ≤ w_l`, with equality if `z*_l > 0`
  (`foc_5_C_2`), `MRTS_{lk} = w_l/w_k` for interior inputs, and sufficiency for concave `f`
  (`foc_5_C_2_sufficient`).

Departure: (5.C.1) needs the constraint qualification `∇F(y*) ≠ 0`, which the book does not
state; `foc_5_C_1_needs_cq` is a transformation function `F(y) = (y₁ + y₂)³` with
`∇F(0) = 0` and `0 ∈ y(1, 1)`.
-/

namespace Kreps.CompetitiveFirms

open Kreps.CompetitiveFirms.ClassicalDemand Kreps.CompetitiveFirms.ConsumerChoice Filter Topology

variable {L : ℕ}

/-- A real function with negative derivative at `0` is below `g 0` just to the right of `0`. -/
theorem eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (hd : d < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  filter_upwards [hg.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with t ht htpos
  rw [zero_add, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  have : g t - g 0 < 0 := by
    by_contra h
    rw [not_lt] at h
    have := mul_nonneg (inv_nonneg.mpr htpos'.le) h
    linarith
  linarith

/-- If `p` is not a nonnegative multiple of `g ≠ 0`, some direction `d` has `g·d < 0 < p·d`. -/
theorem exists_dir_of_not_nonneg_multiple {g p : Fin L → ℝ} (hg : g ≠ 0)
    (h : ¬ ∃ lam : ℝ, 0 ≤ lam ∧ p = lam • g) : ∃ d, g ⬝ᵥ d < 0 ∧ 0 < p ⬝ᵥ d := by
  have hgg : 0 < g ⬝ᵥ g := by
    have h0 : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
    exact lt_of_le_of_ne h0 (Ne.symm fun h => hg (dotProduct_self_eq_zero.mp h))
  set μ := (p ⬝ᵥ g) / (g ⬝ᵥ g) with hμ
  set r := p - μ • g with hr
  have hgr : g ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_smul, smul_eq_mul, hμ, dotProduct_comm g p]
    field_simp
    ring
  have hpr : p ⬝ᵥ r = r ⬝ᵥ r := by
    have : p = r + μ • g := by rw [hr]; abel
    conv_lhs => rw [this]
    rw [add_dotProduct, smul_dotProduct, hgr, smul_zero, add_zero]
  by_cases hr0 : r = 0
  · have hp : p = μ • g := by rw [← sub_eq_zero, ← hr, hr0]
    have hμneg : μ < 0 := by
      by_contra hμ0
      exact h ⟨μ, not_lt.mp hμ0, hp⟩
    refine ⟨-g, by rw [dotProduct_neg]; linarith, ?_⟩
    rw [hp, dotProduct_neg, smul_dotProduct, smul_eq_mul]
    nlinarith
  · have hrr : 0 < r ⬝ᵥ r := by
      have h0 : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
      exact lt_of_le_of_ne h0 (Ne.symm fun h => hr0 (dotProduct_self_eq_zero.mp h))
    set s := (r ⬝ᵥ r) / (|p ⬝ᵥ g| + 1) with hs
    have hspos : 0 < s := by positivity
    refine ⟨r - s • g, ?_, ?_⟩
    · rw [dotProduct_sub, hgr, dotProduct_smul, smul_eq_mul]
      nlinarith
    · rw [dotProduct_sub, hpr, dotProduct_smul, smul_eq_mul]
      have h1 : s * (|p ⬝ᵥ g| + 1) = r ⬝ᵥ r := by rw [hs]; field_simp
      nlinarith [le_abs_self (p ⬝ᵥ g)]

/-- **Section 5.C** (MWG, p. 136), condition (5.C.1). Let `Y = {y : F(y) ≤ 0}`, `y* ∈ y(p)`, and
`F` differentiable at `y*` with `∇F(y*) ≠ 0`. Then `p = λ∇F(y*)` for some `λ ≥ 0`. -/
theorem foc_5_C_1 {F : (Fin L → ℝ) → ℝ} {p y : Fin L → ℝ}
    (hy : y ∈ supply {y | F y ≤ 0} p) (hF : DifferentiableAt ℝ F y)
    (hcq : gradientVec (fderiv ℝ F y) ≠ 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ p = lam • gradientVec (fderiv ℝ F y) := by
  by_contra h
  obtain ⟨d, hgd, hpd⟩ := exists_dir_of_not_nonneg_multiple hcq h
  have hline := mc_line_hasDerivAt hF.hasFDerivAt d
  rw [fderiv_apply_eq_gradient_dot] at hline
  have hev := eventually_lt_of_hasDerivAt_neg hline hgd
  obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
  simp only [zero_smul, add_zero] at ht
  have hmem : y + t • d ∈ {y | F y ≤ 0} := le_of_lt (ht.trans_le hy.1)
  have := hy.2 _ hmem
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  have htpos' : (0 : ℝ) < t := htpos
  nlinarith

/-- **Section 5.C** (MWG, p. 137). Under (5.C.1) with `p ≫ 0` and `∂F(y*)/∂y_k ≠ 0`:
`p_l/p_k = MRT_{lk}(y*)`. -/
theorem foc_5_C_1_ratio {F : (Fin L → ℝ) → ℝ} {p y : Fin L → ℝ} (hp : StrictlyPositive p)
    (hy : y ∈ supply {y | F y ≤ 0} p) (hF : DifferentiableAt ℝ F y)
    (hcq : gradientVec (fderiv ℝ F y) ≠ 0) (l k : Fin L) :
    p l / p k = MRT F y l k := by
  obtain ⟨lam, _, hlam⟩ := foc_5_C_1 hy hF hcq
  have hl : p l = lam * partialAt F y l := by
    have := congrFun hlam l
    simpa [gradientVec, partialAt] using this
  have hk : p k = lam * partialAt F y k := by
    have := congrFun hlam k
    simpa [gradientVec, partialAt] using this
  have hlam0 : lam ≠ 0 := by
    intro h0
    have := hp k
    rw [hk, h0, zero_mul] at this
    exact lt_irrefl 0 this
  rw [hl, hk, MRT, mul_div_mul_left _ _ hlam0]

/-- **Section 5.C** (MWG, p. 137), sufficiency of (5.C.1) for convex `Y = {y : F(y) ≤ 0}`: if
`F(y*) = 0`, `F` is differentiable at `y*` and `p = λ∇F(y*)` with `λ ≥ 0`, then `y* ∈ y(p)`. -/
theorem foc_5_C_1_sufficient {F : (Fin L → ℝ) → ℝ} (hc : Convex ℝ {y | F y ≤ 0})
    {p y : Fin L → ℝ} (hy0 : F y = 0) (hF : DifferentiableAt ℝ F y) {lam : ℝ}
    (hlam : 0 ≤ lam) (hp : p = lam • gradientVec (fderiv ℝ F y)) :
    y ∈ supply {y | F y ≤ 0} p := by
  refine ⟨le_of_eq hy0, fun y' hy' => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  rcases hlam.lt_or_eq with hpos | hzero
  · have hgd : 0 < gradientVec (fderiv ℝ F y) ⬝ᵥ (y' - y) := by
      have : 0 < p ⬝ᵥ (y' - y) := by rw [dotProduct_sub]; linarith
      rw [hp, smul_dotProduct, smul_eq_mul] at this
      exact pos_of_mul_pos_right this hpos.le
    have hline := mc_line_hasDerivAt hF.hasFDerivAt (y' - y)
    rw [fderiv_apply_eq_gradient_dot] at hline
    have hev := eventually_lt_of_hasDerivAt_neg hline.neg (neg_lt_zero.mpr hgd)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := by
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with t ht
      exact ht
    obtain ⟨t, ⟨ht, ht1⟩, htpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
    have ht0 : 0 < F (y + t • (y' - y)) := by simpa [hy0] using ht
    have htpos' : (0 : ℝ) < t := htpos
    have hmem : y + t • (y' - y) ∈ {y | F y ≤ 0} := by
      have := hc (show y ∈ {y | F y ≤ 0} from le_of_eq hy0) hy' (by linarith : (0 : ℝ) ≤ 1 - t)
        htpos'.le (by ring)
      have heq : (1 - t) • y + t • y' = y + t • (y' - y) := by module
      rwa [heq] at this
    have : F (y + t • (y' - y)) ≤ 0 := hmem
    linarith
  · rw [← hzero, zero_smul] at hp
    rw [hp, zero_dotProduct, zero_dotProduct] at hlt
    exact lt_irrefl 0 hlt

/-- The transformation function `F(y) = (y₁ + y₂)³` of the half-plane `{y₁ + y₂ ≤ 0}`. -/
def cubeTransformation (y : Fin 2 → ℝ) : ℝ := (y 0 + y 1) ^ 3

/-- **(5.C.1)** needs a constraint qualification (correction): `F(y) = (y₁ + y₂)³` is a
transformation function for `Y = {y₁ + y₂ ≤ 0}`, differentiable with `∇F(0) = 0`, and
`0 ∈ y(1, 1)`, but `(1, 1) ≠ λ∇F(0)` for every `λ`. -/
theorem foc_5_C_1_needs_cq :
    IsTransformationFunction cubeTransformation {y | cubeTransformation y ≤ 0} ∧
      DifferentiableAt ℝ cubeTransformation 0 ∧
      gradientVec (fderiv ℝ cubeTransformation 0) = 0 ∧
      (0 : Fin 2 → ℝ) ∈ supply {y | cubeTransformation y ≤ 0} ![1, 1] ∧
      ¬ ∃ lam : ℝ, (![1, 1] : Fin 2 → ℝ) =
        lam • gradientVec (fderiv ℝ cubeTransformation 0) := by
  have hiff : ∀ y : Fin 2 → ℝ, cubeTransformation y ≤ 0 ↔ y 0 + y 1 ≤ 0 := fun y =>
    Odd.pow_nonpos_iff (by decide)
  have hset : {y | cubeTransformation y ≤ 0} = {y : Fin 2 → ℝ | y 0 + y 1 ≤ 0} := by
    ext y
    exact hiff y
  have a := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Fin 2 → ℝ)
  have b := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Fin 2 → ℝ)
  have h2 := (a.fun_add b).pow 3
  have hcube : cubeTransformation = fun x : Fin 2 → ℝ => (x 0 + x 1) ^ 3 := rfl
  have hgrad : gradientVec (fderiv ℝ cubeTransformation 0) = 0 := by
    rw [hcube, h2.fderiv]
    funext i
    simp [gradientVec]
  refine ⟨⟨rfl, fun y => ?_⟩, by rw [hcube]; exact h2.differentiableAt, hgrad, ?_, ?_⟩
  · rw [hset, ← isTransformationFunction_halfPlane.2 y, cubeTransformation]
    exact pow_eq_zero_iff (by norm_num)
  · refine ⟨show cubeTransformation 0 ≤ 0 by simp [cubeTransformation], fun y' hy' => ?_⟩
    have := (hiff y').mp hy'
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Pi.zero_apply, mul_zero, add_zero]
    linarith
  · rintro ⟨lam, h⟩
    rw [hgrad, smul_zero] at h
    have := congrFun h 0
    simp at this

/-! ### The single-output case (5.C.2) -/

/-- **Section 5.C** (MWG, p. 137), condition (5.C.2). If `z* ≥ 0` maximizes `p f(z) - w·z` over
`z ≥ 0` and `f` is differentiable at `z*`, then `p ∂f(z*)/∂z_l ≤ w_l` for every input, with
equality when `z*_l > 0`; in matrix form `p∇f(z*) ≤ w` and `[p∇f(z*) - w]·z* = 0`. -/
theorem foc_5_C_2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {p : ℝ} {w z : Fin n → ℝ} (hz : 0 ≤ z)
    (hopt : ∀ z', 0 ≤ z' → p * f z' - w ⬝ᵥ z' ≤ p * f z - w ⬝ᵥ z)
    (hf : DifferentiableAt ℝ f z) :
    (∀ l, p * partialF f z l ≤ w l) ∧ (∀ l, 0 < z l → p * partialF f z l = w l) ∧
      (fun l => p * partialF f z l - w l) ⬝ᵥ z = 0 := by
  have hline : ∀ l, HasDerivAt (fun t : ℝ => p * f (z + t • Pi.single l 1) -
      w ⬝ᵥ (z + t • Pi.single l 1)) (p * partialF f z l - w l) 0 := by
    intro l
    have h1 := (mc_line_hasDerivAt hf.hasFDerivAt (Pi.single l 1)).const_mul p
    have h2 : HasDerivAt (fun t : ℝ => w ⬝ᵥ (z + t • Pi.single l 1)) (w l) 0 := by
      have : (fun t : ℝ => w ⬝ᵥ (z + t • Pi.single l 1)) = fun t => w ⬝ᵥ z + t * w l := by
        funext t
        rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w l)).const_add (w ⬝ᵥ z)
    exact h1.sub h2
  have hle : ∀ l, p * partialF f z l ≤ w l := by
    intro l
    have := hasDerivAt_nonpos_of_right_le (hline l) ?_
    · linarith
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [zero_smul, add_zero]
    apply hopt
    exact add_nonneg hz (smul_nonneg ht'.le (Pi.single_nonneg.mpr zero_le_one))
  have heq : ∀ l, 0 < z l → p * partialF f z l = w l := by
    intro l hzl
    apply le_antisymm (hle l)
    have hl' := hline l
    rw [← neg_zero] at hl'
    have hneg := hl'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simp only [mul_neg, mul_one] at hneg
    have := hasDerivAt_nonpos_of_right_le hneg ?_
    · linarith
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z l :=
      nhdsWithin_le_nhds (eventually_lt_nhds hzl)
    filter_upwards [self_mem_nhdsWithin, hI] with t ht htz
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp_apply, neg_zero, zero_smul, add_zero]
    apply hopt
    intro i
    by_cases hi : i = l
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.zero_apply]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul, mul_zero,
        add_zero, Pi.zero_apply]
      exact hz i
  refine ⟨hle, heq, ?_⟩
  apply Finset.sum_eq_zero
  intro l _
  change (p * partialF f z l - w l) * z l = 0
  have hzl : (0 : ℝ) ≤ z l := hz l
  rcases hzl.lt_or_eq with hpos | hzero
  · rw [heq l hpos, sub_self, zero_mul]
  · rw [← hzero, mul_zero]

/-- **Section 5.C** (MWG, p. 137). Under (5.C.2) with `p > 0`, two inputs used in positive amounts
have `MRTS_{lk}(z*) = w_l/w_k` (for `w_k ≠ 0`). -/
theorem foc_5_C_2_mrts {n : ℕ} {f : (Fin n → ℝ) → ℝ} {p : ℝ} {w z : Fin n → ℝ} (hz : 0 ≤ z)
    (hopt : ∀ z', 0 ≤ z' → p * f z' - w ⬝ᵥ z' ≤ p * f z - w ⬝ᵥ z)
    (hf : DifferentiableAt ℝ f z) (hp : 0 < p) {l k : Fin n} (hl : 0 < z l) (hk : 0 < z k) :
    MRTS f z l k = w l / w k := by
  obtain ⟨-, heq, -⟩ := foc_5_C_2 hz hopt hf
  rw [MRTS, ← heq l hl, ← heq k hk, mul_div_mul_left _ _ hp.ne']

/-- A concave function lies below its tangent plane at a point of differentiability. -/
theorem concave_le_tangent {n : ℕ} {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hc : ConcaveOn ℝ A f) {x y : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hf : DifferentiableAt ℝ f x) : f y ≤ f x + fderiv ℝ f x (y - x) := by
  have hd := mc_line_hasDerivAt hf.hasFDerivAt (y - x)
  have key : f y - f x ≤ fderiv ℝ f x (y - x) := by
    apply mc_le_deriv_of_slope hd
    intro t ht0 ht1
    have hconc := hc.2 hy hx ht0.le (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    have heq : t • y + (1 - t) • x = x + t • (y - x) := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [zero_smul, add_zero]
    rw [le_div_iff₀ ht0]
    linarith
  linarith

/-- **Section 5.C** (MWG, p. 137), sufficiency of (5.C.2): if `f` is concave on `ℝ^{L-1}_+`
(equivalently `Y` is convex, Exercise 5.B.3), differentiable at `z* ≥ 0`, and (5.C.2) holds,
then `z*` maximizes `p f(z) - w·z` over `z ≥ 0` (for `p ≥ 0`). -/
theorem foc_5_C_2_sufficient {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hc : ConcaveOn ℝ {z : Fin n → ℝ | 0 ≤ z} f) {p : ℝ} (hp : 0 ≤ p) {w z : Fin n → ℝ}
    (hz : 0 ≤ z) (hf : DifferentiableAt ℝ f z) (hle : ∀ l, p * partialF f z l ≤ w l)
    (hcs : (fun l => p * partialF f z l - w l) ⬝ᵥ z = 0) :
    ∀ z', 0 ≤ z' → p * f z' - w ⬝ᵥ z' ≤ p * f z - w ⬝ᵥ z := by
  intro z' hz'
  have htan := concave_le_tangent hc hz hz' hf
  have hgrad : fderiv ℝ f z (z' - z) = (fun l => partialF f z l) ⬝ᵥ (z' - z) := by
    rw [fderiv_apply_eq_gradient_dot]
    rfl
  rw [hgrad] at htan
  have h1 : (fun l => p * partialF f z l - w l) ⬝ᵥ z' ≤ 0 := by
    apply Finset.sum_nonpos
    intro l _
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle l]) (hz' l)
  have h2 : p * ((fun l => partialF f z l) ⬝ᵥ (z' - z)) =
      (fun l => p * partialF f z l - w l) ⬝ᵥ z' - (fun l => p * partialF f z l - w l) ⬝ᵥ z
        + w ⬝ᵥ z' - w ⬝ᵥ z := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply]
    ring
  have h3 := mul_le_mul_of_nonneg_left htan hp
  rw [mul_add, h2, hcs] at h3
  linarith

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy from commit `1d3b13b`, with namespace and import substitutions.
Source: `MicroeconomicTheory/05_Production/MWGProduction/Cost.lean`.

# The cost minimization problem (MWG Section 5.C, pp. 139-142)

For a single-output technology with production function `f`, the input requirement set is
`V(q) = {z ≥ 0 : f(z) ≥ q}`; the cost function `c(w, q)` is Chapter 3's support function of
`V(q)` and the conditional factor demand `z(w, q)` is its set of minimizers (the book's remark
on p. 140 that the CMP is the EMP with `f` in place of `u`).

Most results are proved for an arbitrary input requirement set `V ⊆ ℝ^n_+` (`vcost_*`), so
that they apply to the single-output case (**Proposition 5.C.2**) and to multiple outputs
(**Exercise 5.C.4**).

* **Proposition 5.C.2** (i)-(ix); (vi), Shephard's lemma, without convexity: for closed
  `V(q)` and `w̄ ≫ 0` a unique minimizer gives differentiability (`vcost_shephard`), by a
  Danskin-type argument (`supportFn_hasFDerivAt_of_compact`).
* **Exercises 5.C.3** and **5.C.5** (quasiconcavity suffices for (iii); quasiconcavity with
  increasing returns).
-/

namespace Kreps.CompetitiveFirms

open Kreps.CompetitiveFirms.ClassicalDemand Kreps.CompetitiveFirms.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- **Section 5.C** (MWG, p. 139). The input requirement set `V(q) = {z ≥ 0 : f(z) ≥ q}`, the
constraint set of the cost minimization problem (CMP). -/
def inputReq (f : (Fin n → ℝ) → ℝ) (q : ℝ) : Set (Fin n → ℝ) := {z | 0 ≤ z ∧ q ≤ f z}

/-- **Section 5.C** (MWG, p. 139). The cost function `c(w, q) = min {w·z : z ≥ 0, f(z) ≥ q}`,
the support function of `V(q)` (real-valued; it is the minimum when `V(q) ≠ ∅` and `w ≥ 0`). -/
noncomputable def costFn (f : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (q : ℝ) : ℝ :=
  supportFn (inputReq f q) w

/-- The cost function with values in `[-∞, +∞]`: `+∞` when `q` cannot be produced. -/
noncomputable def costFnE (f : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (q : ℝ) : EReal :=
  supportFnE (inputReq f q) w

/-- **Section 5.C** (MWG, p. 139). The conditional factor demand correspondence `z(w, q)`. -/
def condDemand (f : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (q : ℝ) : Set (Fin n → ℝ) :=
  supportArgmin (inputReq f q) w

theorem inputReq_subset_nonneg (f : (Fin n → ℝ) → ℝ) (q : ℝ) :
    inputReq f q ⊆ {z | 0 ≤ z} := fun _ hz => hz.1

theorem dot_nonneg_of_nonneg {w z : Fin n → ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ w ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)

/-- Costs are bounded below by `0` on `V ⊆ ℝ^n_+` for `w ≥ 0`. -/
theorem bddBelow_of_subset_nonneg {V : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z})
    {w : Fin n → ℝ} (hw : 0 ≤ w) : BddBelow ((fun z => w ⬝ᵥ z) '' V) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact dot_nonneg_of_nonneg hw (hV hz)⟩

/-! ### Results for an arbitrary input requirement set `V ⊆ ℝ^n_+` -/

/-- Homogeneity of degree one in `w`. -/
theorem vcost_smul (V : Set (Fin n → ℝ)) (w : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    supportFn V (α • w) = α * supportFn V w :=
  supportFn_smul V w hα

/-- Monotonicity in the requirement: a smaller `V` costs more. -/
theorem vcost_mono {V V' : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z}) (hsub : V' ⊆ V)
    (hne : V'.Nonempty) {w : Fin n → ℝ} (hw : 0 ≤ w) : supportFn V w ≤ supportFn V' w :=
  csInf_le_csInf (bddBelow_of_subset_nonneg hV hw) (hne.image _) (Set.image_mono hsub)

/-- Concavity in `w` on `ℝ^n_+`. -/
theorem vcost_concaveOn {V : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z}) (hne : V.Nonempty) :
    ConcaveOn ℝ {w : Fin n → ℝ | 0 ≤ w} (supportFn V) :=
  (supportFn_concaveOn hne).subset (fun _ hw => bddBelow_of_subset_nonneg hV hw)
    (fun x hx y hy a b ha hb _ =>
      show 0 ≤ a • x + b • y from add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy))

/-- Duality for input requirement sets: if `V ⊆ ℝ^n_+` is closed, convex and upward closed (free
disposal of inputs), then `z ∈ V` iff `w·z ≥ μ_V(w)` for every `w ≫ 0`. -/
theorem vcost_iii {V : Set (Fin n → ℝ)} (hcl : IsClosed V) (hc : Convex ℝ V)
    (hup : ∀ z ∈ V, ∀ z', z ≤ z' → z' ∈ V) (hV : V ⊆ {z | 0 ≤ z}) (z : Fin n → ℝ) :
    z ∈ V ↔ ∀ w : Fin n → ℝ, StrictlyPositive w → supportFnE V w ≤ ((w ⬝ᵥ z : ℝ) : EReal) := by
  constructor
  · intro hz w _
    exact iInf₂_le z hz
  · intro h
    by_contra hz
    rcases V.eq_empty_or_nonempty with hV0 | hne
    · have := h 1 (fun _ => one_pos)
      rw [hV0] at this
      simp [supportFnE] at this
    obtain ⟨q, c, hqz, hqV⟩ := separation_section_3_F hcl hc hz
    have hq0 : 0 ≤ q := by
      intro l
      by_contra hl0
      have hl : q l < 0 := not_le.mp hl0
      obtain ⟨v, hv⟩ := hne
      set t := (|c| + |q ⬝ᵥ v| + 1) / (-q l) with ht
      have htpos : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have hmem : v + t • Pi.single l 1 ∈ V :=
        hup v hv _ (le_add_of_nonneg_right (smul_nonneg htpos (Pi.single_nonneg.mpr zero_le_one)))
      have := hqV _ hmem
      rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at this
      have h2 : t * q l = -(|c| + |q ⬝ᵥ v| + 1) := by
        rw [ht, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hl.ne, mul_one]
      rw [h2] at this
      linarith [neg_abs_le c, le_abs_self (q ⬝ᵥ v)]
    set s := ∑ i, |z i| with hs
    set ε := (c - q ⬝ᵥ z) / (2 * (s + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    set w := q + ε • (1 : Fin n → ℝ) with hw
    have hwpos : StrictlyPositive w := fun l => by
      simp only [hw, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      have hql : 0 ≤ q l := hq0 l
      linarith
    have hlow : (c : EReal) ≤ supportFnE V w := by
      refine le_iInf₂ fun v hv => EReal.coe_le_coe_iff.mpr ?_
      have h1 := hqV v hv
      have h2 : 0 ≤ ε • (1 : Fin n → ℝ) ⬝ᵥ v :=
        dot_nonneg_of_nonneg (smul_nonneg hεpos.le (fun _ => zero_le_one)) (hV hv)
      rw [hw, add_dotProduct]
      linarith
    have hup' := hlow.trans (h w hwpos)
    have h3 := EReal.coe_le_coe_iff.mp hup'
    rw [hw, add_dotProduct, smul_dotProduct, smul_eq_mul] at h3
    have h4 : (1 : Fin n → ℝ) ⬝ᵥ z ≤ s := by
      simp only [dotProduct, Pi.one_apply, one_mul, hs]
      exact Finset.sum_le_sum fun i _ => le_abs_self (z i)
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
    have h5 : ε * (s + 1) = (c - q ⬝ᵥ z) / 2 := by
      rw [hε]
      field_simp
    nlinarith

/-- Homogeneity of degree zero of the minimizers in `w`. -/
theorem vdemand_smul (V : Set (Fin n → ℝ)) (w : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    supportArgmin V (α • w) = supportArgmin V w := by
  ext z
  simp only [supportArgmin, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun y hy => le_of_mul_le_mul_left (h y hy) hα⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun y hy => mul_le_mul_of_nonneg_left (h y hy) hα.le⟩

/-- Convexity of the set of minimizers for convex `V`. -/
theorem vdemand_convex {V : Set (Fin n → ℝ)} (hc : Convex ℝ V) (w : Fin n → ℝ) :
    Convex ℝ (supportArgmin V w) := by
  rintro y ⟨hy, hmin⟩ y' ⟨hy', hmin'⟩ a b ha hb hab
  refine ⟨hc hy hy' ha hb hab, fun z hz => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hmin z hz
  have h2 := hmin' z hz
  calc a * w ⬝ᵥ y + b * w ⬝ᵥ y' ≤ a * w ⬝ᵥ z + b * w ⬝ᵥ z :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = w ⬝ᵥ z := by rw [← add_mul, hab, one_mul]

/-- At most one minimizer for strictly convex `V` and `w ≠ 0`. -/
theorem vdemand_strict {V : Set (Fin n → ℝ)} (hsc : StrictConvex ℝ V) {w : Fin n → ℝ}
    (hw : w ≠ 0) : (supportArgmin V w).Subsingleton := by
  intro y hy y' hy'
  by_contra hne
  have hint := hsc hy.1 hy'.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  set m := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'
  have hnhds : V ∈ 𝓝 m := mem_interior_iff_mem_nhds.mp hint
  have hg : Continuous fun t : ℝ => m - t • w := by fun_prop
  have hpre := hg.continuousAt (x := 0) (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hin : m - (ε / 2) • w ∈ V := hball hmem
  have hle := hy.2 _ hin
  have hle' := hy'.2 y hy.1
  have hle'' := hy.2 y' hy'.1
  have hww : 0 < w ⬝ᵥ w := by
    have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    exact lt_of_le_of_ne h0 (Ne.symm fun h => hw (dotProduct_self_eq_zero.mp h))
  simp only [m, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
  nlinarith

/-- **Danskin's lemma** for a compact set with a unique minimizer: if `K` is compact and `x̄` is
the unique minimizer of `p̄·x` on `K`, then `μ_K` is differentiable at `p̄` with gradient `x̄`
(no convexity needed). -/
theorem supportFn_hasFDerivAt_of_compact {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p x : Fin n → ℝ} (hx : x ∈ supportArgmin K p) (huniq : ∀ y ∈ supportArgmin K p, y = x) :
    HasFDerivAt (supportFn K) (dualityDotCLM x) p := by
  have hbdd : ∀ q : Fin n → ℝ, BddBelow ((fun y => q ⬝ᵥ y) '' K) := fun q =>
    (hK.image (by fun_prop : Continuous fun y => q ⬝ᵥ y)).isBounded.bddBelow
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hRx : ‖x‖ ≤ R := hR x hx.1
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / (n + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  -- the far part of `K` is compact; its minimal excess cost is positive
  set Kf := K ∩ {y | ε' ≤ ‖y - x‖} with hKf
  have hKfc : IsCompact Kf :=
    hK.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨η, hηpos, hη⟩ : ∃ η > 0, ∀ y ∈ Kf, p ⬝ᵥ x + η ≤ p ⬝ᵥ y := by
    rcases Kf.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (Set.notMem_empty _)⟩
    obtain ⟨y0, hy0, hmin⟩ := hKfc.exists_isMinOn hne
      (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
    have hlt : p ⬝ᵥ x < p ⬝ᵥ y0 := by
      rcases (hx.2 y0 hy0.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have := huniq y0 ⟨hy0.1, fun z hz => h ▸ hx.2 z hz⟩
        have h3 : ε' ≤ ‖y0 - x‖ := hy0.2
        rw [this, sub_self, norm_zero] at h3
        linarith
    refine ⟨p ⬝ᵥ y0 - p ⬝ᵥ x, by linarith, fun y hy => ?_⟩
    have := hmin hy
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hball : ∀ᶠ q in 𝓝 p, ‖q - p‖ * (n * (2 * R)) ≤ η := by
    have hc : Tendsto (fun q : Fin n → ℝ => ‖q - p‖ * (n * (2 * R))) (𝓝 p) (𝓝 0) := by
      have : Tendsto (fun q : Fin n → ℝ => ‖q - p‖) (𝓝 p) (𝓝 0) := tendsto_norm_sub_self p
      simpa using this.mul_const (n * (2 * R))
    exact hc.eventually (eventually_le_nhds hηpos)
  filter_upwards [hball] with q hq
  have hup : supportFn K q ≤ q ⬝ᵥ x := supportFn_le (hbdd q) hx.1
  have hlow : supportFn K p + x ⬝ᵥ (q - p) - ε * ‖q - p‖ ≤ supportFn K q := by
    apply le_supportFn ⟨x, hx.1⟩
    intro y hy
    rw [supportFn_eq_of_mem_argmin hx]
    have hdot := duality_abs_dotProduct_le (q - p) (y - x)
    have hyx : ‖y - x‖ ≤ 2 * R := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ 2 * R := by linarith [hR y hy]
    have hkey : q ⬝ᵥ y = p ⬝ᵥ x + x ⬝ᵥ (q - p) + (p ⬝ᵥ y - p ⬝ᵥ x) + (q - p) ⬝ᵥ (y - x) := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm x q, dotProduct_comm x p]
      ring
    rw [hkey]
    have hpy := hx.2 y hy
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hqp := norm_nonneg (q - p)
    by_cases hfar : ε' ≤ ‖y - x‖
    · have h1 := hη y ⟨hy, hfar⟩
      have h2 : |(q - p) ⬝ᵥ (y - x)| ≤ η := by
        calc |(q - p) ⬝ᵥ (y - x)| ≤ n * (‖q - p‖ * ‖y - x‖) := hdot
          _ ≤ n * (‖q - p‖ * (2 * R)) := by gcongr
          _ ≤ η := by linarith
      have := neg_abs_le ((q - p) ⬝ᵥ (y - x))
      nlinarith [mul_nonneg hε.le hqp]
    · rw [not_le] at hfar
      have h2 : |(q - p) ⬝ᵥ (y - x)| ≤ ε * ‖q - p‖ := by
        calc |(q - p) ⬝ᵥ (y - x)| ≤ n * (‖q - p‖ * ‖y - x‖) := hdot
          _ ≤ n * (‖q - p‖ * ε') := by gcongr
          _ ≤ ε * ‖q - p‖ := by
            rw [hε']
            have : (n : ℝ) * (‖q - p‖ * (ε / (n + 1))) = ε * ‖q - p‖ * (n / (n + 1)) := by
              field_simp
            rw [this]
            have hfrac : (n : ℝ) / (n + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            calc ε * ‖q - p‖ * (n / (n + 1)) ≤ ε * ‖q - p‖ * 1 :=
                  mul_le_mul_of_nonneg_left hfrac (mul_nonneg hε.le hqp)
              _ = ε * ‖q - p‖ := mul_one _
      have := neg_abs_le ((q - p) ⬝ᵥ (y - x))
      linarith
  rw [dualityDotCLM_apply, Real.norm_eq_abs, abs_le]
  have hsp : supportFn K p = p ⬝ᵥ x := supportFn_eq_of_mem_argmin hx
  have hxq : x ⬝ᵥ (q - p) = q ⬝ᵥ x - p ⬝ᵥ x := by
    rw [dotProduct_sub, dotProduct_comm x q, dotProduct_comm x p]
  have := mul_nonneg hε.le (norm_nonneg (q - p))
  constructor <;> linarith

/-- **Shephard's lemma** for an input requirement set, without convexity: if `V ⊆ ℝ^n_+` is
closed, `w̄ ≫ 0` and `z̄` is the unique cost-minimizing input vector at `w̄`, then `μ_V` is
differentiable at `w̄` with gradient `z̄`. -/
theorem vcost_shephard {V : Set (Fin n → ℝ)} (hcl : IsClosed V) (hV : V ⊆ {z | 0 ≤ z})
    {w z : Fin n → ℝ} (hw : StrictlyPositive w) (hz : supportArgmin V w = {z}) :
    HasFDerivAt (supportFn V) (dualityDotCLM z) w := by
  have hzm : z ∈ supportArgmin V w := by rw [hz]; rfl
  set M := 4 * (w ⬝ᵥ z) + 1 with hM
  set K := V ∩ {y | w ⬝ᵥ y ≤ M} with hK
  have hwz : 0 ≤ w ⬝ᵥ z := dot_nonneg_of_nonneg (fun i => (hw i).le) (hV hzm.1)
  have hzK : z ∈ K := ⟨hzm.1, show w ⬝ᵥ z ≤ M by rw [hM]; linarith⟩
  -- `K` is compact
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hKc : IsCompact K := by
    set R := ∑ j, M / w j with hR
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg hM0 (hw j).le
    apply (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset
    · exact hcl.inter (isClosed_le (by fun_prop) continuous_const)
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      intro i
      have hy0 : 0 ≤ y := hV hy.1
      have hyi : 0 ≤ y i := hy0 i
      have hyM : w ⬝ᵥ y ≤ M := hy.2
      rw [Real.norm_eq_abs, abs_of_nonneg hyi]
      have h1 : w i * y i ≤ w ⬝ᵥ y :=
        Finset.single_le_sum (f := fun j => w j * y j)
          (fun j _ => mul_nonneg (hw j).le (hy0 j)) (Finset.mem_univ i)
      have h2 : y i ≤ M / w i := by
        rw [le_div_iff₀ (hw i)]
        linarith
      have h3 : M / w i ≤ R :=
        Finset.single_le_sum (f := fun j => M / w j)
          (fun j _ => div_nonneg hM0 (hw j).le) (Finset.mem_univ i)
      linarith
  -- the minimizer on `K` is unique
  have hzK' : z ∈ supportArgmin K w := ⟨hzK, fun y hy => hzm.2 y hy.1⟩
  have huniqK : ∀ y ∈ supportArgmin K w, y = z := by
    intro y hy
    have : y ∈ supportArgmin V w := by
      refine ⟨hy.1.1, fun v hv => ?_⟩
      exact (hy.2 z hzK).trans (hzm.2 v hv)
    rw [hz] at this
    exact this
  have hdK := supportFn_hasFDerivAt_of_compact hKc hzK' huniqK
  -- `μ_V = μ_K` near `w`
  have hnear : ∀ᶠ q in 𝓝 w, ∀ i, w i / 2 ≤ q i ∧ q i ≤ 2 * w i := by
    rw [eventually_all]
    intro i
    have hc : Continuous fun q : Fin n → ℝ => q i := continuous_apply i
    have h1 : ∀ᶠ q in 𝓝 w, w i / 2 < q i :=
      hc.continuousAt.eventually (eventually_gt_nhds (by linarith [hw i]))
    have h2 : ∀ᶠ q in 𝓝 w, q i < 2 * w i :=
      hc.continuousAt.eventually (eventually_lt_nhds (by linarith [hw i]))
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1.le, hq2.le⟩
  have heq : supportFn V =ᶠ[𝓝 w] supportFn K := by
    filter_upwards [hnear] with q hq
    have hq0 : 0 ≤ q := fun i => show (0 : ℝ) ≤ q i by linarith [hw i, (hq i).1]
    apply le_antisymm
    · exact vcost_mono hV Set.inter_subset_left ⟨z, hzK⟩ hq0
    · apply le_csInf (Set.Nonempty.image (fun y => q ⬝ᵥ y) ⟨z, hzm.1⟩)
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvK : w ⬝ᵥ v ≤ M
      · exact supportFn_le (bddBelow_of_subset_nonneg
          (fun y hy => hV hy.1) hq0) ⟨hv, hvK⟩
      · rw [not_le] at hvK
        have hv0 := hV hv
        have h1 : w ⬝ᵥ v ≤ 2 * (q ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            have hvi : 0 ≤ v i := hv0 i
            nlinarith [(hq i).1]
        have h2 : q ⬝ᵥ z ≤ 2 * (w ⬝ᵥ z) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            have hzi : 0 ≤ z i := hV hzm.1 i
            nlinarith [(hq i).2]
        have h3 := supportFn_le (bddBelow_of_subset_nonneg
          (fun y hy => hV hy.1) hq0) hzK
        linarith
  exact hdK.congr_of_eventuallyEq heq

/-- The law of demand for minimizers: `(w - w')·(z - z') ≤ 0`. -/
theorem vdemand_law {V : Set (Fin n → ℝ)} {w w' z z' : Fin n → ℝ}
    (hz : z ∈ supportArgmin V w) (hz' : z' ∈ supportArgmin V w') :
    (w - w') ⬝ᵥ (z - z') ≤ 0 := by
  have h1 := hz.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith

/-- Derivative properties of a single-valued minimizer selection: if `V ⊆ ℝ^n_+` is closed,
`w̄ ≫ 0`, `supportArgmin V w = {zs w}` for `w` near `w̄` and `zs` has derivative `D` at `w̄`,
then `D = D²μ_V(w̄)`, `D` is symmetric and negative semidefinite, and `D w̄ = 0`. -/
theorem vdemand_derivative {V : Set (Fin n → ℝ)} (hcl : IsClosed V) (hV : V ⊆ {z | 0 ≤ z})
    {zs : (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℝ} (hw : StrictlyPositive w)
    (hzs : ∀ᶠ q in 𝓝 w, supportArgmin V q = {zs q})
    {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hD : HasFDerivAt zs D w) :
    hessianMatrix (supportFn V) w = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ NegSemidef (jacobian D) ∧ D w = 0 := by
  have hpos : ∀ᶠ q in 𝓝 w, StrictlyPositive q := relations_eventually_strictlyPositive hw
  have hgrad : ∀ᶠ q in 𝓝 w, HasFDerivAt (supportFn V) (dualityDotCLM (zs q)) q := by
    filter_upwards [hzs, hpos] with q hq hqpos
    exact vcost_shephard hcl hV hqpos hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun q => gradientVec (fderiv ℝ (supportFn V) q)) =ᶠ[𝓝 w] zs := by
      filter_upwards [hgrad] with q hq
      rw [hq.fderiv, gradientVec_dualityDotCLM]
    rw [hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]
  · have h1 : ∀ᶠ q in 𝓝 w, HasFDerivAt (supportFn V) (dualityDotLin (zs q)) q := by
      filter_upwards [hgrad] with q hq
      rwa [dualityDotLin_apply]
    have h2 : HasFDerivAt (fun q => dualityDotLin (zs q)) (dualityDotLin.comp D) w :=
      dualityDotLin.hasFDerivAt.comp w hD
    intro i j
    have := second_derivative_symmetric_of_eventually h1 h2 (Pi.single j 1) (Pi.single i 1)
    simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
      dotProduct_single, mul_one] at this
    simpa [jacobian] using this
  · intro v
    rw [jacobian_mulVec]
    set γ : ℝ → Fin n → ℝ := fun t => w + t • v with hγ
    have hγd : HasDerivAt γ v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
      simp only [id, one_smul] at h
      exact h
    have hγ0 : γ 0 = w := by simp [γ]
    have hcomp : HasDerivAt (fun t => zs (γ t)) (D v) 0 := by
      have hD' := hD
      rw [← hγ0] at hD'
      exact hD'.comp_hasDerivAt 0 hγd
    have hg : HasDerivAt (fun t => ∑ l, v l * zs (γ t) l) (∑ l, v l * D v l) 0 :=
      HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (v l)
    apply hasDerivAt_nonpos_of_right_le hg
    have hcont : Tendsto γ (𝓝[>] 0) (𝓝 w) := by
      rw [← hγ0]
      exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually hzs, self_mem_nhdsWithin] with t ht htpos
    have hm1 : zs (γ t) ∈ supportArgmin V (γ t) := by rw [ht]; rfl
    have hm2 : zs w ∈ supportArgmin V w := by rw [hzs.self_of_nhds]; rfl
    have hlaw := vdemand_law hm1 hm2
    have hsub : γ t - w = t • v := by simp [γ]
    rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
    have : v ⬝ᵥ zs (γ t) - v ⬝ᵥ zs w ≤ 0 := by
      by_contra h
      rw [not_le] at h
      have := mul_pos (show (0 : ℝ) < t from htpos) h
      linarith
    simp only [dotProduct] at this
    simp only [hγ0]
    linarith
  · set γ : ℝ → Fin n → ℝ := fun t => w + t • w with hγ
    have hγd : HasDerivAt γ w 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w
      simp only [id, one_smul] at h
      exact h
    have hγ0 : γ 0 = w := by simp [γ]
    have hcomp : HasDerivAt (fun t => zs (γ t)) (D w) 0 := by
      have hD' := hD
      rw [← hγ0] at hD'
      exact hD'.comp_hasDerivAt 0 hγd
    have hcont : Tendsto γ (𝓝 0) (𝓝 w) := by
      rw [← hγ0]
      exact hγd.continuousAt.tendsto
    have hconst : (fun t => zs (γ t)) =ᶠ[𝓝 0] fun _ => zs w := by
      have : ∀ᶠ t : ℝ in 𝓝 0, -1 < t := lt_mem_nhds (by norm_num)
      filter_upwards [this, hcont.eventually hzs] with t ht hst
      have hpos : 0 < 1 + t := by linarith
      have hγt : γ t = (1 + t) • w := by simp [γ, add_smul]
      rw [hγt, vdemand_smul V w hpos, hzs.self_of_nhds] at hst
      rw [hγt]
      have : zs ((1 + t) • w) ∈ ({zs w} : Set (Fin n → ℝ)) := by rw [hst]; rfl
      exact this
    have h0 : HasDerivAt (fun t => zs (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (zs w)).congr_of_eventuallyEq hconst
    exact hcomp.unique h0

/-! ### Proposition 5.C.2 -/

/-- **Proposition 5.C.2(i)** (MWG, p. 141), first part: `c(·, q)` is homogeneous of degree one
in `w`. -/
theorem proposition_5_C_2_i_hom (f : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (q : ℝ) {α : ℝ}
    (hα : 0 ≤ α) : costFn f (α • w) q = α * costFn f w q :=
  vcost_smul _ w hα

/-- **Proposition 5.C.2(i)** (MWG, p. 141), second part: `c(w, ·)` is nondecreasing in `q`
(where `q'` can be produced and `w ≥ 0`). -/
theorem proposition_5_C_2_i_mono (f : (Fin n → ℝ) → ℝ) {w : Fin n → ℝ} (hw : 0 ≤ w)
    {q q' : ℝ} (hqq : q ≤ q') (hne : (inputReq f q').Nonempty) :
    costFn f w q ≤ costFn f w q' :=
  vcost_mono (inputReq_subset_nonneg f q) (fun _ hz => ⟨hz.1, hqq.trans hz.2⟩) hne hw

/-- **Proposition 5.C.2(ii)** (MWG, p. 141): `c(·, q)` is concave in `w` on `ℝ^n_+`. -/
theorem proposition_5_C_2_ii (f : (Fin n → ℝ) → ℝ) {q : ℝ} (hne : (inputReq f q).Nonempty) :
    ConcaveOn ℝ {w : Fin n → ℝ | 0 ≤ w} (fun w => costFn f w q) :=
  vcost_concaveOn (inputReq_subset_nonneg f q) hne

theorem continuous_extendVec_neg (q : ℝ) :
    Continuous fun z : Fin n → ℝ => extendVec (-z) q := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [extendVec, Fin.snoc_last]
    exact continuous_const
  · simp only [extendVec, Fin.snoc_castSucc, Pi.neg_apply]
    exact (continuous_apply j).neg

/-- The input requirement set is the section of the production set at output `q`. -/
theorem inputReq_eq_section (f : (Fin n → ℝ) → ℝ) (q : ℝ) :
    inputReq f q = {z | extendVec (-z) q ∈ singleOutputSet f} := by
  ext z
  exact mem_singleOutputSet.symm

theorem isClosed_inputReq {f : (Fin n → ℝ) → ℝ} (hcl : IsClosed (singleOutputSet f)) (q : ℝ) :
    IsClosed (inputReq f q) := by
  rw [inputReq_eq_section]
  exact hcl.preimage (continuous_extendVec_neg q)

theorem upward_inputReq {f : (Fin n → ℝ) → ℝ} (hfd : FreeDisposal (singleOutputSet f)) (q : ℝ) :
    ∀ z ∈ inputReq f q, ∀ z', z ≤ z' → z' ∈ inputReq f q := by
  intro z hz z' hzz
  rw [inputReq_eq_section] at hz ⊢
  apply hfd _ hz
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendVec]
  · simp only [extendVec, Fin.snoc_castSucc, Pi.neg_apply, neg_le_neg_iff]
    exact hzz j

/-- **Proposition 5.C.2(iii)** (MWG, p. 141). If `Y` is closed with free disposal and every
`{z ≥ 0 : f(z) ≥ q}` is convex, then `Y = {(-z, q) : w·z ≥ c(w, q) for all w ≫ 0}` (with
`c(w, q) = +∞` when `q` cannot be produced). -/
theorem proposition_5_C_2_iii {f : (Fin n → ℝ) → ℝ} (hcl : IsClosed (singleOutputSet f))
    (hfd : FreeDisposal (singleOutputSet f)) (hc : ∀ q, Convex ℝ (inputReq f q)) :
    singleOutputSet f = {y | ∀ w : Fin n → ℝ, StrictlyPositive w →
      costFnE f w (y (Fin.last n)) ≤ ((w ⬝ᵥ inputsOf y : ℝ) : EReal)} := by
  ext y
  have hy : y ∈ singleOutputSet f ↔ inputsOf y ∈ inputReq f (y (Fin.last n)) := by
    rw [inputReq_eq_section, Set.mem_ofPred_eq, extendVec_inputsOf]
  rw [hy, vcost_iii (isClosed_inputReq hcl _) (hc _) (upward_inputReq hfd _)
    (inputReq_subset_nonneg f _)]
  rfl

/-- **Proposition 5.C.2(iv)** (MWG, p. 141): `z(·, q)` is homogeneous of degree zero in `w`. -/
theorem proposition_5_C_2_iv (f : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (q : ℝ) {α : ℝ}
    (hα : 0 < α) : condDemand f (α • w) q = condDemand f w q :=
  vdemand_smul _ w hα

/-- **Proposition 5.C.2(v)** (MWG, p. 141), first part: if `{z ≥ 0 : f(z) ≥ q}` is convex,
`z(w, q)` is convex. -/
theorem proposition_5_C_2_v_convex {f : (Fin n → ℝ) → ℝ} {q : ℝ} (hc : Convex ℝ (inputReq f q))
    (w : Fin n → ℝ) : Convex ℝ (condDemand f w q) :=
  vdemand_convex hc w

/-- **Proposition 5.C.2(v)** (MWG, p. 141), second part: if `{z ≥ 0 : f(z) ≥ q}` is strictly
convex, `z(w, q)` has at most one element (`w ≠ 0`). -/
theorem proposition_5_C_2_v_strict {f : (Fin n → ℝ) → ℝ} {q : ℝ}
    (hsc : StrictConvex ℝ (inputReq f q)) {w : Fin n → ℝ} (hw : w ≠ 0) :
    (condDemand f w q).Subsingleton :=
  vdemand_strict hsc hw

/-- **Proposition 5.C.2(vi), Shephard's lemma** (MWG, p. 141). If `Y` is closed, `w̄ ≫ 0` and
`z(w̄, q) = {z̄}`, then `c(·, q)` is differentiable at `w̄` with `∇_w c(w̄, q) = z̄`. No
convexity is needed. -/
theorem proposition_5_C_2_vi {f : (Fin n → ℝ) → ℝ} (hcl : IsClosed (singleOutputSet f))
    {w z : Fin n → ℝ} {q : ℝ} (hw : StrictlyPositive w) (hz : condDemand f w q = {z}) :
    HasFDerivAt (fun w => costFn f w q) (dualityDotCLM z) w :=
  vcost_shephard (isClosed_inputReq hcl q) (inputReq_subset_nonneg f q) hw hz

/-- **Proposition 5.C.2(vii)** (MWG, p. 141). If `Y` is closed, `w̄ ≫ 0`, `z(w, q) = {zs w}` for
`w` near `w̄` and `zs` has derivative `D` at `w̄`, then `D_w z(w̄, q) = D²_w c(w̄, q)`, symmetric
and negative semidefinite, with `D_w z(w̄, q) w̄ = 0`. -/
theorem proposition_5_C_2_vii {f : (Fin n → ℝ) → ℝ} (hcl : IsClosed (singleOutputSet f))
    {q : ℝ} {zs : (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℝ} (hw : StrictlyPositive w)
    (hzs : ∀ᶠ v in 𝓝 w, condDemand f v q = {zs v})
    {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hD : HasFDerivAt zs D w) :
    hessianMatrix (fun w => costFn f w q) w = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ NegSemidef (jacobian D) ∧ D w = 0 :=
  vdemand_derivative (isClosed_inputReq hcl q) (inputReq_subset_nonneg f q) hw hzs hD

/-- If `f` is homogeneous of degree one on `ℝ^n_+`, `V(αq) = αV(q)` for `α > 0`. -/
theorem inputReq_smul {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → f (α • z) = α * f z) {α : ℝ} (hα : 0 < α)
    (q : ℝ) : inputReq f (α * q) = (fun z => α • z) '' inputReq f q := by
  ext z
  constructor
  · rintro ⟨hz, hq⟩
    refine ⟨α⁻¹ • z, ⟨smul_nonneg (inv_nonneg.mpr hα.le) hz, ?_⟩, ?_⟩
    · rw [hf z hz α⁻¹ (inv_pos.mpr hα)]
      rw [← mul_le_mul_iff_of_pos_left hα, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      exact hq
    · simp only [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  · rintro ⟨z', ⟨hz', hq⟩, rfl⟩
    exact ⟨smul_nonneg hα.le hz', by rw [hf z' hz' α hα]; exact mul_le_mul_of_nonneg_left hq hα.le⟩

/-- **Proposition 5.C.2(viii)** (MWG, p. 141) and **Exercise 5.C.3** (p. 161). If `f` is
homogeneous of degree one, `c(w, ·)` and `z(w, ·)` are homogeneous of degree one in `q`:
`c(w, αq) = αc(w, q)` and `z(w, αq) = αz(w, q)` for `α > 0`. -/
theorem proposition_5_C_2_viii {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ z : Fin n → ℝ, 0 ≤ z → ∀ α : ℝ, 0 < α → f (α • z) = α * f z) (w : Fin n → ℝ)
    (q : ℝ) {α : ℝ} (hα : 0 < α) :
    costFn f w (α * q) = α * costFn f w q ∧
      condDemand f w (α * q) = (fun z => α • z) '' condDemand f w q := by
  have hV := inputReq_smul hf hα q
  constructor
  · unfold costFn supportFn
    rw [hV, Set.image_image]
    have : (fun z => w ⬝ᵥ (α • z)) = fun z => α * (w ⬝ᵥ z) := by
      funext z
      rw [dotProduct_smul, smul_eq_mul]
    rw [this, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hα.le]
    congr 1
    ext t
    simp [Set.mem_smul_set]
  · unfold condDemand supportArgmin
    rw [hV]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨z', hz', rfl⟩, h⟩
      refine ⟨z', ⟨hz', fun y hy => ?_⟩, rfl⟩
      have := h (α • y) ⟨y, hy, rfl⟩
      simp only [dotProduct_smul, smul_eq_mul] at this
      exact le_of_mul_le_mul_left this hα
    · rintro ⟨z', ⟨hz', h⟩, rfl⟩
      refine ⟨⟨z', hz', rfl⟩, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h x hx) hα.le

/-- **Proposition 5.C.2(ix)** (MWG, p. 141) and **Exercise 5.C.3** (p. 161). If `f` is concave
on `ℝ^n_+`, then `c(w, ·)` is convex on the set of producible output levels (`w ≥ 0`); in
particular marginal costs are nondecreasing. -/
theorem proposition_5_C_2_ix {f : (Fin n → ℝ) → ℝ} (hf : ConcaveOn ℝ {z : Fin n → ℝ | 0 ≤ z} f)
    {w : Fin n → ℝ} (hw : 0 ≤ w) :
    ConvexOn ℝ {q : ℝ | (inputReq f q).Nonempty} (fun q => costFn f w q) := by
  have hconvQ : Convex ℝ {q : ℝ | (inputReq f q).Nonempty} := by
    rintro q ⟨z, hz⟩ q' ⟨z', hz'⟩ a b ha hb hab
    refine ⟨a • z + b • z', add_nonneg (smul_nonneg ha hz.1) (smul_nonneg hb hz'.1), ?_⟩
    have := hf.2 hz.1 hz'.1 ha hb hab
    simp only [smul_eq_mul] at this ⊢
    nlinarith [hz.2, hz'.2]
  refine ⟨hconvQ, fun q hq q' hq' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hne : (inputReq f (a * q + b * q')).Nonempty := hconvQ hq hq' ha hb hab
  -- for any `z ∈ V(q)`, `z' ∈ V(q')`, the mixture is in `V(aq + bq')`
  have key : ∀ z ∈ inputReq f q, ∀ z' ∈ inputReq f q',
      costFn f w (a * q + b * q') ≤ a * (w ⬝ᵥ z) + b * (w ⬝ᵥ z') := by
    intro z hz z' hz'
    have hmem : a • z + b • z' ∈ inputReq f (a * q + b * q') := by
      refine ⟨add_nonneg (smul_nonneg ha hz.1) (smul_nonneg hb hz'.1), ?_⟩
      have := hf.2 hz.1 hz'.1 ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hz.2, hz'.2]
    have := supportFn_le (bddBelow_of_subset_nonneg (inputReq_subset_nonneg f _) hw) hmem
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  -- take infima
  have hb1 := bddBelow_of_subset_nonneg (inputReq_subset_nonneg f q) hw
  have hb2 := bddBelow_of_subset_nonneg (inputReq_subset_nonneg f q') hw
  by_contra hlt
  rw [not_le] at hlt
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · set d := costFn f w (a * q + b * q') - (a * costFn f w q + b * costFn f w q')
      have hd : 0 < d := by simp only [d]; linarith
      obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := exists_lt_of_csInf_lt (hq.image _)
        (show costFn f w q < costFn f w q + d / (2 * a) by
          have : 0 < d / (2 * a) := by positivity
          linarith)
      obtain ⟨_, ⟨z', hz', rfl⟩, hzlt'⟩ := exists_lt_of_csInf_lt (hq'.image _)
        (show costFn f w q' < costFn f w q' + d / (2 * b) by
          have : 0 < d / (2 * b) := by positivity
          linarith)
      have h1 := key z hz z' hz'
      have e1 : a * (d / (2 * a)) = d / 2 := by field_simp
      have e2 : b * (d / (2 * b)) = d / 2 := by field_simp
      have m1 := mul_lt_mul_of_pos_left hzlt ha'
      have m2 := mul_lt_mul_of_pos_left hzlt' hb'
      simp only [mul_add] at m1 m2
      simp only [d] at e1 e2
      nlinarith
    · subst hb'
      have ha1 : a = 1 := by linarith
      subst ha1
      simp at hlt
  · subst ha'
    have hb1' : b = 1 := by linarith
    subst hb1'
    simp at hlt

/-! ### Exercise 5.C.5 -/

/-- **Exercise 5.C.5** (MWG, p. 161), first part. Property (iii) of Proposition 5.C.2 holds when
`f` is quasiconcave on `ℝ^n_+` (and `Y` is closed with free disposal): quasiconcavity is exactly
convexity of the sets `{z ≥ 0 : f(z) ≥ q}`. -/
theorem exercise_5_C_5_i {f : (Fin n → ℝ) → ℝ} (hcl : IsClosed (singleOutputSet f))
    (hfd : FreeDisposal (singleOutputSet f)) (hq : QuasiconcaveOn ℝ {z : Fin n → ℝ | 0 ≤ z} f) :
    singleOutputSet f = {y | ∀ w : Fin n → ℝ, StrictlyPositive w →
      costFnE f w (y (Fin.last n)) ≤ ((w ⬝ᵥ inputsOf y : ℝ) : EReal)} :=
  proposition_5_C_2_iii hcl hfd fun q => by
    have := hq q
    have heq : inputReq f q = {z ∈ {z : Fin n → ℝ | 0 ≤ z} | q ≤ f z} := rfl
    rw [heq]
    exact this

/-- **Exercise 5.C.5** (MWG, p. 161), second part: quasiconcavity is compatible with increasing
returns. `f(z) = (min{z₁, z₂})²` is quasiconcave on `ℝ²_+` and `f(tz) = t²f(z)`, so
`f(tz) > tf(z)` for `t > 1` whenever `f(z) > 0`. -/
theorem exercise_5_C_5_ii :
    QuasiconcaveOn ℝ {z : Fin 2 → ℝ | 0 ≤ z} (fun z => (min (z 0) (z 1)) ^ 2) ∧
      ∀ z : Fin 2 → ℝ, 0 ≤ z → ∀ t : ℝ, 1 < t → 0 < (min (z 0) (z 1)) ^ 2 →
        t * (min (z 0) (z 1)) ^ 2 < (min ((t • z) 0) ((t • z) 1)) ^ 2 := by
  constructor
  · intro r x hx y hy a b ha hb hab
    obtain ⟨hx0, hxr⟩ := hx
    obtain ⟨hy0, hyr⟩ := hy
    refine ⟨show 0 ≤ a • x + b • y from
      add_nonneg (smul_nonneg ha hx0) (smul_nonneg hb hy0), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmx : 0 ≤ min (x 0) (x 1) := le_min (hx0 0) (hx0 1)
    have hmy : 0 ≤ min (y 0) (y 1) := le_min (hy0 0) (hy0 1)
    have hlow : a * min (x 0) (x 1) + b * min (y 0) (y 1) ≤
        min (a * x 0 + b * y 0) (a * x 1 + b * y 1) :=
      le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))
    have hm := min_le_max (a := min (x 0) (x 1)) (b := min (y 0) (y 1))
    rcases le_total (min (x 0) (x 1)) (min (y 0) (y 1)) with hxy | hxy
    · have h1 : min (x 0) (x 1) ≤ a * min (x 0) (x 1) + b * min (y 0) (y 1) := by nlinarith
      calc r ≤ (min (x 0) (x 1)) ^ 2 := hxr
        _ ≤ (a * min (x 0) (x 1) + b * min (y 0) (y 1)) ^ 2 := pow_le_pow_left₀ hmx h1 2
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 2
    · have h1 : min (y 0) (y 1) ≤ a * min (x 0) (x 1) + b * min (y 0) (y 1) := by nlinarith
      calc r ≤ (min (y 0) (y 1)) ^ 2 := hyr
        _ ≤ (a * min (x 0) (x 1) + b * min (y 0) (y 1)) ^ 2 := pow_le_pow_left₀ hmy h1 2
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 2
  · intro z hz t ht hpos
    simp only [Pi.smul_apply, smul_eq_mul]
    have ht0 : 0 ≤ t := by linarith
    rw [← mul_min_of_nonneg _ _ ht0, mul_pow]
    have : t < t ^ 2 := by nlinarith
    nlinarith

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cost representation and identification

Kreps, Proposition 9.24h–i, pp. 225–226. Nonnegative concave homogeneous candidates
produce actual minimizing inputs. Nonnegativity of supporting input vectors is derived
from nonnegativity of the candidate on the whole positive price domain.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice
open scoped Pointwise

variable {k : ℕ}

/-- A supergradient of a nonnegative concave candidate cost has nonnegative coordinates. -/
theorem nonnegative_cost_supergradient {C : (Fin k → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p) {p g : Fin k → ℝ}
    (hp : StrictlyPositive p)
    (hg : ∀ q, StrictlyPositive q → C q ≤ C p + g ⬝ᵥ (q - p)) : 0 ≤ g := by
  intro i
  by_contra hi
  have hgi : g i < 0 := lt_of_not_ge hi
  let t : ℝ := (|C p| + 1) / (-g i)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hgi)
  have hq : StrictlyPositive (p + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hpj := hp j
    nlinarith
  have hbound := hg _ hq
  have hpos := hC _ hq
  rw [add_sub_cancel_left, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hbound
  have htval : t * g i = -(|C p| + 1) := by
    dsimp [t]
    field_simp [ne_of_lt hgi]
  rw [htval] at hbound
  linarith [le_abs_self (C p)]

/-- Proposition 9.24i: every nonnegative concave homogeneous cost candidate is attained
on its recovered closed convex comprehensive input set. -/
theorem proposition_9_24_i {C : (Fin k → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p)
    (hc : ConcaveOn ℝ (posPrices k) C) (hh : HD1OnPos C) :
    IsClosed (recoveredSet C) ∧ Convex ℝ (recoveredSet C) ∧
      (∀ x ∈ recoveredSet C, ∀ y, x ≤ y → y ∈ recoveredSet C) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supportArgmin (recoveredSet C) p).Nonempty ∧ supportFn (recoveredSet C) p = C p := by
  refine ⟨isClosed_recoveredSet C, convex_recoveredSet C,
    fun _ hx _ hxy => recoveredSet_upward hx hxy, ?_⟩
  intro p hp
  obtain ⟨g, hg⟩ := integ_exists_supergradient hc
    (hc.continuousOn (relations_isOpen_strictlyPositive k)) hp
  have hneg : HD1OnPos (-C) := by
    intro q hq a ha
    simp only [Pi.neg_apply, hh q hq a ha, mul_neg]
  have hs : ∀ q, StrictlyPositive q → (-C) p + (-g) ⬝ᵥ (q - p) ≤ (-C) q := by
    intro q hq
    have h := hg q hq
    simp only [Pi.neg_apply, neg_dotProduct]
    linarith
  obtain ⟨heq, _⟩ := homogeneous_subgradient_linear hneg hp hs
  simp only [dotProduct_neg, Pi.neg_apply, neg_inj] at heq
  have hmem : g ∈ recoveredSet C := by
    refine ⟨nonnegative_cost_supergradient hC hp hg, fun q hq => ?_⟩
    have h := hg q hq
    rw [dotProduct_sub, dotProduct_comm g p, heq, dotProduct_comm g q] at h
    linarith
  have hmin : g ∈ supportArgmin (recoveredSet C) p :=
    ⟨hmem, fun x hx => heq ▸ hx.2 p hp⟩
  exact ⟨⟨g, hmin⟩, (supportFn_eq_of_mem_argmin hmin).trans heq⟩

/-- The comprehensive convex hull used in Proposition 9.24h. -/
def ComprehensiveHull (V : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ y ∈ convexHull ℝ V, y ≤ x}

/-- Sign reversal relates the input comprehensive hull to the output disposal hull. -/
theorem comprehensiveHull_eq_neg (V : Set (Fin k → ℝ)) :
    ComprehensiveHull V = -FreeDisposalHull (-V) := by
  ext x
  simp only [Set.mem_neg, FreeDisposalHull, ComprehensiveHull, Set.mem_ofPred_eq,
    convexHull_neg, Set.mem_neg]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨-y, by simpa using hy, neg_le_neg hyx⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨-y, hy, by simpa using neg_le_neg hxy⟩

/-- Closing the comprehensive hull commutes with the same sign reversal. -/
theorem closed_comprehensiveHull_eq_neg (V : Set (Fin k → ℝ)) :
    closure (ComprehensiveHull V) = -ClosedFreeDisposalHull (-V) := by
  rw [comprehensiveHull_eq_neg, ← neg_closure]
  rfl

/-- A comprehensive hull of nonnegative inputs and its closure stay nonnegative. -/
theorem nonnegative_closed_comprehensiveHull {V : Set (Fin k → ℝ)}
    (hV : NonnegativeInputs V) : NonnegativeInputs (closure (ComprehensiveHull V)) := by
  apply closure_minimal _ isClosed_Ici
  rintro x ⟨y, hy, hyx⟩
  have hy0 : 0 ≤ y := convexHull_min hV (convex_Ici (0 : Fin k → ℝ)) hy
  exact hy0.trans hyx

/-- Negating a nonnegative input set gives finite profit at positive prices. -/
theorem finitePositiveProfit_neg_inputs {V : Set (Fin k → ℝ)} (hV : NonnegativeInputs V) :
    FinitePositiveProfit (-V) := by
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : 0 ≤ -z := hV hz
  have hn := dot_nonneg_of_nonneg (fun i => (hp i).le) hz0
  rw [dotProduct_neg] at hn
  linarith

/-- Profit of the sign-reversed input set is the negative of its real cost. -/
theorem profit_neg_inputs (V : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    profit (-V) p = -supportFn V p := by
  rw [profit_eq_neg_supportFn, neg_neg]

/-- Proposition 9.24h: closing the comprehensive convex hull preserves every positive-price cost. -/
theorem proposition_9_24_h_value {V : Set (Fin k → ℝ)} (hV : NonnegativeInputs V)
    (hne : V.Nonempty) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    supportFn (closure (ComprehensiveHull V)) p = supportFn V p := by
  have hne' : (-V).Nonempty := hne.neg
  have hHne : (ClosedFreeDisposalHull (-V)).Nonempty :=
    hne'.mono (subset_closedFreeDisposalHull (-V))
  have hb := finitePositiveProfit_neg_inputs hV p hp
  have heq := profitFn_closedFreeDisposalHull (-V) (fun i => (hp i).le)
  have hbH : BddAbove ((fun z => p ⬝ᵥ z) '' ClosedFreeDisposalHull (-V)) := by
    apply profitFn_lt_top_iff.mp
    rw [heq]
    exact profitFn_lt_top_iff.mpr hb
  rw [profitFn_eq_coe hHne hbH, profitFn_eq_coe hne' hb] at heq
  have heqr : profit (ClosedFreeDisposalHull (-V)) p = profit (-V) p := EReal.coe_injective heq
  rw [profit_neg_inputs] at heqr
  rw [closed_comprehensiveHull_eq_neg, ← neg_neg (supportFn (-ClosedFreeDisposalHull (-V)) p),
    ← profit_eq_neg_supportFn, heqr, neg_neg]

/-- Proposition 9.24h: positive-price costs identify the closed comprehensive hull. -/
theorem proposition_9_24_h_identification {V W : Set (Fin k → ℝ)}
    (hV : NonnegativeInputs V) (hW : NonnegativeInputs W) (hneV : V.Nonempty) (hneW : W.Nonempty) :
    closure (ComprehensiveHull V) = closure (ComprehensiveHull W) ↔
      ∀ p : Fin k → ℝ, StrictlyPositive p → supportFn V p = supportFn W p := by
  constructor
  · intro heq p hp
    rw [← proposition_9_24_h_value hV hneV hp, heq, proposition_9_24_h_value hW hneW hp]
  · intro heq
    rw [closed_comprehensiveHull_eq_neg, closed_comprehensiveHull_eq_neg]
    congr 1
    apply closedFreeDisposalHull_eq_of_positive_profit (p₀ := 1)
    · intro p hp
      rw [profitFn_eq_coe hneV.neg (finitePositiveProfit_neg_inputs hV p hp),
        profitFn_eq_coe hneW.neg (finitePositiveProfit_neg_inputs hW p hp),
        profit_neg_inputs, profit_neg_inputs, heq p hp]
    · exact fun _ => one_pos
    · exact profitFn_lt_top_iff.mpr (finitePositiveProfit_neg_inputs hV 1 (fun _ => one_pos))

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness and Hotelling's lemma

Kreps, Propositions 9.21–9.22, pp. 218–219. Uniqueness is needed only at the
price being differentiated. The production set need not be convex.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Upper hemicontinuity gives continuity of any local selection at a singleton fiber. -/
theorem continuousAt_selection_of_singleton {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] {A : P → Set X} {s : P → X} {p : P}
    (hu : UpperHemicontinuousAt A p) (hs : ∀ᶠ q in 𝓝 p, s q ∈ A q)
    (hone : A p = {s p}) : ContinuousAt s p := by
  rw [continuousAt_def]
  intro U hU
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  have hv := hu.forall_isOpen V hVo (by simpa only [hone, Set.singleton_subset_iff] using hpV)
  filter_upwards [hv, hs] with q hq hsq
  exact hVU (hq hsq)

/-- Closed technologies have a sequentially closed supply graph on the entire price space. -/
theorem supply_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    SequentialUpper (supply Z) := by
  apply parametricMaxima_sequentialUpper (A := fun _ : Fin k → ℝ => Z)
    (F := fun p z => p ⬝ᵥ z)
  · intro p z p₀ zlim _ hz hm
    exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
  · intro p p₀ _ z hz
    exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
  · fun_prop

/-- The locally bounded profit upper sections yield upper hemicontinuity of supply. -/
theorem supply_upperHemicontinuousAt {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    UpperHemicontinuousAt (supply Z) p := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀ hfin
  apply sequentialUpper_upperHemicontinuousAt (supply_sequentialUpper hcl)
    (isCompact_closedBall (0 : Fin k → ℝ) R).isSeqCompact
  filter_upwards [hR] with q hq
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z ⟨hz.1, hz.2 z₀ hz₀⟩

/-- Proposition 9.22: a singleton at one positive price implies differentiability there. -/
theorem proposition_9_22 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {p z : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z))
    (hone : supply Z p = {z}) : HasFDerivAt (profit Z) (dualityDotCLM z) p := by
  classical
  have hz : z ∈ supply Z p := hone ▸ Set.mem_singleton z
  have hne : Z.Nonempty := ⟨z, hz.1⟩
  let s : (Fin k → ℝ) → (Fin k → ℝ) := fun q =>
    if h : (supply Z q).Nonempty then h.choose else z
  have hs : ∀ᶠ q in 𝓝 p, s q ∈ supply Z q := by
    filter_upwards [eventually_eventually_nhds.mpr hfin] with q hq
    have h := supply_nonempty_of_locally_finite hcl hne hq
    simpa only [s, dite_eq_left h] using h.choose_spec
  have hsp : s p = z := by simpa only [hone, Set.mem_singleton_iff] using hs.self_of_nhds
  have hc := continuousAt_selection_of_singleton
    (supply_upperHemicontinuousAt hcl hne hfin)
    hs (hone.trans (by rw [hsp]))
  simpa only [hsp] using hotelling_of_continuousAt hs hc

/-- Corollary 9.21: local finite differentiability determines the sole optimal netput. -/
theorem proposition_9_21 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z))
    (hd : DifferentiableAt ℝ (profit Z) p) :
    ∃ z, supply Z p = {z} ∧ fderiv ℝ (profit Z) p = dualityDotCLM z := by
  have hsupport : supportFn (-Z) = -profit Z := by
    funext q
    rw [Pi.neg_apply, profit_eq_neg_supportFn, neg_neg]
  have hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' (-Z)) :=
    hfin.mono fun q hq => (bddAbove_iff_bddBelow_neg Z q).mp hq
  have hd' : DifferentiableAt ℝ (supportFn (-Z)) p := by rw [hsupport]; exact hd.neg
  obtain ⟨x, hx, hu, hg⟩ := duality_unique_of_differentiable hcl.neg hne.neg ⟨hb, hd'⟩
  have harg : supportArgmin (-Z) p = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hu⟩
  refine ⟨-x, by rw [supply_eq_neg_supportArgmin, harg, Set.neg_singleton], ?_⟩
  have hpderiv : HasFDerivAt (profit Z) (-dualityDotCLM x) p := by
    have h := (hg ▸ hd'.hasFDerivAt).neg
    simpa only [hsupport, neg_neg] using h
  rw [hpderiv.fderiv]
  ext q
  simp [dualityDotCLM_apply]

/-- Proposition 9.22 in equivalence form, with the printed local-finiteness proviso. -/
theorem proposition_9_22_iff {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    DifferentiableAt ℝ (profit Z) p ↔ ∃ z, supply Z p = {z} := by
  constructor
  · intro hd
    obtain ⟨z, hz, _⟩ := proposition_9_21 hcl hne hfin hd
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact (proposition_9_22 hcl hfin hz).differentiableAt

/-- Problem 9.3: Berge's conclusions hold throughout a neighborhood of local finite profit. -/
theorem problem_9_3 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∀ᶠ q in 𝓝 p, (supply Z q).Nonempty ∧ UpperHemicontinuousAt (supply Z) q ∧
      ContinuousAt (profit Z) q := by
  filter_upwards [eventually_eventually_nhds.mpr hfin] with q hq
  exact ⟨supply_nonempty_of_locally_finite hcl hne hq,
    supply_upperHemicontinuousAt hcl hne hq, profit_continuousAt_of_locally_finite hne hq⟩

/-- Proposition 9.9's continuous supply function conclusion. -/
theorem proposition_9_9_singleton {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hrec : RecessionProperty Z) {s : posPrices k → Fin k → ℝ}
    (hs : ∀ p, supply Z p.val = {s p}) : Continuous s := by
  have hne : Z.Nonempty := by
    let p : posPrices k := ⟨1, fun _ => one_pos⟩
    exact ⟨s p, (show s p ∈ supply Z p.val from hs p ▸ Set.mem_singleton _).1⟩
  obtain ⟨_, hu, hb, _⟩ := proposition_9_9 hcl hne hrec
  have heq : (fun p : posPrices k => supply Z p.val) = fun p => {s p} := funext hs
  rw [heq] at hu hb
  exact continuous_of_singleton_correspondence hu hb

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity and derivatives of input costs

Kreps, Proposition 9.24g,j, pp. 225–226. Positive prices and nonnegative inputs
supply the needed local compactness. No convexity assumption enters the envelope result.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Proposition 9.24g: nonempty optimal input sets, a closed graph and continuous cost. -/
theorem proposition_9_24_g {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) :
    (∀ p : posPrices k, (supportArgmin V p.val).Nonempty) ∧
      SequentialUpper (fun p : posPrices k => supportArgmin V p.val) ∧
      Continuous (fun p : posPrices k => supportFn V p.val) := by
  refine ⟨fun p => proposition_9_24_b hcl hV hne p.property, ?_, ?_⟩
  · intro p x p₀ x₀ hp hx hm
    have hmem : x₀ ∈ V := hcl.mem_of_tendsto hx (Eventually.of_forall fun n => (hm n).1)
    refine ⟨hmem, fun y hy => ?_⟩
    have hpv := continuous_subtype_val.continuousAt.tendsto.comp hp
    have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds hx))
      (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun n => (hm n).2 y hy)
  · have hc : ConcaveOn ℝ (posPrices k) (supportFn V) :=
      (vcost_concaveOn hV hne).subset (fun _ hp i => (hp i).le)
        (exp_convex_strictlyPositive k)
    exact (hc.continuousOn (relations_isOpen_strictlyPositive k)).domRestrict

/-- Proposition 9.24j, converse: differentiability determines the unique minimizing input. -/
theorem proposition_9_24_j_converse {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (hd : DifferentiableAt ℝ (supportFn V) p) :
    ∃ x, supportArgmin V p = {x} ∧ fderiv ℝ (supportFn V) p = dualityDotCLM x := by
  have hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' V) := by
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    exact bddBelow_of_subset_nonneg hV (fun i => (hq i).le)
  obtain ⟨x, hx, hu, hg⟩ := duality_unique_of_differentiable hcl hne ⟨hb, hd⟩
  exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hu⟩, hg⟩

/-- The pointwise equivalence also yields the equivalence on any open positive-price region. -/
theorem proposition_9_24_j_iff {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) :
    DifferentiableAt ℝ (supportFn V) p ↔ ∃ x, supportArgmin V p = {x} := by
  constructor
  · intro hd
    obtain ⟨x, hx, _⟩ := proposition_9_24_j_converse hcl hV hne hp hd
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact (proposition_9_24_j hcl hV hp hx).differentiableAt

/-- The neighborhood formulation in the printed Proposition 9.24j. -/
theorem proposition_9_24_j_neighborhood {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) :
    (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (supportFn V) q) ↔
      ∀ᶠ q in 𝓝 p, ∃ x, supportArgmin V q = {x} := by
  apply Filter.eventually_congr
  filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
  exact proposition_9_24_j_iff hcl hV hne hq

/-- Factor demand has a symmetric negative semidefinite derivative, with the cost Hessian. -/
theorem proposition_9_24_j_symmetry {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) {s : (Fin k → ℝ) → (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (hs : ∀ᶠ q in 𝓝 p, supportArgmin V q = {s q})
    {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)} (hD : HasFDerivAt s D p) :
    hessianMatrix (supportFn V) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ NegSemidef (jacobian D) ∧ D p = 0 :=
  vdemand_derivative hcl hV hp hs hD

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# General support functions

Kreps, Proposition 9.20 and Problem 9.9, pp. 217–218, 231. The price domain here
is the entire vector space; no free-disposal assumption enters the results.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Closing the ordinary convex hull preserves support at every price, of either sign. -/
theorem profitFn_closedConvexHull (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    profitFn (closure (convexHull ℝ Z)) p = profitFn Z p := by
  have hge := profitFn_mono ((subset_convexHull ℝ Z).trans subset_closure) p
  by_cases hb : BddAbove ((fun z => p ⬝ᵥ z) '' Z)
  · rcases Z.eq_empty_or_nonempty with hZ | hne
    · subst hZ
      simp [profitFn]
    have hbnd : closure (convexHull ℝ Z) ⊆ {z | p ⬝ᵥ z ≤ profit Z p} :=
      closure_minimal (convexHull_min (fun z hz => le_csSup hb ⟨z, hz, rfl⟩)
        (by simpa only [halfSpace, neg_dotProduct, neg_le_neg_iff] using
          convex_halfSpace (-p) (-profit Z p)))
        (isClosed_le (by fun_prop) continuous_const)
    apply le_antisymm _ hge
    rw [profitFn_eq_coe hne hb]
    exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (hbnd hz)
  · rw [profitFn_eq_top hb] at hge ⊢
    exact le_antisymm le_top hge

/-- The upper-support halfspaces recover the ordinary closed convex hull. -/
theorem upper_halfspace_inter_eq_closure (Z : Set (Fin k → ℝ)) :
    {z | ∀ p : Fin k → ℝ, ((p ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z p} =
      closure (convexHull ℝ Z) := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hn
    obtain ⟨q, c, hqz, hq⟩ := separation_section_3_F isClosed_closure
      (convex_convexHull ℝ Z).closure hn
    have hb : profitFn Z (-q) ≤ (-c : ℝ) := profitFn_le fun x hx => by
      apply EReal.coe_le_coe_iff.mpr
      rw [neg_dotProduct]
      exact neg_le_neg (hq x (subset_closure (subset_convexHull ℝ Z hx)))
    have h := (hz (-q)).trans hb
    have hreal := EReal.coe_le_coe_iff.mp h
    rw [neg_dotProduct] at hreal
    linarith
  · intro z hz p
    rw [← profitFn_closedConvexHull Z p]
    exact le_profitFn hz

/-- Proposition 9.20a: all-price support functions identify ordinary closed convex hulls. -/
theorem proposition_9_20_a (Z W : Set (Fin k → ℝ)) :
    (∀ p, profitFn Z p = profitFn W p) ↔
      closure (convexHull ℝ Z) = closure (convexHull ℝ W) := by
  constructor
  · intro h
    rw [← upper_halfspace_inter_eq_closure, ← upper_halfspace_inter_eq_closure]
    simp_rw [h]
  · intro h p
    rw [← profitFn_closedConvexHull Z p, h, profitFn_closedConvexHull W p]

/-- Finiteness at every price bounds a set by finitely many coordinate support inequalities. -/
theorem bounded_of_all_profits_finite {Z : Set (Fin k → ℝ)}
    (hfin : ∀ p : Fin k → ℝ, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) : Bornology.IsBounded Z := by
  obtain ⟨R, hR⟩ := bounded_profit_upper_section (p := 0)
    (Filter.Eventually.of_forall hfin) 0
  apply Bornology.IsBounded.subset (isCompact_closedBall (0 : Fin k → ℝ) (max R 0)).isBounded
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro i
  rw [Real.norm_eq_abs]
  exact (hR z hz (by simp) i).trans (le_max_left R 0)

/-- Proposition 9.20b: a closed set has finite upper support at all prices iff it is compact.
The real-valued interpretation excludes the empty set; the bounded-above formulation includes it. -/
theorem proposition_9_20_b {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    (∀ p : Fin k → ℝ, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) ↔ IsCompact Z := by
  constructor
  · intro h
    exact Metric.isCompact_of_isClosed_isBounded hcl (bounded_of_all_profits_finite h)
  · intro h p
    exact (h.image (by fun_prop : Continuous fun z => p ⬝ᵥ z)).bddAbove

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Representing finite support functions on all prices

Kreps, Proposition 9.20c, pp. 217–218. The separation argument below adapts
`ClassicalDemand.integ_exists_supergradient` from the positive orthant to the
whole space. Its supporting functional and compact representation are derived.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- A continuous concave function on the whole space has a supergradient at every point. -/
theorem global_exists_supergradient {E : (Fin k → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ E)
    (hcont : Continuous E) (p : Fin k → ℝ) :
    ∃ g : Fin k → ℝ, ∀ q, E q ≤ E p + g ⬝ᵥ (q - p) := by
  set S : Set ((Fin k → ℝ) × ℝ) := {z | z.2 < E z.1} with hS
  have hSc : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    change z.2 < E z.1 at hz
    change z'.2 < E z'.1 at hz'
    change (a • z + b • z').2 < E (a • z + b • z').1
    have hconc := hc.2 (Set.mem_univ z.1) (Set.mem_univ z'.1) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc ⊢
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [hz, hz', mul_lt_mul_of_pos_left hz ha',
        mul_le_mul_of_nonneg_left hz'.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul] at hconc ⊢
      simp only [zero_smul, one_smul, zero_add] at hconc ⊢
      exact hz'
  have hSo : IsOpen S := isOpen_lt continuous_snd (hcont.comp continuous_fst)
  have hpS : ((p, E p) : (Fin k → ℝ) × ℝ) ∉ S := by
    change ¬ E p < E p
    exact lt_irrefl _
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hpS
  have hsplit : ∀ q : Fin k → ℝ, ∀ t : ℝ, f (q, t) = f (q, 0) + t * f (0, 1) := by
    intro q t
    have : ((q, t) : (Fin k → ℝ) × ℝ) = (q, 0) + t • ((0 : Fin k → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set c := f (0, 1) with hcdef
  have hc0 : 0 < c := by
    have := hf (p, E p - 1) (by dsimp [S]; linarith)
    rw [hsplit, hsplit p (E p)] at this
    nlinarith
  set a : (Fin k → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) ℝ) with ha
  have haq : ∀ q, a q = f (q, 0) := fun q => rfl
  refine ⟨-(1 / c) • gradientVec a, fun q => ?_⟩
  have key : E q ≤ (f (p, 0) + E p * c - f (q, 0)) / c := by
    apply le_of_forall_lt
    intro t ht
    have := hf (q, t) ht
    rw [hsplit, hsplit p (E p)] at this
    rw [lt_div_iff₀ hc0]
    linarith
  have hdot : (-(1 / c) • gradientVec a) ⬝ᵥ (q - p) = (f (p, 0) - f (q, 0)) / c := by
    rw [smul_dotProduct, ← integ_apply_eq_dot, map_sub, haq, haq, smul_eq_mul]
    field_simp
    ring
  rw [hdot]
  have : (f (p, 0) + E p * c - f (q, 0)) / c = E p + (f (p, 0) - f (q, 0)) / c := by
    field_simp
    ring
  linarith

/-- The all-price recovered set in equation (9.4). -/
def RecoveredSupportSet (π : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ p : Fin k → ℝ, p ⬝ᵥ z ≤ π p}

/-- All-price reconstruction gives a closed convex set. -/
theorem recoveredSupportSet_geometry (π : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredSupportSet π) ∧ Convex ℝ (RecoveredSupportSet π) := by
  have heq : RecoveredSupportSet π = ⋂ p : Fin k → ℝ, {z | p ⬝ᵥ z ≤ π p} := by
    ext z
    simp [RecoveredSupportSet]
  constructor
  · rw [heq]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · intro z hz w hw a b ha hb hab p
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc a * (p ⬝ᵥ z) + b * (p ⬝ᵥ w) ≤ a * π p + b * π p :=
          add_le_add (mul_le_mul_of_nonneg_left (hz p) ha)
            (mul_le_mul_of_nonneg_left (hw p) hb)
      _ = π p := by rw [← add_mul, hab, one_mul]

/-- Proposition 9.20c: every finite convex homogeneous function is an attained support
function of a compact convex set. -/
theorem proposition_9_20_c {π : (Fin k → ℝ) → ℝ} (hc : ConvexOn ℝ Set.univ π)
    (hh : ∀ p : Fin k → ℝ, ∀ a : ℝ, 0 < a → π (a • p) = a * π p) :
    IsCompact (RecoveredSupportSet π) ∧ Convex ℝ (RecoveredSupportSet π) ∧
      ∀ p : Fin k → ℝ, ∃ z ∈ supply (RecoveredSupportSet π) p,
        p ⬝ᵥ z = π p ∧ profitFn (RecoveredSupportSet π) p = (π p : EReal) := by
  refine ⟨(proposition_9_20_b (recoveredSupportSet_geometry π).1).mp ?_,
    (recoveredSupportSet_geometry π).2, ?_⟩
  · intro p
    exact ⟨π p, by rintro _ ⟨z, hz, rfl⟩; exact hz p⟩
  · intro p
    have hcont : Continuous (-π) := continuousOn_univ.mp (hc.neg.continuousOn isOpen_univ)
    obtain ⟨g, hg⟩ := global_exists_supergradient hc.neg hcont p
    have hs : ∀ q, π p + (-g) ⬝ᵥ (q - p) ≤ π q := by
      intro q
      have h := hg q
      simp only [Pi.neg_apply] at h
      rw [neg_dotProduct]
      linarith
    have h2 := hs ((2 : ℝ) • p)
    have hhf := hs ((1 / 2 : ℝ) • p)
    rw [hh p 2 (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
    rw [hh p (1 / 2) (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhf
    have heq : (-g) ⬝ᵥ p = π p := by linarith
    have hmem : -g ∈ RecoveredSupportSet π := by
      intro q
      have hq := hs q
      rw [dotProduct_sub, heq, add_sub_cancel] at hq
      rwa [dotProduct_comm] at hq
    have hmax : -g ∈ supply (RecoveredSupportSet π) p := by
      refine ⟨hmem, fun z hz => ?_⟩
      rw [dotProduct_comm p (-g), heq]
      exact hz p
    refine ⟨-g, hmax, by rwa [dotProduct_comm], ?_⟩
    rw [profitFn_eq_of_mem_supply hmax, dotProduct_comm p (-g), heq]

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Geometry of input requirements

Kreps, Proposition 9.23, p. 224. Output and input coordinates are represented as
an ordered pair. Negating the input coordinate gives the book's signed netput vector;
unused coordinates are omitted. Requirements are defined on the entire output space,
with empty fibers at infeasible outputs, as permitted on p. 224. This ambient-domain
convention is necessary for the closed-graph equivalence in part e.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

variable {m n : ℕ}

/-- The nonnegative output-input graph, before signing inputs as negative netputs. -/
def InputGraph (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := {yx | yx.2 ∈ V yx.1}

/-- The same production possibilities with inputs signed as negative netputs. -/
def SignedInputGraph (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := {yz | -yz.2 ∈ V yz.1}

/-- The feasible output set is the domain of the input-requirement correspondence. -/
def FeasibleOutputs (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Set (Fin m → ℝ) :=
  {y | (V y).Nonempty}

/-- The book's nonnegative output domain, including empty fibers outside it. -/
def NonnegativeOutputs (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ y, (V y).Nonempty → 0 ≤ y

/-- Restricted disposal means that feasible outputs may decrease and required inputs increase. -/
def InputDisposal (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ y x, x ∈ V y → ∀ y' x', 0 ≤ y' → y' ≤ y → x ≤ x' → x' ∈ V y'

/-- Proposition 9.23a: no nonzero nonnegative signed netput is feasible exactly when
no positive output vector can be produced using zero inputs. -/
theorem proposition_9_23_a {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) :
    (∀ z ∈ SignedInputGraph V, 0 ≤ z → z = 0) ↔
      ∀ y : Fin m → ℝ, 0 ≤ y → y ≠ 0 → (0 : Fin n → ℝ) ∉ V y := by
  constructor
  · intro h y hy hne hzero
    have hz : (y, (0 : Fin n → ℝ)) ∈ SignedInputGraph V := by
      simpa only [SignedInputGraph, Set.mem_ofPred_eq, neg_zero] using hzero
    have heq := congrArg Prod.fst (h _ hz ⟨hy, le_rfl⟩)
    exact hne heq
  · intro h z hz hz0
    have hin : 0 ≤ -z.2 := hV z.1 hz
    have hz2 : z.2 = 0 := le_antisymm (neg_nonneg.mp hin) hz0.2
    have hz1 : z.1 = 0 := by
      by_contra hn
      exact h z.1 hz0.1 hn (by simpa only [SignedInputGraph, Set.mem_ofPred_eq, hz2,
        neg_zero] using hz)
    exact Prod.ext hz1 hz2

/-- Proposition 9.23b: the zero netput is feasible exactly when shutdown uses zero inputs. -/
theorem proposition_9_23_b (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    (0 : (Fin m → ℝ) × (Fin n → ℝ)) ∈ SignedInputGraph V ↔
      0 ∈ FeasibleOutputs V ∧ (0 : Fin n → ℝ) ∈ V 0 := by
  change -(0 : Fin n → ℝ) ∈ V 0 ↔ _
  rw [neg_zero]
  exact ⟨fun h => ⟨⟨0, h⟩, h⟩, And.right⟩

/-- Proposition 9.23c: disposal is equivalent to downward feasible outputs,
comprehensive input fibers, and nesting on the feasible output domain. -/
theorem proposition_9_23_c {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hY : NonnegativeOutputs V) : InputDisposal V ↔
      (∀ y ∈ FeasibleOutputs V, ∀ y', 0 ≤ y' → y' ≤ y → y' ∈ FeasibleOutputs V) ∧
      (∀ y, ∀ x ∈ V y, ∀ x', x ≤ x' → x' ∈ V y) ∧
      (∀ y ∈ FeasibleOutputs V, ∀ y' ∈ FeasibleOutputs V, y' ≤ y → V y ⊆ V y') := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨x, hx⟩ y' hy' hyy
      exact ⟨x, h y x hx y' x hy' hyy le_rfl⟩
    · intro y x hx x' hxx
      exact h y x hx y x' (hY y ⟨x, hx⟩) le_rfl hxx
    · intro y _ y' hy' hyy x hx
      exact h y x hx y' x (hY y' hy') hyy le_rfl
  · rintro ⟨hdown, hup, hnest⟩ y x hx y' x' hy' hyy hxx
    have hy : y ∈ FeasibleOutputs V := ⟨x, hx⟩
    exact hup y' x (hnest y hy y' (hdown y hy y' hy' hyy) hyy hx) x' hxx

/-- Proposition 9.23d: convexity of the joint graph includes the way fibers fit together. -/
theorem proposition_9_23_d (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Convex ℝ (InputGraph V) ↔ Convex ℝ (FeasibleOutputs V) ∧
      ∀ y y' x x', x ∈ V y → x' ∈ V y' → ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • x' ∈ V (a • y + b • y') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx⟩ y' ⟨x', hx'⟩ a b ha hb hab
      exact ⟨a • x + b • x', h (x := (y, x)) (y := (y', x')) hx hx' ha hb hab⟩
    · intro y y' x x' hx hx' a b ha hb hab
      exact h (x := (y, x)) (y := (y', x')) hx hx' ha hb hab
  · rintro ⟨_, h⟩ z hz w hw a b ha hb hab
    exact h z.1 w.1 z.2 w.2 hz hw a b ha hb hab

/-- A convex production graph has convex input-requirement fibers. -/
theorem proposition_9_23_d_fibers {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hc : Convex ℝ (InputGraph V)) (y : Fin m → ℝ) : Convex ℝ (V y) := by
  intro x hx x' hx' a b ha hb hab
  have h := (proposition_9_23_d V).mp hc |>.2 y y x x' hx hx' a b ha hb hab
  simpa only [← add_smul, hab, one_smul] using h

/-- Signing the input coordinates preserves convexity. -/
theorem inputGraph_convex_iff_signed (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Convex ℝ (InputGraph V) ↔ Convex ℝ (SignedInputGraph V) := by
  constructor
  · intro h z hz w hw a b ha hb hab
    have hh := h (x := (z.1, -z.2)) (y := (w.1, -w.2)) hz hw ha hb hab
    simpa only [InputGraph, SignedInputGraph, Set.mem_ofPred_eq, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_neg, neg_add_rev, add_comm] using hh
  · intro h z hz w hw a b ha hb hab
    have hz' : (z.1, -z.2) ∈ SignedInputGraph V := by simpa [SignedInputGraph, InputGraph] using hz
    have hw' : (w.1, -w.2) ∈ SignedInputGraph V := by simpa [SignedInputGraph, InputGraph] using hw
    have hh := h hz' hw' ha hb hab
    simpa only [InputGraph, SignedInputGraph, Set.mem_ofPred_eq, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_neg, neg_add_rev, neg_neg,
      add_comm] using hh

/-- Proposition 9.23e: the sequential upper condition is exactly ambient graph closedness. -/
theorem proposition_9_23_e (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    SequentialUpper V ↔ IsClosed (InputGraph V) := by
  constructor
  · intro h
    apply isSeqClosed_iff_isClosed.mp
    intro z z₀ hz ht
    exact h (fun j => (z j).1) (fun j => (z j).2) z₀.1 z₀.2
      (continuous_fst.continuousAt.tendsto.comp ht)
      (continuous_snd.continuousAt.tendsto.comp ht) hz
  · intro h y x y₀ x₀ hy hx hm
    exact h.mem_of_tendsto (hy.prodMk_nhds hx) (Eventually.of_forall hm)

/-- Signing the input coordinates preserves closedness. -/
theorem inputGraph_closed_iff_signed (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    IsClosed (InputGraph V) ↔ IsClosed (SignedInputGraph V) := by
  have hc : Continuous (fun z : (Fin m → ℝ) × (Fin n → ℝ) => (z.1, -z.2)) := by fun_prop
  constructor
  · intro h
    exact h.preimage hc
  · intro h
    simpa only [SignedInputGraph, InputGraph, Set.preimage_ofPred_eq, neg_neg] using h.preimage hc

/-- Proposition 9.23e's corollary: closed production possibilities give closed fibers. -/
theorem proposition_9_23_e_fibers {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hc : IsClosed (SignedInputGraph V)) (y : Fin m → ℝ) : IsClosed (V y) :=
  ((proposition_9_23_e V).mpr ((inputGraph_closed_iff_signed V).mpr hc)).isClosed y

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The negative claims in Proposition 9.23

Kreps, Proposition 9.23c–e and Problem 9.11, pp. 224, 232. Comprehensive or
convex fibers do not suffice for disposal or joint convexity. A closed technology
can have a nonclosed feasible output domain.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

/-- Only outputs zero and two are feasible, each with any nonnegative input. -/
def DisconnectedRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | (y = 0 ∨ y = 2) ∧ 0 ≤ x}

/-- Comprehensive input fibers alone do not ensure disposal of outputs. -/
theorem proposition_9_23_c_counterexample :
    (∀ y, ∀ x ∈ DisconnectedRequirements y, ∀ x', x ≤ x' →
      x' ∈ DisconnectedRequirements y) ∧ ¬ InputDisposal DisconnectedRequirements := by
  refine ⟨fun _ _ hx _ hxx => ⟨hx.1, hx.2.trans hxx⟩, ?_⟩
  intro h
  have hbad := h 2 0 (by exact ⟨Or.inr rfl, le_rfl⟩) 1 0
    (by norm_num) (by norm_num) le_rfl
  have hone : (1 : Fin 1 → ℝ) = 0 ∨ (1 : Fin 1 → ℝ) = 2 := hbad.1
  rcases hone with h0 | h2
  · have := congrFun h0 0
    norm_num at this
  · have := congrFun h2 0
    norm_num at this

/-- Convex input fibers alone do not ensure joint convexity of production possibilities. -/
theorem proposition_9_23_d_counterexample :
    (∀ y, Convex ℝ (DisconnectedRequirements y)) ∧
      ¬ Convex ℝ (SignedInputGraph DisconnectedRequirements) := by
  refine ⟨?_, ?_⟩
  · intro y x hx x' hx' a b ha hb _
    exact ⟨hx.1, add_nonneg (smul_nonneg ha hx.2) (smul_nonneg hb hx'.2)⟩
  · intro h
    have hc := (inputGraph_convex_iff_signed DisconnectedRequirements).mpr h
    have h0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
        InputGraph DisconnectedRequirements := ⟨Or.inl rfl, le_rfl⟩
    have h2 : ((2 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
        InputGraph DisconnectedRequirements := ⟨Or.inr rfl, le_rfl⟩
    have hm := hc h0 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 1 := by
      ext i
      norm_num
    have hh : (1 : Fin 1 → ℝ) = 0 ∨ (1 : Fin 1 → ℝ) = 2 := by
      have hh := hm.1
      change ((1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 0 ∨
        (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 2) at hh
      rwa [heq] at hh
    rcases hh with hh | hh <;> have he := congrFun hh 0 <;> norm_num at he

/-- A unit product requires arbitrarily large inputs as positive output tends to zero. -/
def HyperbolicRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ y ∧ 0 ≤ x ∧ 1 ≤ y 0 * x 0}

/-- The hyperbolic technology is closed. -/
theorem hyperbolicRequirements_closed : IsClosed (InputGraph HyperbolicRequirements) := by
  change IsClosed ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ z.1} ∩
    ({z | 0 ≤ z.2} ∩ {z | 1 ≤ z.1 0 * z.2 0}))
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (by fun_prop)))

/-- Its feasible output domain is the strictly positive ray. -/
theorem hyperbolicRequirements_domain :
    FeasibleOutputs HyperbolicRequirements = {y | 0 < y 0} := by
  ext y
  constructor
  · rintro ⟨x, hy, hx, hprod⟩
    have hy0 := hy 0
    have hx0 := hx 0
    by_contra hn
    have : y 0 = 0 := le_antisymm (not_lt.mp hn) hy0
    rw [this, zero_mul] at hprod
    norm_num at hprod
  · intro hy
    change 0 < y 0 at hy
    refine ⟨fun _ => (y 0)⁻¹, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      exact hy.le
    · intro _
      exact inv_nonneg.mpr hy.le
    · simp [mul_inv_cancel₀ hy.ne']

/-- Proposition 9.23e: closed joint possibilities need not have closed feasible outputs. -/
theorem proposition_9_23_e_counterexample :
    IsClosed (SignedInputGraph HyperbolicRequirements) ∧
      ¬ IsClosed (FeasibleOutputs HyperbolicRequirements) := by
  refine ⟨(inputGraph_closed_iff_signed HyperbolicRequirements).mp
    hyperbolicRequirements_closed, ?_⟩
  intro hcl
  rw [hyperbolicRequirements_domain] at hcl
  have ht : Tendsto (fun j : ℕ => fun _ : Fin 1 => (1 : ℝ) / (j + 1)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := tendsto_pi_nhds.mpr fun _ =>
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero := hcl.mem_of_tendsto ht (Eventually.of_forall fun j => by
    change (0 : ℝ) < 1 / (j + 1)
    positivity)
  exact (lt_irrefl (0 : ℝ)) hzero

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Costs with varying output requirements

Kreps, Proposition 9.26 and Problem 9.13, pp. 228, 232. The compact-budget
subsequence proof adapts Chapter 10's `upperSemicontinuous_expenditure_lower`
(at commit `ff573ad`) to arbitrary output parameters and input correspondences.
It proves a stronger result: nesting and the restriction to outputs dominated by
another feasible output are unnecessary when the stated sequential continuity
conditions hold. Nonnegative inputs and strictly positive prices supply compactness.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

/-- Joint parameter-price cost on an arbitrary feasible output-parameter domain. -/
noncomputable def ParametricCost (V : P → Set (Fin n → ℝ)) (z : P × posPrices n) : ℝ :=
  supportFn (V z.1) z.2.val

/-- Upper sequential continuity of input requirements gives lower semicontinuous cost. -/
theorem parametricCost_lowerSemicontinuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) : LowerSemicontinuous (ParametricCost V) := by
  classical
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz ht
  have hp := z₀.2.property
  have hp_lim : Tendsto (fun j => (z j).2.val) atTop (𝓝 z₀.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp ht
  have hy_lim : Tendsto (fun j => (z j).1) atTop (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hp_event : ∀ᶠ j in atTop, ∀ i, z₀.2.val i / 2 ≤ (z j).2.val i := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hp_lim).eventually
      (eventually_ge_nhds (half_lt_self (hp i)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp_event
  choose x hx using fun j => proposition_9_24_b (hu.isClosed (z j).1)
    (hV (z j).1) (hne (z j).1) (z j).2.property
  have hcost : ∀ j, (z j).2.val ⬝ᵥ x j ≤ r := by
    intro j
    rw [← supportFn_eq_of_mem_argmin (hx j)]
    exact hz j
  have hbound : ∀ j, x (j + N) ∈ budgetSet z₀.2.val (2 * r) := by
    intro j
    refine ⟨hV _ (hx _).1, ?_⟩
    have hcomp : z₀.2.val ⬝ᵥ x (j + N) ≤ 2 * ((z (j + N)).2.val ⬝ᵥ x (j + N)) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hpi := hN (j + N) (Nat.le_add_left N j) i
      have hxi := hV _ (hx (j + N)).1 i
      change 0 ≤ x (j + N) i at hxi
      nlinarith
    exact hcomp.trans (mul_le_mul_of_nonneg_left (hcost _) (by norm_num))
  obtain ⟨x₀, _, φ, hφ, hxt⟩ := (isCompact_budgetSet hp (2 * r)).tendsto_subseq hbound
  have htN : Tendsto (fun j : ℕ => φ j + N) atTop atTop :=
    Filter.tendsto_add_atTop_nat N |>.comp hφ.tendsto_atTop
  have hfeas : x₀ ∈ V z₀.1 := hu (fun j => (z (φ j + N)).1)
    (fun j => x (φ j + N)) z₀.1 x₀ (hy_lim.comp htN) hxt (fun j => (hx _).1)
  have hdot : Tendsto (fun j => (z (φ j + N)).2.val ⬝ᵥ x (φ j + N))
      atTop (𝓝 (z₀.2.val ⬝ᵥ x₀)) := by
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact hc.continuousAt.tendsto.comp ((hp_lim.comp htN).prodMk_nhds hxt)
  have hr : z₀.2.val ⬝ᵥ x₀ ≤ r := le_of_tendsto hdot
    (Eventually.of_forall fun j => hcost (φ j + N))
  exact (supportFn_le (bddBelow_of_subset_nonneg (hV _) (fun i => (hp i).le)) hfeas).trans hr

/-- Lower sequential continuity gives upper semicontinuous cost when minimizers exist. -/
theorem parametricCost_upperSemicontinuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hcl : ∀ y, IsClosed (V y)) (hl : SequentialLower V) :
    UpperSemicontinuous (ParametricCost V) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz ht
  have hp_lim : Tendsto (fun j => (z j).2.val) atTop (𝓝 z₀.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp ht
  have hy_lim : Tendsto (fun j => (z j).1) atTop (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  obtain ⟨x₀, hx₀⟩ := proposition_9_24_b (hcl z₀.1) (hV z₀.1) (hne z₀.1) z₀.2.property
  obtain ⟨x, hx, hxt⟩ := hl (fun j => (z j).1) z₀.1 hy_lim x₀ hx₀.1
  have hdot : Tendsto (fun j => (z j).2.val ⬝ᵥ x j) atTop (𝓝 (z₀.2.val ⬝ᵥ x₀)) := by
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact hc.continuousAt.tendsto.comp (hp_lim.prodMk_nhds hxt)
  have hr : r ≤ z₀.2.val ⬝ᵥ x₀ := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (hx.mono fun j hj => (hz j).trans (supportFn_le
      (bddBelow_of_subset_nonneg (hV _) (fun i => ((z j).2.property i).le)) hj))
  change r ≤ supportFn (V z₀.1) z₀.2.val
  rwa [supportFn_eq_of_mem_argmin hx₀]

omit [FirstCountableTopology P] in
/-- Joint parameter-price minimizers have a sequentially closed graph. -/
theorem parametricCost_argmin_sequentialUpper {V : P → Set (Fin n → ℝ)}
    (hu : SequentialUpper V) (hl : SequentialLower V) :
    SequentialUpper (fun z : P × posPrices n => supportArgmin (V z.1) z.2.val) := by
  intro z x z₀ x₀ hz hx hm
  have hy := continuous_fst.continuousAt.tendsto.comp hz
  have hp := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hz
  refine ⟨hu (fun j => (z j).1) x z₀.1 x₀ hy hx (fun j => (hm j).1), ?_⟩
  intro w hw
  obtain ⟨wseq, hwseq, hwt⟩ := hl (fun j => (z j).1) z₀.1 hy w hw
  have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
    (hc.continuousAt.tendsto.comp (hp.prodMk_nhds hwt))
    (hwseq.mono fun j hj => (hm j).2 (wseq j) hj)

/-- Proposition 9.26's first conclusion, on any feasible parameter domain. -/
theorem proposition_9_26_lower {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) : LowerSemicontinuous (ParametricCost V) :=
  parametricCost_lowerSemicontinuous hV hne hu

/-- Proposition 9.26's continuous-cost and upper-semicontinuous-minimizer conclusions. -/
theorem proposition_9_26_continuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) (hl : SequentialLower V) :
    Continuous (ParametricCost V) ∧
      SequentialUpper (fun z : P × posPrices n => supportArgmin (V z.1) z.2.val) :=
  ⟨continuous_iff_lower_upperSemicontinuous.mpr
    ⟨parametricCost_lowerSemicontinuous hV hne hu,
      parametricCost_upperSemicontinuous hV hne hu.isClosed hl⟩,
    parametricCost_argmin_sequentialUpper hu hl⟩

omit [TopologicalSpace P] [FirstCountableTopology P] in
/-- Problem 9.14: closed convex joint production possibilities give convex cost in output. -/
theorem problem_9_14 {m : ℕ} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hcl : IsClosed (InputGraph V))
    (hc : Convex ℝ (InputGraph V)) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    ConvexOn ℝ (FeasibleOutputs V) (fun y => supportFn (V y) p) := by
  obtain ⟨hY, hmix⟩ := (proposition_9_23_d V).mp hc
  refine ⟨hY, ?_⟩
  intro y hy y' hy' a b ha hb hab
  have hclosed := ((proposition_9_23_e V).mpr hcl).isClosed
  obtain ⟨x, hx⟩ := proposition_9_24_b (hclosed y) (hV y) hy hp
  obtain ⟨x', hx'⟩ := proposition_9_24_b (hclosed y') (hV y') hy' hp
  have hm := hmix y y' x x' hx.1 hx'.1 a b ha hb hab
  have hbnd := supportFn_le
    (bddBelow_of_subset_nonneg (hV _) (fun i => (hp i).le)) hm
  dsimp only
  rw [supportFn_eq_of_mem_argmin hx, supportFn_eq_of_mem_argmin hx']
  simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using hbnd

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal jumping-cost example

Kreps, p. 227: `V(y) = [y,∞)` for `0 ≤ y ≤ 1` and `[y+1,∞)` for `y > 1`.
The graph is closed, requirements nest, and cost jumps at output one.
The second branch condition is `y > 1`, correcting the printed `r > 1` typo.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

/-- The input threshold in the literal p. 227 example. -/
noncomputable def JumpThreshold (y : ℝ) : ℝ := if y ≤ 1 then y else y + 1

/-- One output and one input, with no feasible negative output target. -/
def JumpRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ y 0 ∧ JumpThreshold (y 0) ≤ x 0}

/-- Both branches meet in a closed graph despite the upward jump in the threshold. -/
theorem jumpRequirements_closed : IsClosed (InputGraph JumpRequirements) := by
  have heq : InputGraph JumpRequirements =
      {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ z.1 0 ∧ z.1 0 ≤ 1 ∧ z.1 0 ≤ z.2 0} ∪
      {z | 1 ≤ z.1 0 ∧ z.1 0 + 1 ≤ z.2 0} := by
    ext z
    simp only [InputGraph, JumpRequirements, Set.mem_ofPred_eq, Set.mem_union, JumpThreshold]
    by_cases h : z.1 0 ≤ 1
    · rw [ite_eq_left h]
      constructor
      · intro hz
        exact Or.inl ⟨hz.1, h, hz.2⟩
      · rintro (hz | hz)
        · exact ⟨hz.1, hz.2.2⟩
        · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [ite_eq_right h]
      constructor
      · intro hz
        exact Or.inr ⟨(not_le.mp h).le, hz.2⟩
      · rintro (hz | hz)
        · exact (h hz.2.1).elim
        · exact ⟨by linarith [hz.1], hz.2⟩
  rw [heq]
  have hy : Continuous (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) => z.1 0) := by fun_prop
  have hx : Continuous (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) => z.2 0) := by fun_prop
  exact ((isClosed_le continuous_const hy).inter
    ((isClosed_le hy continuous_const).inter (isClosed_le hy hx))).union
    ((isClosed_le continuous_const hy).inter (isClosed_le (hy.add_const 1) hx))

/-- The example satisfies weak nesting on the nonnegative output domain. -/
theorem jumpRequirements_nesting {y y' : Fin 1 → ℝ} (hy' : 0 ≤ y' 0) (hle : y' ≤ y) :
    JumpRequirements y ⊆ JumpRequirements y' := by
  intro x hx
  refine ⟨hy', ?_⟩
  have hy : y' 0 ≤ y 0 := hle 0
  have hthreshold : JumpThreshold (y' 0) ≤ JumpThreshold (y 0) := by
    unfold JumpThreshold
    split_ifs with h1 h2 h2
    · exact hy
    · linarith
    · exact (h1 (hy.trans h2)).elim
    · linarith
  exact hthreshold.trans hx.2

/-- The literal cost formula at every nonnegative output and positive input price. -/
theorem jumpRequirements_cost {y : Fin 1 → ℝ} (hy : 0 ≤ y 0) {r : Fin 1 → ℝ}
    (hr : StrictlyPositive r) :
    supportFn (JumpRequirements y) r = r 0 * JumpThreshold (y 0) := by
  let x : Fin 1 → ℝ := fun _ => JumpThreshold (y 0)
  have hx : x ∈ supportArgmin (JumpRequirements y) r := by
    refine ⟨⟨hy, le_rfl⟩, fun z hz => ?_⟩
    simp only [dotProduct, Fin.sum_univ_one]
    exact mul_le_mul_of_nonneg_left hz.2 (hr 0).le
  rw [supportFn_eq_of_mem_argmin hx]
  simp [dotProduct, x]

/-- Closed input-requirement graphs do not imply continuous cost in output. -/
theorem jumpRequirements_cost_discontinuous {r : Fin 1 → ℝ} (hr : StrictlyPositive r) :
    ¬ ContinuousAt (fun y : ℝ => supportFn (JumpRequirements (fun _ => y)) r) 1 := by
  intro hc
  let y : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
  have hy : Tendsto y atTop (𝓝 1) := by
    simpa [y] using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0)))
  have ht := hc.tendsto.comp hy
  have hval : ∀ j, supportFn (JumpRequirements (fun _ => y j)) r =
      r 0 * (2 + 1 / ((j : ℝ) + 1)) := by
    intro j
    have hj : 0 < (1 : ℝ) / (j + 1) := by positivity
    rw [jumpRequirements_cost (by dsimp [y]; positivity) hr]
    simp only [JumpThreshold, y, ite_eq_right (by linarith : ¬ 1 + 1 / ((j : ℝ) + 1) ≤ 1)]
    ring
  have ht2 : Tendsto (fun j => supportFn (JumpRequirements (fun _ => y j)) r)
      atTop (𝓝 (r 0 * 2)) := by
    simp_rw [hval]
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0))))
  have heq := tendsto_nhds_unique ht ht2
  rw [jumpRequirements_cost (by norm_num) hr] at heq
  norm_num [JumpThreshold] at heq
  linarith [hr 0]

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal netput and three-plan examples

Kreps, pp. 198, 203 and Problem 9.1, pp. 229–230. The three-plan example shows
that subgradients may be absent from the original technology while belonging to
its closed convex free-disposal hull.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

/-- The five-coordinate netput of p. 198, with its net and gross input interpretations. -/
theorem five_commodity_netput :
    (![0, 0, 3, 0, 2] : Fin 5 → ℝ) - ![2, 0, 0, 1, 0] = ![-2, 0, 3, -1, 2] ∧
      (![1, 0, 3, 0, 2] : Fin 5 → ℝ) - ![3, 0, 0, 1, 0] = ![-2, 0, 3, -1, 2] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num

/-- The exact three feasible netputs in the p. 203 example. -/
def ThreePlanTechnology : Set (Fin 2 → ℝ) := {![-1, 1], ![-3, 2], 0}

/-- Problem 9.1a: the exact profit formula, valid even for prices of either sign. -/
theorem threePlan_profit (p : Fin 2 → ℝ) :
    profitFn ThreePlanTechnology p = (max 0 (max (-p 0 + p 1) (-3 * p 0 + 2 * p 1)) : ℝ) := by
  let a := -p 0 + p 1
  let b := -3 * p 0 + 2 * p 1
  have ha : p ⬝ᵥ ![-1, 1] = a := by simp [a, dotProduct, Fin.sum_univ_two]
  have hb : p ⬝ᵥ ![-3, 2] = b := by simp [b, dotProduct, Fin.sum_univ_two]; ring
  have h0 : ((0 : ℝ) : EReal) ≤ profitFn ThreePlanTechnology p := by
    simpa using le_profitFn (p := p) (show (0 : Fin 2 → ℝ) ∈ ThreePlanTechnology by simp
      [ThreePlanTechnology])
  have ha' : (a : EReal) ≤ profitFn ThreePlanTechnology p := by
    rw [← ha]
    exact le_profitFn (by simp [ThreePlanTechnology])
  have hb' : (b : EReal) ≤ profitFn ThreePlanTechnology p := by
    rw [← hb]
    exact le_profitFn (by simp [ThreePlanTechnology])
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    simp only [ThreePlanTechnology, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · rw [ha]
      exact EReal.coe_le_coe_iff.mpr ((le_max_left a b).trans (le_max_right 0 (max a b)))
    · rw [hb]
      exact EReal.coe_le_coe_iff.mpr ((le_max_right a b).trans (le_max_right 0 (max a b)))
    · simpa only [dotProduct_zero] using EReal.coe_le_coe_iff.mpr (le_max_left 0 (max a b))
  · change ((max 0 (max a b) : ℝ) : EReal) ≤ _
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      rcases le_total 0 b with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    · rw [max_eq_left hba]
      rcases le_total 0 a with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]

/-- All ties and all price regions in the three-plan example are captured by this formula. -/
theorem threePlan_supply (p z : Fin 2 → ℝ) :
    z ∈ supply ThreePlanTechnology p ↔ z ∈ ThreePlanTechnology ∧
      p ⬝ᵥ z = max 0 (max (-p 0 + p 1) (-3 * p 0 + 2 * p 1)) := by
  rw [mem_supply_iff, threePlan_profit]
  simp only [EReal.coe_eq_coe_iff]

/-- At equal positive prices, a midpoint is a subgradient but is not a feasible netput. -/
theorem threePlan_extra_subgradient :
    (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) ∉ ThreePlanTechnology ∧
      ProfitSubgradient ThreePlanTechnology ![1, 1] ![-(1 / 2), 1 / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ThreePlanTechnology, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrFun h 0 <;> norm_num at he
  · rw [threePlan_profit]
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro q _
    rw [threePlan_profit]
    apply EReal.coe_le_coe_iff.mpr
    have h0 := le_max_left 0 (max (-q 0 + q 1) (-3 * q 0 + 2 * q 1))
    have h1 := (le_max_left (-q 0 + q 1) (-3 * q 0 + 2 * q 1)).trans
      (le_max_right 0 (max (-q 0 + q 1) (-3 * q 0 + 2 * q 1)))
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The missing midpoint is in the convex hull, hence in the recovered disposal hull. -/
theorem threePlan_extra_in_hull :
    (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) ∈ ClosedFreeDisposalHull ThreePlanTechnology := by
  apply subset_closure
  refine ⟨![-(1 / 2), 1 / 2], ?_, le_rfl⟩
  have ha : (![-1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ ThreePlanTechnology :=
    subset_convexHull ℝ _ (by simp [ThreePlanTechnology])
  have h0 : (0 : Fin 2 → ℝ) ∈ convexHull ℝ ThreePlanTechnology :=
    subset_convexHull ℝ _ (by simp [ThreePlanTechnology])
  have h := (convex_convexHull ℝ ThreePlanTechnology) ha h0
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  ext i
  fin_cases i <;> norm_num

/-- Problem 9.2: for closed convex disposal technology, nonnegative profits identify shutdown. -/
theorem shutdown_iff_nonnegative_profit {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z) :
    (0 : Fin k → ℝ) ∈ Z ↔ ∀ p : Fin k → ℝ, StrictlyPositive p → 0 ≤ profitFn Z p := by
  conv_lhs => rw [corollary_9_18_recovery hcl hc hfd hfin]
  simp only [Set.mem_ofPred_eq, dotProduct_zero, EReal.coe_zero]

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Profit-domain and nonattainment examples

Kreps, pp. 201–203 and Problems 9.2, 9.7, 9.8 and 9.10(c), pp. 230–232.
The full dominance statement retains the everywhere-infinite case explicitly.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A closed convex free-disposal technology with a freely available second output. -/
def LeftHalfspace : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0}

/-- The halfspace satisfies the stated geometry but is not the whole space. -/
theorem leftHalfspace_geometry : IsClosed LeftHalfspace ∧ Convex ℝ LeftHalfspace ∧
    FreeDisposal LeftHalfspace ∧ LeftHalfspace ≠ Set.univ := by
  refine ⟨isClosed_le (continuous_apply 0) continuous_const, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  · intro x hx y hy
    exact (hy 0).trans hx
  · intro he
    have h : (![1, 0] : Fin 2 → ℝ) ∈ LeftHalfspace := by rw [he]; trivial
    norm_num [LeftHalfspace] at h

/-- A positive price on the unrestricted output makes profit infinite. -/
theorem leftHalfspace_profit_top {p : Fin 2 → ℝ} (hp : 0 < p 1) :
    profitFn LeftHalfspace p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let z : Fin 2 → ℝ := ![0, (R + 1) / p 1]
  have hz : z ∈ LeftHalfspace := by simp [LeftHalfspace, z]
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_add]
  rw [mul_div_cancel₀ _ hp.ne']
  linarith

/-- Problem 9.7: distinct regular disposal sets can have identical infinite positive-price
profits. -/
theorem problem_9_7_infinite_profit :
    ∃ Z W : Set (Fin 2 → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      IsClosed W ∧ Convex ℝ W ∧ FreeDisposal W ∧ Z ≠ W ∧
      ∀ p, StrictlyPositive p → profitFn Z p = ⊤ ∧ profitFn W p = ⊤ := by
  refine ⟨LeftHalfspace, Set.univ, leftHalfspace_geometry.1,
    leftHalfspace_geometry.2.1, leftHalfspace_geometry.2.2.1,
    isClosed_univ, convex_univ, fun _ _ _ _ => trivial,
    leftHalfspace_geometry.2.2.2, fun p hp => ?_⟩
  have h := leftHalfspace_profit_top (hp 1)
  refine ⟨h, top_unique ?_⟩
  rw [← h]
  exact profitFn_mono (Set.subset_univ _) p

/-- Problem 9.8: full profit dominance, including the everywhere-infinite dominating case. -/
theorem problem_9_8_full {k : ℕ} (Z W : Set (Fin k → ℝ)) :
    (∀ p, StrictlyPositive p → profitFn Z p ≤ profitFn W p) ↔
      (∀ p, StrictlyPositive p → profitFn W p = ⊤) ∨
        ClosedFreeDisposalHull Z ⊆ ClosedFreeDisposalHull W := by
  constructor
  · intro h
    by_cases hw : ∃ p, StrictlyPositive p ∧ profitFn W p < ⊤
    · obtain ⟨p, hp, hw⟩ := hw
      exact Or.inr ((problem_9_8 hp hw).mpr h)
    · left
      intro p hp
      exact top_unique (le_of_not_gt (fun hn => hw ⟨p, hp, hn⟩))
  · rintro (h | h) p hp
    · rw [h p hp]; exact le_top
    · rw [← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le),
        ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
      exact profitFn_mono h p

/-- The whole-space technology has infinite profit at every nonzero price. -/
theorem profitFn_univ_nonzero {k : ℕ} {p : Fin k → ℝ} (hp : p ≠ 0) :
    profitFn Set.univ p = ⊤ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hp (funext hn)
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let z : Fin k → ℝ := Pi.single i ((R + 1) / p i)
  refine ⟨p ⬝ᵥ z, ⟨z, trivial, rfl⟩, ?_⟩
  simp only [z, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_div_cancel₀ _ hi]
  linarith

/-- A closed unbounded technology whose strictly positive-price supremum is not attained. -/
def ClosedUnattainedTechnology : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 0 * (z 0 + z 1) ≤ -1}

/-- The nonattainment example is closed despite its unbounded escaping plans. -/
theorem closedUnattained_closed : IsClosed ClosedUnattainedTechnology :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le ((continuous_apply 0).mul ((continuous_apply 0).add (continuous_apply 1)))
      continuous_const)

/-- Every feasible plan has strictly negative profit at prices (1, 1). -/
theorem closedUnattained_cost_negative {z : Fin 2 → ℝ} (hz : z ∈ ClosedUnattainedTechnology) :
    (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z < 0 := by
  have hz0 : 0 < z 0 := by
    apply lt_of_le_of_ne hz.1
    intro he
    have h := hz.2
    rw [← he] at h
    norm_num at h
  simp only [dotProduct, Fin.sum_univ_two, one_mul]
  by_contra hn
  have := mul_nonneg hz0.le (le_of_not_gt hn)
  linarith [hz.2]

/-- Explicit feasible plans have profit arbitrarily close to zero from below. -/
theorem closedUnattained_near_zero {r : ℝ} (hr : r < 0) :
    ∃ z ∈ ClosedUnattainedTechnology, (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z = r / 2 := by
  let z : Fin 2 → ℝ := ![-2 / r, 2 / r + r / 2]
  have he : z 0 + z 1 = r / 2 := by dsimp [z]; ring
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · dsimp [z]
    exact (div_pos_of_neg_of_neg (by norm_num) hr).le
  · change z 0 * (z 0 + z 1) ≤ -1
    rw [he]
    dsimp [z]
    have heq : -2 / r * (r / 2) = -1 := by field_simp [hr.ne]
    exact heq.le
  · simpa only [dotProduct, Fin.sum_univ_two, one_mul] using he

/-- The extended supremum at prices (1, 1) is finite and equal to zero. -/
theorem closedUnattained_profit_zero :
    profitFn ClosedUnattainedTechnology (fun _ => 1) = 0 := by
  apply le_antisymm
  · exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (closedUnattained_cost_negative hz).le
  · by_contra hn
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hr2
    obtain ⟨z, hz, he⟩ := closedUnattained_near_zero hr
    have hb := (le_profitFn (p := fun _ => 1) hz).trans hr1.le
    rw [he] at hb
    have := EReal.coe_le_coe_iff.mp hb
    linarith

/-- The finite supremum is not attained, even though the technology is closed. -/
theorem closedUnattained_supply_empty : supply ClosedUnattainedTechnology (fun _ => 1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := profitFn_eq_of_mem_supply hz
  rw [closedUnattained_profit_zero] at he
  have hzero : (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ z = 0 := EReal.coe_eq_coe_iff.mp he.symm
  exact (closedUnattained_cost_negative hz.1).ne hzero

/-- Problem 9.10(c): the whole-space technology has finite profit exactly at zero. -/
theorem profitFn_univ_finite_domain {k : ℕ} (p : Fin k → ℝ) :
    profitFn Set.univ p < ⊤ ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    rw [profitFn_univ_nonzero hp] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [profitFn_zero (Z := Set.univ) ⟨0, Set.mem_univ _⟩]
    exact EReal.coe_lt_top 0

/-- Problem 9.10(c): whole-space extended profit is discontinuous at zero. -/
theorem profitFn_univ_not_continuous_zero {k : ℕ} [Nonempty (Fin k)] :
    ¬ContinuousAt (profitFn (Set.univ : Set (Fin k → ℝ))) 0 := by
  intro h
  have hc : Continuous (fun t : ℝ => (fun _ : Fin k => t)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (fun _ : Fin k => t)) (𝓝[>] 0) (𝓝 0) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl := h.tendsto.comp ht
  rw [profitFn_zero (Z := Set.univ) ⟨0, Set.mem_univ _⟩] at hl
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      profitFn (Set.univ : Set (Fin k → ℝ)) (fun _ => t) = ⊤ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply profitFn_univ_nonzero
    intro hz
    have hzero := congrFun hz (Classical.arbitrary (Fin k))
    exact (ne_of_gt ht) hzero
  have heq : (0 : EReal) = ⊤ := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  exact EReal.coe_ne_top 0 heq

/-- A nonclosed one-input technology excluding shutdown but approaching it. -/
def StrictNegativeTechnology : Set (Fin 1 → ℝ) := {z | z 0 < 0}

/-- Its positive-price extended profit is zero. -/
theorem strictNegative_profit_zero {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    profitFn StrictNegativeTechnology p = 0 := by
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    apply EReal.coe_le_coe_iff.mpr
    simpa only [dotProduct, Fin.sum_univ_one] using (mul_neg_of_pos_of_neg hp hz).le
  · by_contra hn
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hr2
    let z : Fin 1 → ℝ := fun _ => r / (2 * p 0)
    have hz : z ∈ StrictNegativeTechnology := div_neg_of_neg_of_pos hr (by positivity)
    have he : p ⬝ᵥ z = r / 2 := by
      simp only [dotProduct, Fin.sum_univ_one, z]
      field_simp
    have hb := (le_profitFn (p := p) hz).trans hr1.le
    rw [he] at hb
    have := EReal.coe_le_coe_iff.mp hb
    linarith

/-- Problem 9.2: unrestricted technologies with the same profit need not share shutdown. -/
theorem problem_9_2_nonidentification :
    ∃ Z W : Set (Fin 1 → ℝ), (0 : Fin 1 → ℝ) ∈ Z ∧ 0 ∉ W ∧
      ∀ p, StrictlyPositive p → profitFn Z p = 0 ∧ profitFn W p = 0 := by
  refine ⟨{0}, StrictNegativeTechnology, Set.mem_singleton 0, ?_, fun p hp => ?_⟩
  · simp [StrictNegativeTechnology]
  · exact ⟨by simp [profitFn], strictNegative_profit_zero (hp 0)⟩

/-- The nonclosed technology never attains its finite positive-price supremum. -/
theorem strictNegative_supply_empty {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    supply StrictNegativeTechnology p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := profitFn_eq_of_mem_supply hz
  rw [strictNegative_profit_zero hp] at he
  have hzero : p ⬝ᵥ z = 0 := EReal.coe_eq_coe_iff.mp he.symm
  have hneg : p ⬝ᵥ z < 0 := by
    simpa only [dotProduct, Fin.sum_univ_one] using mul_neg_of_pos_of_neg hp hz.1
  exact hneg.ne hzero

/-- The negative orthant satisfies the positive-price recession condition. -/
theorem nonpositiveTechnology_recession :
    RecessionProperty (Set.Iic (0 : Fin 1 → ℝ)) := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [dotProduct, Fin.sum_univ_one]
  exact mul_nonpos_of_nonneg_of_nonpos (hp 0).le (hz 0)

/-- Problem 9.7: at a boundary price supply can be unbounded despite recession. -/
theorem problem_9_7_zero_price_unbounded_supply :
    supply (Set.Iic (0 : Fin 1 → ℝ)) 0 = Set.Iic 0 ∧
      ¬Bornology.IsBounded (supply (Set.Iic (0 : Fin 1 → ℝ)) 0) := by
  have he : supply (Set.Iic (0 : Fin 1 → ℝ)) 0 = Set.Iic 0 := by
    ext z
    simp [supply]
  refine ⟨he, ?_⟩
  rw [he]
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let z : Fin 1 → ℝ := fun _ => -(|R| + 1)
  have hz : z ∈ Set.Iic (0 : Fin 1 → ℝ) := fun _ => by
    change -(|R| + 1) ≤ 0
    linarith [abs_nonneg R]
  have h := (norm_le_pi_norm z 0).trans (hR z hz)
  have habs : ‖z 0‖ = |R| + 1 := by
    simp only [z, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
  rw [habs] at h
  linarith [le_abs_self R]

/-- The boundary-price example is closed, convex, free-disposal and permits shutdown. -/
theorem nonpositiveTechnology_regular :
    IsClosed (Set.Iic (0 : Fin 1 → ℝ)) ∧ Convex ℝ (Set.Iic (0 : Fin 1 → ℝ)) ∧
      FreeDisposal (Set.Iic (0 : Fin 1 → ℝ)) ∧
      RecessionProperty (Set.Iic (0 : Fin 1 → ℝ)) ∧ (0 : Fin 1 → ℝ) ∈ Set.Iic 0 := by
  exact ⟨isClosed_Iic, convex_Iic _, fun _ hx _ hy => hy.trans hx,
    nonpositiveTechnology_recession, fun _ => le_rfl⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extended profit domains and continuity

Kreps, pp. 217–218 and Problem 9.10(b–c), pp. 231–232.
Finite-domain convexity, interior continuity and conjugate recession directions.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology
variable {k : ℕ}

/-- The finite domain of a function taking values in the reals together with infinity. -/
def FiniteValueDomain (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) := {p | f p < ⊤}

/-- Extended convexity implies convexity of the finite domain. -/
theorem finiteValueDomain_convex (f : (Fin k → ℝ) → EReal)
    (hbot : ∀ p, f p ≠ ⊥)
    (hc : ∀ p q (a : ℝ), 0 ≤ a → a ≤ 1 →
      f (a • p + (1 - a) • q) ≤ (a : EReal) * f p + ((1 - a : ℝ) : EReal) * f q) :
    Convex ℝ (FiniteValueDomain f) := by
  intro p hp q hq a b ha hb hab
  have h := hc p q a ha (by linarith)
  have he : b = 1 - a := by linarith
  subst b
  rw [← EReal.coe_toReal hp.ne (hbot p), ← EReal.coe_toReal hq.ne (hbot q)] at h
  apply h.trans_lt
  simp only [← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- Problem 9.10(b): the finite domain of a convex degree-one function is a convex cone. -/
theorem problem_9_10b (f : (Fin k → ℝ) → EReal) (hbot : ∀ p, f p ≠ ⊥)
    (hc : ∀ p q (a : ℝ), 0 ≤ a → a ≤ 1 →
      f (a • p + (1 - a) • q) ≤ (a : EReal) * f p + ((1 - a : ℝ) : EReal) * f q)
    (hh : ∀ p (a : ℝ), 0 ≤ a → f (a • p) = (a : EReal) * f p) :
    Convex ℝ (FiniteValueDomain f) ∧ (0 : Fin k → ℝ) ∈ FiniteValueDomain f ∧
      ∀ p ∈ FiniteValueDomain f, ∀ a : ℝ, 0 ≤ a → a • p ∈ FiniteValueDomain f := by
  refine ⟨finiteValueDomain_convex f hbot hc, ?_, ?_⟩
  · have h := hh 0 0 le_rfl
    simp only [zero_smul, EReal.coe_zero, zero_mul] at h
    change f 0 < ⊤
    rw [h]; exact EReal.coe_lt_top 0
  · intro p hp a ha
    change f (a • p) < ⊤
    rw [hh p a ha, ← EReal.coe_toReal hp.ne (hbot p), ← EReal.coe_mul]
    exact EReal.coe_lt_top _

/-- Extended profit is lower semicontinuous as a supremum of continuous linear functions. -/
theorem profitFn_lowerSemicontinuous (Z : Set (Fin k → ℝ)) :
    LowerSemicontinuous (profitFn Z) := by
  apply lowerSemicontinuous_iSup
  intro z
  apply lowerSemicontinuous_iSup
  intro _
  exact (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun p => p ⬝ᵥ z)).lowerSemicontinuous

/-- A nonempty technology has no negative-infinite profit value. -/
theorem profitFn_not_bot {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) (p : Fin k → ℝ) :
    profitFn Z p ≠ ⊥ := by
  obtain ⟨z, hz⟩ := hne
  intro h
  have hb := le_profitFn (p := p) hz
  rw [h] at hb
  exact (EReal.bot_lt_coe _).not_ge hb

/-- Real profit is convex on the domain where the extended supremum is finite. -/
theorem profit_convexOn_finiteDomain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ConvexOn ℝ (FiniteValueDomain (profitFn Z)) (profit Z) := by
  have hc := finiteValueDomain_convex (profitFn Z) (profitFn_not_bot hne)
    (fun p q a ha ha1 => proposition_9_3_convex Z p q ha ha1)
  refine ⟨hc, ?_⟩
  intro p hp q hq a b ha hb hab
  have h := proposition_9_3_convex Z p q ha (by linarith)
  have hm := hc hp hq ha hb hab
  have he : b = 1-a := by linarith
  subst b
  rw [profitFn_eq_coe hne (profitFn_lt_top_iff.mp hm),
    profitFn_eq_coe hne (profitFn_lt_top_iff.mp hp),
    profitFn_eq_coe hne (profitFn_lt_top_iff.mp hq)] at h
  simp only [← EReal.coe_mul, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Problem 9.10(c): real profit is continuous on the interior of its finite domain. -/
theorem profit_continuousOn_interior_domain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ContinuousOn (profit Z) (interior (FiniteValueDomain (profitFn Z))) :=
  (profit_convexOn_finiteDomain hne).continuousOn_interior

/-- Outside the closure of the finite domain, extended profit is constantly infinity. -/
theorem profitFn_continuousOn_interior_complement (Z : Set (Fin k → ℝ)) :
    ContinuousOn (profitFn Z) (interior ((FiniteValueDomain (profitFn Z))ᶜ)) := by
  apply (continuousOn_const : ContinuousOn (fun _ : Fin k → ℝ => (⊤ : EReal)) _).congr
  intro p hp
  have hn : ¬profitFn Z p < ⊤ := interior_subset hp
  exact top_unique (le_of_not_gt hn)

/-- Lower semicontinuity implies continuity at every infinite-profit price. -/
theorem profitFn_continuousAt_top (Z : Set (Fin k → ℝ)) {p : Fin k → ℝ}
    (hp : profitFn Z p = ⊤) : ContinuousAt (profitFn Z) p := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact profitFn_lowerSemicontinuous Z p a ha
  · intro b hb
    rw [hp] at hb
    exact False.elim ((not_lt_of_ge le_top) hb)

/-- Extended profit is continuous on the interior of its finite domain. -/
theorem profitFn_continuousOn_interior_domain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ContinuousOn (profitFn Z) (interior (FiniteValueDomain (profitFn Z))) := by
  apply (continuous_coe_real_ereal.comp_continuousOn
    (profit_continuousOn_interior_domain hne)).congr
  intro p hp
  have hp' : p ∈ FiniteValueDomain (profitFn Z) := interior_subset hp
  exact profitFn_eq_coe hne (profitFn_lt_top_iff.mp hp')

/-- Directions with nonpositive value at every finite-domain price (pp. 217–218). -/
def NegativeFiniteDomainCone (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) :=
  {d | ∀ p ∈ FiniteValueDomain f, p ⬝ᵥ d ≤ 0}

/-- The intersection of all extended support inequalities, including infinite values. -/
def RecoveredExtendedTechnology (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) :=
  {z | ∀ p, ((p ⬝ᵥ z : ℝ) : EReal) ≤ f p}

/-- The conjugate direction set is a convex cone containing zero. -/
theorem negativeFiniteDomainCone_geometry (f : (Fin k → ℝ) → EReal) :
    Convex ℝ (NegativeFiniteDomainCone f) ∧ (0 : Fin k → ℝ) ∈ NegativeFiniteDomainCone f ∧
      ∀ d ∈ NegativeFiniteDomainCone f, ∀ a : ℝ, 0 ≤ a → a • d ∈ NegativeFiniteDomainCone f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _ p hp
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx p hp))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy p hp))
  · intro p _; simp
  · intro d hd a ha p hp
    simp only [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hd p hp)

/-- Adding a conjugate-cone direction preserves every recovered production plan. -/
theorem recoveredExtendedTechnology_add_direction {f : (Fin k → ℝ) → EReal}
    {z d : Fin k → ℝ} (hz : z ∈ RecoveredExtendedTechnology f)
    (hd : d ∈ NegativeFiniteDomainCone f) : z + d ∈ RecoveredExtendedTechnology f := by
  intro p
  by_cases hp : f p < ⊤
  · have hb : ((p ⬝ᵥ (z+d) : ℝ) : EReal) ≤ ((p ⬝ᵥ z : ℝ) : EReal) := by
      apply EReal.coe_le_coe_iff.mpr
      rw [dotProduct_add]
      linarith [hd p hp]
    exact hb.trans (hz p)
  · have he : f p = ⊤ := top_unique (le_of_not_gt hp)
    rw [he]; exact le_top

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal square-root technology

Kreps, Problem 9.10(c), p. 232. The domain, exact profit formula and
relative boundary discontinuity are proved for the displayed technology.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- The literal Problem 9.10(c) technology: nonpositive input and output below its square root. -/
def SqrtTechnology : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0 ∧ z 1 ≤ Real.sqrt |z 0|}

/-- The square-root technology is closed. -/
theorem sqrtTechnology_closed : IsClosed SqrtTechnology :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 1) ((continuous_apply 0).abs.sqrt))

/-- Shutdown is feasible in the square-root technology. -/
theorem sqrtTechnology_zero : (0 : Fin 2 → ℝ) ∈ SqrtTechnology := by
  norm_num [SqrtTechnology]

/-- The parabola parametrizes feasible boundary plans. -/
theorem sqrtTechnology_plan (t : ℝ) : (![-t^2, t] : Fin 2 → ℝ) ∈ SqrtTechnology := by
  simp only [SqrtTechnology, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · nlinarith [sq_nonneg t]
  · simpa only [abs_neg, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq_eq_abs] using le_abs_self t

/-- Completing the square bounds profit at positive input and nonnegative output prices. -/
theorem sqrtTechnology_profit_bound {p z : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1)
    (hz : z ∈ SqrtTechnology) : p ⬝ᵥ z ≤ (p 1)^2 / (4 * p 0) := by
  have hz0 : 0 ≤ -z 0 := neg_nonneg.mpr hz.1
  have ht := Real.sq_sqrt hz0
  have hz1 : z 1 ≤ Real.sqrt (-z 0) := by
    simpa only [abs_of_nonpos hz.1] using hz.2
  have hm := mul_le_mul_of_nonneg_left hz1 hq
  have hs := sq_nonneg (2 * p 0 * Real.sqrt (-z 0) - p 1)
  have he := congrArg (fun t : ℝ => 4 * (p 0)^2 * t) ht
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * p 0 by positivity)
  simp only [dotProduct, Fin.sum_univ_two]
  apply (le_div_iff₀ (show 0 < 4 * p 0 by positivity)).mpr
  nlinarith

/-- The explicit maximizing boundary plan attains the profit bound. -/
theorem sqrtTechnology_profit_attained {p : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1) :
    ∃ z ∈ supply SqrtTechnology p, p ⬝ᵥ z = (p 1)^2 / (4 * p 0) := by
  let t := p 1 / (2 * p 0)
  let z : Fin 2 → ℝ := ![-t^2, t]
  have hz := sqrtTechnology_plan t
  have he : p ⬝ᵥ z = (p 1)^2 / (4 * p 0) := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [t]
    field_simp
    ring
  refine ⟨z, ⟨hz, fun y hy => ?_⟩, he⟩
  rw [he]
  exact sqrtTechnology_profit_bound hp hq hy

/-- Problem 9.10(c): exact real and extended finite-profit formulas. -/
theorem sqrtTechnology_profit_formula {p : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1) :
    profit SqrtTechnology p = (p 1)^2 / (4 * p 0) ∧
      profitFn SqrtTechnology p = (((p 1)^2 / (4 * p 0) : ℝ) : EReal) := by
  obtain ⟨z, hz, he⟩ := sqrtTechnology_profit_attained hp hq
  exact ⟨(profit_eq_of_mem_supply hz).trans he,
    (profitFn_eq_of_mem_supply hz).trans (congrArg _ he)⟩

/-- A negative input price yields infinite profit. -/
theorem sqrtTechnology_profit_top_input {p : Fin 2 → ℝ} (hp : p 0 < 0) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (max R 0 + 1) / (-p 0)
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) (neg_pos.mpr hp)
  let z : Fin 2 → ℝ := ![-t, 0]
  have hz : z ∈ SqrtTechnology := by
    exact ⟨ht.le |> neg_nonpos.mpr, Real.sqrt_nonneg _⟩
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  have he : p ⬝ᵥ z = max R 0 + 1 := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, mul_neg]
    dsimp [t]
    field_simp [hp.ne]
  rw [he]
  linarith [le_max_left R 0]

/-- A negative output price yields infinite profit through free output disposal. -/
theorem sqrtTechnology_profit_top_output {p : Fin 2 → ℝ} (hq : p 1 < 0) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (max R 0 + 1) / (-p 1)
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) (neg_pos.mpr hq)
  let z : Fin 2 → ℝ := ![0, -t]
  have hz : z ∈ SqrtTechnology := by
    refine ⟨le_rfl, ?_⟩
    simpa only [z, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, Real.sqrt_zero]
      using neg_nonpos.mpr ht.le
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  have he : p ⬝ᵥ z = max R 0 + 1 := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, mul_neg]
    dsimp [t]
    field_simp [hq.ne]
  rw [he]
  linarith [le_max_left R 0]

/-- Free input and a positive output price yield infinite profit. -/
theorem sqrtTechnology_profit_top_zero_input {p : Fin 2 → ℝ} (hp : p 0 = 0) (hq : 0 < p 1) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (R + 1) / p 1
  have hz := sqrtTechnology_plan t
  refine ⟨p ⬝ᵥ ![-t^2, t], ⟨_, hz, rfl⟩, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hp, zero_mul, zero_add]
  dsimp [t]
  rw [mul_div_cancel₀ _ hq.ne']
  linarith

/-- Problem 9.10(c): the exact finite-profit domain, including the isolated boundary origin. -/
theorem sqrtTechnology_finite_domain (p : Fin 2 → ℝ) :
    profitFn SqrtTechnology p < ⊤ ↔ (0 < p 0 ∧ 0 ≤ p 1) ∨ p = 0 := by
  constructor
  · intro h
    have hp : 0 ≤ p 0 := by
      by_contra hn
      rw [sqrtTechnology_profit_top_input (lt_of_not_ge hn)] at h
      exact lt_irrefl _ h
    have hq : 0 ≤ p 1 := by
      by_contra hn
      rw [sqrtTechnology_profit_top_output (lt_of_not_ge hn)] at h
      exact lt_irrefl _ h
    rcases hp.eq_or_lt with hp | hp
    · right
      have hq0 : p 1 = 0 := by
        by_contra hn
        have hq' := lt_of_le_of_ne hq (Ne.symm hn)
        rw [sqrtTechnology_profit_top_zero_input hp.symm hq'] at h
        exact lt_irrefl _ h
      funext i
      fin_cases i <;> simp [hp, hq0]
    · exact Or.inl ⟨hp, hq⟩
  · rintro (⟨hp, hq⟩ | rfl)
    · rw [(sqrtTechnology_profit_formula hp hq).2]
      exact EReal.coe_lt_top _
    · rw [profitFn_zero ⟨0, sqrtTechnology_zero⟩]
      exact EReal.coe_lt_top 0

/-- Zero prices give zero real profit. -/
theorem sqrtTechnology_profit_zero : profit SqrtTechnology 0 = 0 := by
  have hz : (0 : Fin 2 → ℝ) ∈ supply SqrtTechnology 0 :=
    ⟨sqrtTechnology_zero, fun _ _ => by simp⟩
  simpa using profit_eq_of_mem_supply hz

/-- Profit fails continuity at zero even relative to its finite-profit domain. -/
theorem sqrtTechnology_boundary_discontinuous :
    ¬ContinuousWithinAt (profit SqrtTechnology) {p | profitFn SqrtTechnology p < ⊤} 0 := by
  intro h
  have hc : Continuous (fun t : ℝ => (![t^2, t] : Fin 2 → ℝ)) := by fun_prop
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => (![t^2, t] : Fin 2 → ℝ)) (𝓝[>] 0)
      (𝓝[{p | profitFn SqrtTechnology p < ⊤}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h0 : (![0^2, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> norm_num
      simpa only [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos] with t ht
      exact (sqrtTechnology_finite_domain _).mpr (Or.inl ⟨sq_pos_of_pos ht, ht.le⟩)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      profit SqrtTechnology (![t^2, t] : Fin 2 → ℝ) = 1 / 4 := by
    filter_upwards [hpos] with t ht
    rw [(sqrtTechnology_profit_formula (p := ![t^2, t]) (sq_pos_of_pos ht) ht.le).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  have hl := h.tendsto.comp ht
  rw [sqrtTechnology_profit_zero] at hl
  have heq : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  norm_num at heq

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive production

Kreps, Problem 9.5, p. 230. Neither additivity nor increasing returns implies
the other. Profit is nonpositive or infinite; shutdown strengthens this to zero or infinity.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand

/-- Problem 9.5: feasible plans can be operated together by adding their netputs. -/
def AdditiveTechnology {k : ℕ} (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ w ∈ Z, z + w ∈ Z

/-- Additivity permits every positive integer number of copies of a feasible plan. -/
theorem additive_nat_succ_smul {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) {z : Fin k → ℝ} (hz : z ∈ Z) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) • z ∈ Z := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have h := hZ _ ih z hz
    simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul] using h

/-- A profitable feasible plan can be replicated to yield infinite profit. -/
theorem additive_positive_profit_top {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) {z p : Fin k → ℝ} (hz : z ∈ Z) (hp : 0 < p ⬝ᵥ z) :
    profitFn Z p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (p ⬝ᵥ z))
  refine ⟨p ⬝ᵥ (((n + 1 : ℕ) : ℝ) • z),
    ⟨_, additive_nat_succ_smul hZ hz n, rfl⟩, ?_⟩
  rw [dotProduct_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h := (div_lt_iff₀ hp).mp hn
  nlinarith

/-- Additive technology has nonpositive profit or infinite profit, without assuming shutdown. -/
theorem problem_9_5b {k : ℕ} {Z : Set (Fin k → ℝ)} (hZ : AdditiveTechnology Z)
    (p : Fin k → ℝ) : profitFn Z p ≤ 0 ∨ profitFn Z p = ⊤ := by
  by_cases h : ∀ z ∈ Z, p ⬝ᵥ z ≤ 0
  · left
    exact profitFn_le fun z hz => by exact_mod_cast h z hz
  · push Not at h
    obtain ⟨z, hz, hp⟩ := h
    exact Or.inr (additive_positive_profit_top hZ hz hp)

/-- With shutdown feasible, additive technology has zero or infinite profit. -/
theorem additive_shutdown_profit {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hZ : AdditiveTechnology Z) (h0 : (0 : Fin k → ℝ) ∈ Z) (p : Fin k → ℝ) :
    profitFn Z p = 0 ∨ profitFn Z p = ⊤ := by
  rcases problem_9_5b hZ p with h | h
  · left
    exact le_antisymm h (by simpa using le_profitFn (p := p) h0)
  · exact Or.inr h

/-- Integer nonnegative outputs, an additive technology with indivisible scale. -/
def IntegerOutputTechnology : Set (Fin 1 → ℝ) := {z | ∃ n : ℕ, z 0 = n}

/-- Integer outputs are additive. -/
theorem integerOutput_additive : AdditiveTechnology IntegerOutputTechnology := by
  rintro z ⟨n, hn⟩ w ⟨m, hm⟩
  exact ⟨n + m, by simp only [Pi.add_apply, hn, hm, Nat.cast_add]⟩

/-- Problem 9.5(a): additivity does not imply increasing returns. -/
theorem integerOutput_not_increasingReturns : ¬IncreasingReturns IntegerOutputTechnology := by
  intro h
  have hz : (fun _ : Fin 1 => (1 : ℝ)) ∈ IntegerOutputTechnology := ⟨1, by norm_num⟩
  obtain ⟨n, hn⟩ := h _ hz (3 / 2) (by norm_num)
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hn
  have ha : (1 : ℝ) < n := by linarith
  have hb : (n : ℝ) < 2 := by linarith
  have ha' : 1 < n := by exact_mod_cast ha
  have hb' : n < 2 := by exact_mod_cast hb
  omega

/-- The two coordinate axes, admitting scaling but not joint operation across axes. -/
def AxesTechnology : Set (Fin 2 → ℝ) := {z | z 0 = 0 ∨ z 1 = 0}

/-- The union of the axes has increasing returns. -/
theorem axes_increasingReturns : IncreasingReturns AxesTechnology := by
  intro z hz a _
  rcases hz with h | h
  · left; simp only [Pi.smul_apply, smul_eq_mul, h, mul_zero]
  · right; simp only [Pi.smul_apply, smul_eq_mul, h, mul_zero]

/-- Problem 9.5(a): increasing returns does not imply additivity. -/
theorem axes_not_additive : ¬AdditiveTechnology AxesTechnology := by
  intro h
  have hz : (![1, 0] : Fin 2 → ℝ) ∈ AxesTechnology := Or.inr (by simp)
  have hw : (![0, 1] : Fin 2 → ℝ) ∈ AxesTechnology := Or.inl (by simp)
  have hc := h _ hz _ hw
  norm_num [AxesTechnology] at hc

/-- Strictly negative finite profit is possible without shutdown, even with additivity. -/
theorem additive_strictly_negative_profit :
    AdditiveTechnology (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) ∧
      profitFn (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) (fun _ => 1) = -1 := by
  constructor
  · intro z hz w hw i
    have hz' := hz i
    have hw' := hw i
    change z i + w i ≤ -1
    linarith
  · have hs : (fun _ : Fin 1 => (-1 : ℝ)) ∈
        supply (Set.Iic (fun _ : Fin 1 => (-1 : ℝ))) (fun _ => 1) := by
      refine ⟨fun _ => le_rfl, ?_⟩
      intro z hz
      simpa only [dotProduct, Fin.sum_univ_one, one_mul] using hz 0
    simpa only [dotProduct, Fin.sum_univ_one, one_mul, EReal.coe_neg,
      EReal.coe_one] using profitFn_eq_of_mem_supply hs

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity of projected supply

Kreps, Problem 9.4, p. 230. The primitive recession and closedness assumptions
give continuity of a uniquely determined quantity, without unique full production plans.
The argument extends the existing Chapter 9 selection theorem to continuous observables.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Any continuous observable of optimal plans has continuous local selections at a singleton
image. -/
theorem continuousAt_projected_supply {P W : Type*} [TopologicalSpace P]
    [TopologicalSpace W] {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {π : P → Fin k → ℝ} {t : P} (hπ : ContinuousAt π t)
    (hfin : ∀ᶠ p in 𝓝 (π t), BddAbove ((fun z => p ⬝ᵥ z) '' Z))
    (g : (Fin k → ℝ) → W) (hg : Continuous g) (q : P → W)
    (hs : g '' supply Z (π t) = {q t})
    (hq : ∀ᶠ r in 𝓝 t, q r ∈ g '' supply Z (π r)) : ContinuousAt q t := by
  rw [continuousAt_def]
  intro U hU
  obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.mp hU
  have hu := supply_upperHemicontinuousAt hcl hne hfin
  have hsub : supply Z (π t) ⊆ g ⁻¹' V := by
    intro z hz
    have he : g z = q t := Set.mem_singleton_iff.mp (hs ▸ ⟨z, hz, rfl⟩)
    simpa only [Set.mem_preimage, he] using htV
  have hv := hu.forall_isOpen (g ⁻¹' V) (hVo.preimage hg) hsub
  filter_upwards [hπ.tendsto.eventually hv, hq] with r hr hqr
  obtain ⟨z, hz, he⟩ := hqr
  change q r ∈ U
  rw [← he]
  exact hVU (hr hz)

/-- Problem 9.4: a uniquely determined coordinate of supply varies continuously on its price
interval. -/
theorem problem_9_4 {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) (hrec : RecessionProperty Z) (p : Fin k → ℝ)
    (i : Fin k) (hp : ∀ j, j ≠ i → 0 < p j) {a b : ℝ}
    (hpos : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ)) (q : ℝ → ℝ)
    (hs : ∀ t ∈ Set.Ioo a b,
      (fun z : Fin k → ℝ => z i) '' supply Z (Function.update p i t) = {q t}) :
    ContinuousOn q (Set.Ioo a b) := by
  intro t ht
  have htpos : StrictlyPositive (Function.update p i t) := by
    intro j
    by_cases hji : j = i
    · subst j; simpa using hpos ht
    · simpa only [Function.update_of_ne hji] using hp j hji
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_projected_supply hcl hne
    (π := fun t => Function.update p i t) (by fun_prop)
    (finitePositiveProfit_eventually (finitePositiveProfit_of_recession hrec) htpos)
    (fun z => z i) (continuous_apply i) q (hs t ht)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [hs r hr]
  rfl

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The upper identified technology and recession

Kreps, p. 210. The finite-data upper identified set has closed convex disposal
geometry but fails recession for at least two goods. The one-good exception is explicit.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand

/-- The recession property forces every feasible unbounded ray to point weakly downward. -/
theorem recession_nonpositive_ray {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) (z v : Fin k → ℝ)
    (hv : ∀ t : ℝ, 0 ≤ t → z + t • v ∈ Z) : v ≤ 0 := by
  apply nonpos_of_positive_tests
  intro p hp
  by_contra hn
  have hpos : 0 < p ⬝ᵥ v := lt_of_not_ge hn
  obtain ⟨M, hM⟩ := finitePositiveProfit_of_recession hrec p hp
  let t := (|M - p ⬝ᵥ z| + 1) / (p ⬝ᵥ v)
  have ht : 0 ≤ t := le_of_lt (div_pos (by positivity) hpos)
  have hbound := hM ⟨z + t • v, hv t ht, rfl⟩
  change p ⬝ᵥ (z + t • v) ≤ M at hbound
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hbound
  have he : t * (p ⬝ᵥ v) = |M - p ⬝ᵥ z| + 1 := div_mul_cancel₀ _ hpos.ne'
  rw [he] at hbound
  linarith [le_abs_self (M - p ⬝ᵥ z)]

/-- The upper identified technology is closed, convex and free-disposal at nonnegative prices. -/
theorem productionUpperSet_geometry {I : Type*} {k : ℕ}
    (p z : I → Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IsClosed (ProductionUpperSet p z) ∧ Convex ℝ (ProductionUpperSet p z) ∧
      FreeDisposal (ProductionUpperSet p z) := by
  refine ⟨?_, ?_, ?_⟩
  · have he : ProductionUpperSet p z = ⋂ i, {w | p i ⬝ᵥ w ≤ p i ⬝ᵥ z i} := by
      ext w; simp [ProductionUpperSet]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · intro x hx y hy a b ha hb hab i
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc a * (p i ⬝ᵥ x) + b * (p i ⬝ᵥ y) ≤
        a * (p i ⬝ᵥ z i) + b * (p i ⬝ᵥ z i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
            (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = p i ⬝ᵥ z i := by rw [← add_mul, hab, one_mul]
  · intro x hx y hy i
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hp i j)).trans
      (hx i)

/-- Page 210: finite strictly positive-price data leave an escaping ray when there are at least
two goods. -/
theorem productionUpperSet_not_recession {I : Type*} [Finite I] {k : ℕ}
    (p z : I → Fin (k + 2) → ℝ) (hp : ∀ i, StrictlyPositive (p i))
    (hne : (ProductionUpperSet p z).Nonempty) : ¬RecessionProperty (ProductionUpperSet p z) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let M := ∑ i, |p i 0 / p i 1|
  let v : Fin (k + 2) → ℝ := Pi.single 0 1 - M • Pi.single 1 1
  have hdir : ∀ i, p i ⬝ᵥ v ≤ 0 := by
    intro i
    have hb : |p i 0 / p i 1| ≤ M :=
      Finset.single_le_sum (fun j _ => abs_nonneg (p j 0 / p j 1)) (Finset.mem_univ i)
    have hr : p i 0 / p i 1 ≤ M := (le_abs_self _).trans hb
    have hm := (div_le_iff₀ (hp i 1)).mp hr
    simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    linarith
  obtain ⟨x, hx⟩ := hne
  intro hrec
  have hv := recession_nonpositive_ray hrec x v (by
    intro t ht i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hdir i))).trans
      (hx i))
  have hzero := hv 0
  norm_num [v, Pi.single_apply] at hzero

/-- The page 210 failure requires dimension at least two: this one-good identified set has
recession. -/
theorem one_good_upperSet_recession :
    RecessionProperty (ProductionUpperSet (fun _ : Unit => (fun _ : Fin 1 => (1 : ℝ)))
      (fun _ => 0)) := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hz ()
  simp only [dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply] at h ⊢
  exact mul_nonpos_of_nonneg_of_nonpos (hp 0).le h

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Differentiable profit and supply criteria

Kreps, Section 9.8, especially p. 222. A twice differentiable profit candidate is
rationalizable exactly when it is homogeneous of degree one and its Hessian is
positive semidefinite. A differentiable supply candidate is rationalizable exactly
when it is homogeneous of degree zero with symmetric positive semidefinite Jacobian.

The converse constructs the closed convex free-disposal technology, proves recession,
and establishes actual singleton supply. Convexity is derived along line segments;
neither rationalization nor convexity is assumed in the sufficient criteria.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A positive semidefinite derivative of the gradient gives convexity on any convex domain. -/
theorem convex_of_gradient_derivative_nonnegative {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : Convex ℝ S) {f : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ}
    {D : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hf : ∀ p ∈ S, HasFDerivAt f (dualityDotCLM (g p)) p)
    (hg : ∀ p ∈ S, HasFDerivAt g (D p) p)
    (hD : ∀ p ∈ S, ∀ v, 0 ≤ v ⬝ᵥ D p v) : ConvexOn ℝ S f := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let l := fun t : ℝ => x + t • v
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ S := by
    intro t ht
    have h := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    convert h using 1
    dsimp [l, v]
    module
  have hld : ∀ t, HasDerivAt l v t := fun t => by
    simpa [l] using ((hasDerivAt_id t).smul_const v).const_add x
  have hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f (l t)) (g (l t) ⬝ᵥ v) t := by
    intro t ht
    simpa only [Function.comp_def, dualityDotCLM_apply] using
      (hf _ (hl t ht)).comp_hasDerivAt t (hld t)
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g (l t) ⬝ᵥ v) (v ⬝ᵥ D (l t) v) t := by
    intro t ht
    have h := (dualityDotCLM v).hasFDerivAt.comp_hasDerivAt t
      ((hg _ (hl t ht)).comp_hasDerivAt t (hld t))
    simpa only [Function.comp_def, dualityDotCLM_apply, dotProduct_comm] using h
  have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => f (l t)) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => g (l t) ⬝ᵥ v)
      (f'' := fun t => v ⬝ᵥ D (l t) v) (convex_Icc 0 1)
    · exact fun t ht => (hfd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hfd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (hgd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hD _ (hl t (interior_subset ht)) v
  have h := hc.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by dsimp [l, v]; module
  have hb' : l b = a • x + b • y := by
    rw [show a = 1 - b by linarith]
    dsimp [l, v]
    module
  simpa only [h0, h1, hb', smul_eq_mul] using h

/-- Euler identity for a differentiable degree-zero supply candidate on positive prices. -/
theorem homogeneous_zero_derivative {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hh : ∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p)
    {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)} (hD : HasFDerivAt z D p) : D p = 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hD' : HasFDerivAt z D ((1 : ℝ) • p) := by simpa using hD
  have hd := hD'.comp_hasDerivAt (1 : ℝ) hl
  have he : (fun t : ℝ => z (t • p)) =ᶠ[𝓝 1] fun _ => z p := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hh p hp t ht
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

/-- A symmetric Jacobian defines a symmetric bilinear form. -/
theorem symmetric_jacobian_dot {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (hs : ∀ i j, jacobian D i j = jacobian D j i) (v w : Fin k → ℝ) :
    v ⬝ᵥ D w = w ⬝ᵥ D v := by
  have ht : (jacobian D).transpose = jacobian D := Matrix.ext fun i j => hs j i
  rw [← jacobian_mulVec, ← jacobian_mulVec]
  conv_lhs => rw [← ht]
  exact Matrix.dotProduct_transpose_mulVec _ _ _

/-- Symmetry and the Euler identity make candidate supply the gradient of its implicit profit. -/
theorem candidate_supply_profit_derivative {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    {p : Fin k → ℝ} {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hd : HasFDerivAt z D p) (he : D p = 0)
    (hs : ∀ i j, jacobian D i j = jacobian D j i) :
    HasFDerivAt (fun q => q ⬝ᵥ z q) (dualityDotCLM (z p)) p := by
  have hd' : HasFDerivAt (fun q => ∑ i, q i * z q i)
      (∑ i, (p i • ((ContinuousLinearMap.proj i).comp D) +
        z p i • ContinuousLinearMap.proj i)) p := by
    apply HasFDerivAt.fun_sum
    intro i _
    have hz : HasFDerivAt (fun q => z q i) ((ContinuousLinearMap.proj i).comp D) p := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hd)
    exact (hasFDerivAt_apply i p).mul hz
  have heq : (∑ i, (p i • ((ContinuousLinearMap.proj i).comp D) +
        z p i • ContinuousLinearMap.proj i)) = dualityDotCLM (z p) := by
    ext v
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
      dualityDotCLM_apply]
    change p ⬝ᵥ D v + z p ⬝ᵥ v = z p ⬝ᵥ v
    rw [symmetric_jacobian_dot D hs p v, he, dotProduct_zero, zero_add]
  exact heq ▸ hd'

/-- A nonnegative Hessian implies convexity of the twice differentiable profit candidate. -/
theorem profit_hessian_convex {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p)
    (hH : ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p)) :
    ConvexOn ℝ (posPrices k) π := by
  apply convex_of_gradient_derivative_nonnegative (g := fun q => gradientVec (fderiv ℝ π q))
    (D := fun q => fderiv ℝ (fun q => gradientVec (fderiv ℝ π q)) q)
    (exp_convex_strictlyPositive k)
  · intro p hp
    rw [dualityDotCLM_gradientVec]
    exact (hf p hp).hasFDerivAt
  · exact fun p hp => (hg p hp).hasFDerivAt
  · intro p hp v
    simpa only [PosSemidefMWG, hessianMatrix, jacobian_mulVec] using hH p hp v

/-- Page 222: the Hessian and homogeneity criteria construct an attained finite profit function. -/
theorem smooth_profit_criterion {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hh : HD1OnPos π)
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p)
    (hH : ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p)) :
    IsClosed (RecoveredTechnology π) ∧ Convex ℝ (RecoveredTechnology π) ∧
      FreeDisposal (RecoveredTechnology π) ∧ RecessionProperty (RecoveredTechnology π) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supply (RecoveredTechnology π) p).Nonempty ∧
          profitFn (RecoveredTechnology π) p = (π p : EReal) :=
  proposition_9_14 (profit_hessian_convex hf hg hH) hh

/-- Page 222: homogeneous symmetric positive semidefinite supply is the unique supply of a firm. -/
theorem smooth_supply_criterion {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hh : ∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p)
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p)
    (hs : ∀ p, StrictlyPositive p → ∀ i j,
      jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i)
    (hD : ∀ p, StrictlyPositive p → PosSemidefMWG (jacobian (fderiv ℝ z p))) :
    ∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p →
        supply Z p = {z p} ∧ profitFn Z p = ((p ⬝ᵥ z p : ℝ) : EReal) := by
  let π := fun p => p ⬝ᵥ z p
  have hder : ∀ p, StrictlyPositive p → HasFDerivAt π (dualityDotCLM (z p)) p := by
    intro p hp
    exact candidate_supply_profit_derivative (hd p hp).hasFDerivAt
      (homogeneous_zero_derivative hh hp (hd p hp).hasFDerivAt) (hs p hp)
  have hconv : ConvexOn ℝ (posPrices k) π := by
    apply convex_of_gradient_derivative_nonnegative (exp_convex_strictlyPositive k)
      hder (fun p hp => (hd p hp).hasFDerivAt)
    intro p hp v
    simpa only [jacobian_mulVec] using hD p hp v
  have hhom : HD1OnPos π := by
    intro p hp a ha
    simp only [π, hh p hp a ha, smul_dotProduct, smul_eq_mul]
  have htech := proposition_9_14 hconv hhom
  refine ⟨RecoveredTechnology π, htech.1, htech.2.1, htech.2.2.1, htech.2.2.2.1, ?_⟩
  intro p hp
  have hz : z p ∈ supply (RecoveredTechnology π) p := by
    have hsupport : ∀ q, StrictlyPositive q → π p + z p ⬝ᵥ (q - p) ≤ π q := by
      intro q hq
      have h := integ_concave_le_tangent hconv.neg hp hq (hder p hp).neg
      simp only [Pi.neg_apply, neg_apply, dualityDotCLM_apply] at h
      linarith
    obtain ⟨he, hmem⟩ := homogeneous_subgradient_linear hhom hp hsupport
    exact ⟨hmem, fun w hw => (hw ⟨p, hp⟩).trans_eq he.symm⟩
  have heq : ∀ᶠ q in 𝓝 p, profit (RecoveredTechnology π) q = π q := by
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    obtain ⟨w, hw, hval⟩ := recoveredTechnology_attainment hconv hhom hq
    exact (profit_eq_of_mem_supply hw).trans hval
  have hdπ : DifferentiableAt ℝ (profit (RecoveredTechnology π)) p :=
    (hder p hp).differentiableAt.congr_of_eventuallyEq heq
  obtain ⟨w, hw, _⟩ := proposition_9_21 htech.1 ⟨z p, hz.1⟩
    (finitePositiveProfit_eventually
      (finitePositiveProfit_of_recession htech.2.2.2.1) hp) hdπ
  have hzw : z p = w := by simpa only [hw, Set.mem_singleton_iff] using hz
  exact ⟨hzw ▸ hw, (htech.2.2.2.2 p hp).2⟩

/-- Actual differentiable singleton supply satisfies all three practical criteria. -/
theorem smooth_supply_necessary {k : ℕ} {Z : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ∀ p, StrictlyPositive p → supply Z p = {z p})
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p) :
    (∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p) ∧
      ∀ p, StrictlyPositive p →
        (∀ i j, jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i) ∧
        PosSemidefMWG (jacobian (fderiv ℝ z p)) := by
  constructor
  · intro p hp a ha
    have hpa : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
    apply Set.singleton_injective
    rw [← hz _ hpa, proposition_5_C_1_iv Z p ha, hz p hp]
  · intro p hp
    have hsel : ∀ᶠ q in 𝓝 p, z q ∈ supply Z q := by
      filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
      rw [hz q hq]
      rfl
    exact ⟨proposition_5_C_1_vii_symm hsel (hd p hp).hasFDerivAt,
      proposition_5_C_1_vii_psd hsel (hd p hp).hasFDerivAt⟩

/-- The exact differentiable supply rationalization criterion, including the constructed
technology. -/
theorem smooth_supply_iff {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hd : ∀ p, StrictlyPositive p → DifferentiableAt ℝ z p) :
    (∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p → supply Z p = {z p}) ↔
    (∀ p, StrictlyPositive p → ∀ a : ℝ, 0 < a → z (a • p) = z p) ∧
      ∀ p, StrictlyPositive p →
        (∀ i j, jacobian (fderiv ℝ z p) i j = jacobian (fderiv ℝ z p) j i) ∧
        PosSemidefMWG (jacobian (fderiv ℝ z p)) := by
  constructor
  · rintro ⟨Z, _, _, _, _, hZ⟩
    exact smooth_supply_necessary hZ hd
  · rintro ⟨hh, hD⟩
    obtain ⟨Z, hc, hv, hf, hr, hz⟩ := smooth_supply_criterion hh hd
      (fun p hp => (hD p hp).1) (fun p hp => (hD p hp).2)
    exact ⟨Z, hc, hv, hf, hr, fun p hp => (hz p hp).1⟩

/-- An actual smooth finite profit function is degree-one homogeneous with nonnegative Hessian. -/
theorem smooth_profit_necessary {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {π : (Fin k → ℝ) → ℝ}
    (hπ : ∀ p, StrictlyPositive p → profitFn Z p = (π p : EReal))
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p) :
    HD1OnPos π ∧ ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p) := by
  have hfin : FinitePositiveProfit Z := by
    intro p hp
    apply profitFn_lt_top_iff.mp
    rw [hπ p hp]
    exact EReal.coe_lt_top _
  have hreal : ∀ p, StrictlyPositive p → profit Z p = π p := by
    intro p hp
    exact EReal.coe_eq_coe_iff.mp ((profitFn_eq_coe hne (hfin p hp)).symm.trans (hπ p hp))
  have heq : ∀ p, StrictlyPositive p → profit Z =ᶠ[𝓝 p] π := by
    intro p hp
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    exact hreal q hq
  have hsingle : ∀ p, StrictlyPositive p →
      supply Z p = {gradientVec (fderiv ℝ π p)} := by
    intro p hp
    obtain ⟨w, hw, hder⟩ := proposition_9_21 hcl hne
      (finitePositiveProfit_eventually hfin hp)
      ((hf p hp).congr_of_eventuallyEq (heq p hp))
    have he : gradientVec (fderiv ℝ π p) = w := by
      rw [← (heq p hp).fderiv_eq, hder, gradientVec_dualityDotCLM]
    rw [hw, he]
  constructor
  · intro p hp a ha
    have hpa : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
    have h := proposition_5_C_1_i Z p ha
    rw [hπ _ hpa, hπ p hp, ← EReal.coe_mul] at h
    exact EReal.coe_eq_coe_iff.mp h
  · intro p hp
    exact ((smooth_supply_necessary hsingle hg).2 p hp).2

/-- The exact twice differentiable profit criterion with explicit first and gradient
differentiability. -/
theorem smooth_profit_iff {k : ℕ} {π : (Fin k → ℝ) → ℝ}
    (hf : ∀ p, StrictlyPositive p → DifferentiableAt ℝ π p)
    (hg : ∀ p, StrictlyPositive p →
      DifferentiableAt ℝ (fun q => gradientVec (fderiv ℝ π q)) p) :
    (∃ Z : Set (Fin k → ℝ), IsClosed Z ∧ Z.Nonempty ∧ Convex ℝ Z ∧ FreeDisposal Z ∧
      RecessionProperty Z ∧ ∀ p, StrictlyPositive p → profitFn Z p = (π p : EReal)) ↔
    HD1OnPos π ∧ ∀ p, StrictlyPositive p → PosSemidefMWG (hessianMatrix π p) := by
  constructor
  · rintro ⟨Z, hc, hn, _, _, _, hZ⟩
    exact smooth_profit_necessary hc hn hZ hf hg
  · rintro ⟨hh, hH⟩
    have h := smooth_profit_criterion hh hf hg hH
    obtain ⟨z, hz⟩ := (h.2.2.2.2 (fun _ => 1) (fun _ => zero_lt_one)).1
    exact ⟨RecoveredTechnology π, h.1, ⟨z, hz.1⟩, h.2.1, h.2.2.1,
      h.2.2.2.1, fun p hp => (h.2.2.2.2 p hp).2⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Observed input choices at a fixed output

Kreps, the unnumbered Afriat analogue on p. 226. Nonnegative inputs and pairwise
observed cost inequalities characterize rationalization. The identified-set bounds
are exact, and finite data admit a closed convex upward-comprehensive rationalizer.
Its explicit comprehensive hull is minimal among convex comprehensive rationalizers.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand
open scoped Pointwise

/-- A nonnegative input-requirement set rationalizes every observed cost-minimizing choice. -/
def RationalizesInputs {I : Type*} {k : ℕ} (V : Set (Fin k → ℝ))
    (r x : I → Fin k → ℝ) : Prop :=
  NonnegativeInputs V ∧ ∀ i, x i ∈ supportArgmin V (r i)

/-- The largest nonnegative input set permitted by all observed cost inequalities. -/
def InputDataUpperSet {I : Type*} {k : ℕ} (r x : I → Fin k → ℝ) : Set (Fin k → ℝ) :=
  {w | 0 ≤ w ∧ ∀ i, r i ⬝ᵥ x i ≤ r i ⬝ᵥ w}

/-- Exact identified-set bounds for every fixed-output input rationalizer. -/
theorem input_data_bounds {I : Type*} {k : ℕ} (V : Set (Fin k → ℝ))
    (r x : I → Fin k → ℝ) :
    RationalizesInputs V r x ↔ Set.range x ⊆ V ∧ V ⊆ InputDataUpperSet r x := by
  constructor
  · rintro ⟨hV, h⟩
    exact ⟨by rintro _ ⟨i, rfl⟩; exact (h i).1,
      fun w hw => ⟨hV hw, fun i => (h i).2 w hw⟩⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun w hw => (hhi hw).1,
      fun i => ⟨hlo ⟨i, rfl⟩, fun w hw => (hhi hw).2 i⟩⟩

/-- The fixed-output Afriat analogue: nonnegative observations and pairwise cost inequalities. -/
theorem input_data_rationalization {I : Type*} {k : ℕ} (r x : I → Fin k → ℝ) :
    (∃ V, RationalizesInputs V r x) ↔
      (∀ i, 0 ≤ x i) ∧ ∀ i j, r i ⬝ᵥ x i ≤ r i ⬝ᵥ x j := by
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨fun i => hV (h i).1, fun i j => (h i).2 (x j) (h j).1⟩
  · rintro ⟨hpos, h⟩
    refine ⟨Set.range x, ?_, fun i => ⟨⟨i, rfl⟩, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩; exact hpos i
    · rintro _ ⟨j, rfl⟩; exact h i j

/-- Nonnegative prices preserve cost lower bounds through the comprehensive convex hull. -/
theorem input_cost_bound_comprehensiveHull {k : ℕ} {V : Set (Fin k → ℝ)}
    {r : Fin k → ℝ} (hr : 0 ≤ r) {c : ℝ} (h : ∀ x ∈ V, c ≤ r ⬝ᵥ x) :
    ∀ x ∈ ComprehensiveHull V, c ≤ r ⬝ᵥ x := by
  have hc : Convex ℝ {x : Fin k → ℝ | c ≤ r ⬝ᵥ x} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (r ⬝ᵥ x) + b * (r ⬝ᵥ y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rintro x ⟨w, hw, hwx⟩
  have hb : c ≤ r ⬝ᵥ w := convexHull_min h hc hw
  exact hb.trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwx i) (hr i))

/-- Finite consistent data have the explicit closed convex comprehensive input rationalizer. -/
theorem finite_input_data_rationalization {I : Type*} [Finite I] {k : ℕ}
    (r x : I → Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, 0 ≤ x i)
    (hdata : ∀ i j, r i ⬝ᵥ x i ≤ r i ⬝ᵥ x j) :
    RationalizesInputs (ComprehensiveHull (Set.range x)) r x ∧
      IsClosed (ComprehensiveHull (Set.range x)) ∧
      Convex ℝ (ComprehensiveHull (Set.range x)) ∧
      (∀ v ∈ ComprehensiveHull (Set.range x), ∀ w, v ≤ w →
        w ∈ ComprehensiveHull (Set.range x)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Set.Subset.trans subset_closure
    apply nonnegative_closed_comprehensiveHull
    rintro _ ⟨i, rfl⟩; exact hx i
  · intro i
    refine ⟨⟨x i, subset_convexHull ℝ _ ⟨i, rfl⟩, le_rfl⟩, ?_⟩
    apply input_cost_bound_comprehensiveHull (hr i)
    rintro _ ⟨j, rfl⟩; exact hdata i j
  · rw [comprehensiveHull_eq_neg]
    exact (isClosed_freeDisposalHull (Set.finite_range x).neg).neg
  · rw [comprehensiveHull_eq_neg]
    exact (convex_freeDisposalHull _).neg
  · rintro v ⟨u, hu, huv⟩ w hvw
    exact ⟨u, hu, huv.trans hvw⟩

/-- The constructed input hull is contained in every convex comprehensive rationalizer. -/
theorem comprehensive_input_data_minimal {I : Type*} {k : ℕ}
    {V : Set (Fin k → ℝ)} {r x : I → Fin k → ℝ}
    (hV : RationalizesInputs V r x) (hc : Convex ℝ V)
    (hu : ∀ v ∈ V, ∀ w, v ≤ w → w ∈ V) : ComprehensiveHull (Set.range x) ⊆ V := by
  rintro w ⟨v, hv, hvw⟩
  exact hu v (convexHull_min ((input_data_bounds V r x).mp hV).1 hc hv) w hvw

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Local input improvements and correspondence continuity

Kreps, Chapter 9, p. 228, challenge 1. Nesting identifies lower hemicontinuity
on Y° with arbitrarily nearby inputs capable of strictly greater output in every
coordinate. The improving output can itself be chosen in Y° by interpolation.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Every relative neighborhood contains an output vector strictly larger in every coordinate. -/
def LocallyHigherOutputs {m : ℕ} (D : Set (Fin m → ℝ)) (y : Fin m → ℝ) : Prop :=
  ∀ U ∈ 𝓝[D] y, ∃ z ∈ U ∩ D, ∀ i, y i < z i

/-- A downward feasible domain admits nearby strict improvements below any dominating point. -/
theorem locallyHigherOutputs_of_dominated {m : ℕ} {D : Set (Fin m → ℝ)}
    (hD : ∀ z ∈ D, ∀ w, 0 ≤ w → w ≤ z → w ∈ D)
    {y : Fin m → ℝ} (hy : 0 ≤ y)
    (hdom : ∃ z ∈ D, ∀ i, y i < z i) : LocallyHigherOutputs D y := by
  obtain ⟨z, hz, hyz⟩ := hdom
  let l := fun t : ℝ => y + t • (z - y)
  have hlmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ D := by
    intro t ht
    apply hD z hz
    · intro i
      dsimp [l]
      exact add_nonneg (hy i) (mul_nonneg ht.1 (sub_nonneg.mpr (hyz i).le))
    · intro i
      dsimp [l]
      nlinarith [hyz i, ht.1, ht.2]
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝[D] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous l := by dsimp [l]; fun_prop
      have h' : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 (l 0)) :=
        (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [l, zero_smul, add_zero] using h'
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with t ht ht1
      exact hlmem t ⟨ht.le, ht1.le⟩
  intro U hU
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hUt, ht1⟩ :=
    (hpos.and ((hl.eventually hU).and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds))).exists
  refine ⟨l t, ⟨hUt, hlmem t ⟨ht.le, ht1.le⟩⟩, ?_⟩
  intro i
  dsimp [l]
  have htpos : (0 : ℝ) < t := ht
  nlinarith [hyz i]

/-- Nested input requirements are lower hemicontinuous exactly when local improvements exist. -/
theorem nested_input_local_improvement_iff {m n : ℕ}
    {D : Set (Fin m → ℝ)} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y ∈ D, ∀ y' ∈ D, y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hup : LocallyHigherOutputs D y) :
    LowerHemicontinuousWithinAt V D y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z ∈ D, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  constructor
  · intro hl x hx U hU
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    have h := (lowerHemicontinuousWithinAt_iff.mp hl) W hWo ⟨x, hx, hxW⟩
    obtain ⟨z, hz, hyz⟩ := hup {z | (V z ∩ W).Nonempty} h
    obtain ⟨x', hx', hx'W⟩ := hz.1
    exact ⟨z, hz.2, x', ⟨hx', hWU hx'W⟩, hyz⟩
  · intro hi
    apply lowerHemicontinuousWithinAt_iff.mpr
    intro U hU hhit
    obtain ⟨x, hx, hxU⟩ := hhit
    obtain ⟨z, hz, x', hx', hyz⟩ := hi x hx U (hU.mem_nhds hxU)
    have hbelow : ∀ᶠ q in 𝓝 y, q ≤ z := by
      change ∀ᶠ q in 𝓝 y, ∀ i, q i ≤ z i
      rw [eventually_all]
      intro i
      have h := (continuous_apply i).continuousAt.eventually (eventually_lt_nhds (hyz i))
      exact h.mono fun _ hq => hq.le
    filter_upwards [hbelow.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqD
    exact ⟨x', hn z hz q hqD hq hx'.1, hx'.2⟩

/-- The domain Y° of Proposition 9.26: nonnegative outputs strictly dominated by feasible
outputs. -/
def InteriorFeasibleOutputs {m n : ℕ} (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set (Fin m → ℝ) := {y | 0 ≤ y ∧ ∃ z, (V z).Nonempty ∧ ∀ i, y i < z i}

/-- The domain Y° has arbitrarily nearby coordinatewise strict output improvements. -/
theorem interiorFeasibleOutputs_locallyHigher {m n : ℕ}
    (V : (Fin m → ℝ) → Set (Fin n → ℝ)) {y : Fin m → ℝ}
    (hy : y ∈ InteriorFeasibleOutputs V) :
    LocallyHigherOutputs (InteriorFeasibleOutputs V) y := by
  apply locallyHigherOutputs_of_dominated
  · intro z hz w hw hwz
    obtain ⟨z', hz', hzz'⟩ := hz.2
    exact ⟨hw, z', hz', fun i => (hwz i).trans_lt (hzz' i)⟩
  · exact hy.1
  · obtain ⟨z, hz, hyz⟩ := hy.2
    let w : Fin m → ℝ := fun i => (y i + z i) / 2
    refine ⟨w, ⟨?_, z, hz, ?_⟩, ?_⟩
    · intro i
      have h := hy.1 i
      change 0 ≤ (y i + z i) / 2
      change 0 ≤ y i at h
      linarith [hyz i]
    · intro i
      dsimp [w]
      linarith [hyz i]
    · intro i
      dsimp [w]
      linarith [hyz i]

/-- Challenge 1, p. 228, with the improving output chosen inside Y°. -/
theorem input_challenge_1 {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hy : y ∈ InteriorFeasibleOutputs V) :
    LowerHemicontinuousWithinAt V (InteriorFeasibleOutputs V) y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z ∈ InteriorFeasibleOutputs V,
        ∃ x' ∈ V z ∩ U, ∀ i, y i < z i :=
  nested_input_local_improvement_iff (fun z _ w hw hle => hn z w hw.1 hle)
    (interiorFeasibleOutputs_locallyHigher V hy)

/-- Challenge 1, p. 228: nesting makes lower hemicontinuity equivalent to local strict output
improvement. -/
theorem input_challenge_1_literal {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y')
    {y : Fin m → ℝ} (hy : y ∈ InteriorFeasibleOutputs V) :
    LowerHemicontinuousWithinAt V (InteriorFeasibleOutputs V) y ↔
      ∀ x ∈ V y, ∀ U ∈ 𝓝 x, ∃ z, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  rw [input_challenge_1 hn hy]
  constructor
  · intro h x hx U hU
    obtain ⟨z, _, x', hx', hlt⟩ := h x hx U hU
    exact ⟨z, x', hx', hlt⟩
  · intro h x hx U hU
    obtain ⟨z, x', hx', hlt⟩ := h x hx U hU
    let w : Fin m → ℝ := fun i => (y i + z i) / 2
    have hw : 0 ≤ w := by
      intro i
      have h := hy.1 i
      change 0 ≤ y i at h
      change 0 ≤ (y i + z i) / 2
      linarith [hlt i]
    have hwz : ∀ i, w i < z i := fun i => by dsimp [w]; linarith [hlt i]
    have hyw : ∀ i, y i < w i := fun i => by dsimp [w]; linarith [hlt i]
    refine ⟨w, ⟨hw, z, ⟨x', hx'.1⟩, hwz⟩, x', ?_, hyw⟩
    exact ⟨hn z w hw (fun i => (hwz i).le) hx'.1, hx'.2⟩

/-- Lower hemicontinuity is exactly Definition A4.2b in first-countable spaces.
The converse uses the eventual-membership version of the Mathlib sequence criterion. -/
theorem lowerHemicontinuous_iff_sequentialLower {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [FirstCountableTopology P]
    [FirstCountableTopology X] (V : P → Set X) :
    LowerHemicontinuous V ↔ Consumer.SequentialLower V := by
  constructor
  · intro h p p0 hp x hx
    exact LowerHemicontinuousAt.exists_seq_tendsto (h p0) hp hx
  · intro h p0
    apply lowerHemicontinuousAt_iff.mpr
    intro U hU hhit
    obtain ⟨x, hx, hxU⟩ := hhit
    by_contra hn
    obtain ⟨p, hp, hpU⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    obtain ⟨xs, hxs, hlim⟩ := h p p0 hp x hx
    obtain ⟨j, hj, hjU⟩ := (hxs.and (hlim.eventually (hU.mem_nhds hxU))).exists
    exact hpU j ⟨xs j, hj, hjU⟩

/-- Restricting to the output domain converts relative lower hemicontinuity to an ordinary one. -/
theorem lowerHemicontinuousWithinAt_iff_subtype {m n : ℕ}
    (V : (Fin m → ℝ) → Set (Fin n → ℝ)) {D : Set (Fin m → ℝ)} {y : Fin m → ℝ}
    (hy : y ∈ D) : LowerHemicontinuousWithinAt V D y ↔
      LowerHemicontinuousAt (fun z : D => V z.val) ⟨y, hy⟩ := by
  simp only [lowerHemicontinuousWithinAt_iff, lowerHemicontinuousAt_iff,
    nhdsWithin_eq_map_subtype_coe hy, eventually_map]

/-- Challenge 1, p. 228, in the exact sequential convention of Definition A4.2b on Y°. -/
theorem input_challenge_1_book {m n : ℕ}
    {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hn : ∀ y y', 0 ≤ y' → y' ≤ y → V y ⊆ V y') :
    Consumer.SequentialLower (fun y : InteriorFeasibleOutputs V => V y.val) ↔
      ∀ y ∈ InteriorFeasibleOutputs V, ∀ x ∈ V y, ∀ U ∈ 𝓝 x,
        ∃ z, ∃ x' ∈ V z ∩ U, ∀ i, y i < z i := by
  rw [← lowerHemicontinuous_iff_sequentialLower]
  constructor
  · intro h y hy
    exact (input_challenge_1_literal hn hy).mp
      ((lowerHemicontinuousWithinAt_iff_subtype V hy).mpr (h ⟨y, hy⟩))
  · intro h y
    exact (lowerHemicontinuousWithinAt_iff_subtype V y.property).mp
      ((input_challenge_1_literal hn y.property).mpr (h y y.property))

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity of input requirements recovered from cost

Kreps, Chapter 9, p. 228, challenge 2. Positive prices are normalized before a
compactness argument; perturbation into the strictly positive orthant handles
boundary price limits. This proves lower hemicontinuity without requiring a
compact input set. The upper conclusion is the sequential closed-graph condition
used in Appendix 4, not the stronger open-set upper hemicontinuity convention.
The final wrapper proves both of the book's sequential continuity conditions.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Nonnegative concave degree-one candidate cost is nondecreasing in input prices. -/
theorem candidateCost_monotone_prices {n : ℕ} {C : (Fin n → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p)
    (hc : ConcaveOn ℝ (posPrices n) C) (hh : HD1OnPos C) : MonotoneOnPos C := by
  intro p q hp hpq
  have hq := integ_strictlyPositive_of_le hp hpq
  obtain ⟨x, hx⟩ := ((proposition_9_24_i hC hc hh).2.2.2 q hq).1
  have he : q ⬝ᵥ x = C q := (supportFn_eq_of_mem_argmin hx).symm.trans
    ((proposition_9_24_i hC hc hh).2.2.2 q hq).2
  exact (hx.1.2 p hp).trans ((Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hpq i) (hx.1.1 i)).trans_eq he)

/-- Normalize positive prices onto the compact nonnegative unit simplex. -/
theorem normalized_positive_price {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : StrictlyPositive p) :
    0 < ∑ i, p i ∧ StrictlyPositive ((∑ i, p i)⁻¹ • p) ∧
      (∑ i, ((∑ j, p j)⁻¹ • p) i) = 1 ∧
      (∑ i, p i)⁻¹ • p ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have hsum : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hpos : StrictlyPositive ((∑ i, p i)⁻¹ • p) :=
    fun i => mul_pos (inv_pos.mpr hsum) (hp i)
  have he : (∑ i, ((∑ j, p j)⁻¹ • p) i) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  refine ⟨hsum, hpos, he, fun i => (hpos i).le, fun i => ?_⟩
  have h := Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
  exact h.trans_eq he

/-- Every strictly augmented feasible input stays feasible at sufficiently nearby parameters. -/
theorem recoveredSet_strict_approximation {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {n : ℕ} [NeZero n] (C : P → (Fin n → ℝ) → ℝ)
    (hm : ∀ y, MonotoneOnPos (C y)) (hh : ∀ y, HD1OnPos (C y))
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2))
    {y : P} {x : Fin n → ℝ} (hx : x ∈ recoveredSet (C y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, x + ε • (1 : Fin n → ℝ) ∈ recoveredSet (C y') := by
  classical
  let x' := x + ε • (1 : Fin n → ℝ)
  have hx' : 0 ≤ x' := fun i => add_nonneg (hx.1 i) (by simpa using hε.le)
  by_contra hn
  have hfreq : ∃ᶠ y' in 𝓝 y, x' ∉ recoveredSet (C y') := not_eventually.mp hn
  obtain ⟨ys, hys, hy⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  have hbad : ∀ j, ∃ p : Fin n → ℝ, StrictlyPositive p ∧ p ⬝ᵥ x' < C (ys j) p := by
    intro j
    by_contra h
    push Not at h
    exact hys j ⟨hx', h⟩
  choose p hp hval using hbad
  let r := fun j => (∑ i, p j i)⁻¹ • p j
  have hr := fun j => normalized_positive_price (hp j)
  have hrval : ∀ j, r j ⬝ᵥ x' < C (ys j) (r j) := by
    intro j
    dsimp [r]
    rw [hh _ _ (hp j) _ (inv_pos.mpr (hr j).1), smul_dotProduct, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hval j) (inv_pos.mpr (hr j).1)
  obtain ⟨q, hq, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : Fin n → ℝ) 1)).tendsto_subseq
      (fun j => (hr j).2.2.2)
  have hsumq : ∑ i, q i = 1 := by
    have ht : Tendsto (fun j => ∑ i, r (φ j) i) atTop (𝓝 (∑ i, q i)) :=
      tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hlim
    have he : (fun j => ∑ i, r (φ j) i) = fun _ => (1 : ℝ) :=
      funext fun j => (hr (φ j)).2.2.1
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let s := ∑ i, x i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hx.1 i
  let δ := ε / (2 * (1 + s))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδs : δ * s < ε := by
    have he : δ * (2 * (1 + s)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hqδ : StrictlyPositive (q + δ • (1 : Fin n → ℝ)) := by
    intro i
    change 0 < q i + δ * 1
    exact add_pos_of_nonneg_of_pos (hq.1 i) (by simpa using hδ)
  have hrδ : ∀ j, StrictlyPositive (r j + δ • (1 : Fin n → ℝ)) := by
    intro j i
    change 0 < r j i + δ * 1
    have h := (hr j).2.1 i
    nlinarith
  have hprice : Tendsto (fun j =>
      (⟨r (φ j) + δ • (1 : Fin n → ℝ), hrδ (φ j)⟩ : posPrices n)) atTop
      (𝓝 ⟨q + δ • (1 : Fin n → ℝ), hqδ⟩) := by
    apply tendsto_subtype_rng.mpr
    exact hlim.add_const _
  have hcost : Tendsto (fun j => C (ys (φ j)) (r (φ j) + δ • (1 : Fin n → ℝ)))
      atTop (𝓝 (C y (q + δ • (1 : Fin n → ℝ)))) :=
    hc.continuousAt.tendsto.comp ((hy.comp hφ.tendsto_atTop).prodMk_nhds hprice)
  have hdot : Tendsto (fun j => r (φ j) ⬝ᵥ x') atTop (𝓝 (q ⬝ᵥ x')) :=
    (by fun_prop : Continuous fun r : Fin n → ℝ => r ⬝ᵥ x').continuousAt.tendsto.comp hlim
  have hle : q ⬝ᵥ x' ≤ C y (q + δ • (1 : Fin n → ℝ)) := by
    apply le_of_tendsto_of_tendsto hdot hcost
    exact Eventually.of_forall fun j => (hrval (φ j)).le.trans
      (hm _ _ _ (hr (φ j)).2.1 (fun i => by
        change r (φ j) i ≤ r (φ j) i + δ * 1
        linarith))
  have hub := hx.2 _ hqδ
  have hdotq : q ⬝ᵥ x' = q ⬝ᵥ x + ε := by
    simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_one, hsumq,
      mul_one]
  have hdotx : (q + δ • (1 : Fin n → ℝ)) ⬝ᵥ x = q ⬝ᵥ x + δ * s := by
    simp only [s, add_dotProduct, smul_dotProduct, smul_eq_mul, one_dotProduct]
  rw [hdotq] at hle
  rw [hdotx] at hub
  linarith

/-- Jointly continuous homogeneous monotone costs recover lower hemicontinuous input sets. -/
theorem recoveredSet_lowerHemicontinuous {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {n : ℕ} [NeZero n] (C : P → (Fin n → ℝ) → ℝ)
    (hm : ∀ y, MonotoneOnPos (C y)) (hh : ∀ y, HD1OnPos (C y))
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2)) :
    LowerHemicontinuous (fun y => recoveredSet (C y)) := by
  intro y
  apply lowerHemicontinuousAt_iff.mpr
  intro U hU hhit
  obtain ⟨x, hx, hxU⟩ := hhit
  have hl : Tendsto (fun ε : ℝ => x + ε • (1 : Fin n → ℝ)) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun ε : ℝ => x + ε • (1 : Fin n → ℝ)) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεU⟩ := (hpos.and (hl.eventually (hU.mem_nhds hxU))).exists
  filter_upwards [recoveredSet_strict_approximation C hm hh hc hx hε] with z hz
  exact ⟨x + ε • (1 : Fin n → ℝ), hz, hεU⟩

/-- Jointly continuous costs recover the closed-graph upper condition of Definition A4.2a. -/
theorem recoveredSet_sequentialUpper {P : Type*} [TopologicalSpace P] {n : ℕ}
    (C : P → (Fin n → ℝ) → ℝ)
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y => recoveredSet (C y)) := by
  intro ys xs y x hy hx hmem
  refine ⟨?_, ?_⟩
  · exact isClosed_Ici.mem_of_tendsto hx (Eventually.of_forall fun j => (hmem j).1)
  · intro p hp
    have hc' : Tendsto (fun j => C (ys j) p) atTop (𝓝 (C y p)) :=
      hc.continuousAt.tendsto.comp
        (hy.prodMk_nhds (tendsto_const_nhds (x := (⟨p, hp⟩ : posPrices n))))
    have hd : Tendsto (fun j => p ⬝ᵥ xs j) atTop (𝓝 (p ⬝ᵥ x)) :=
      (by fun_prop : Continuous fun x : Fin n → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hx
    exact le_of_tendsto_of_tendsto hc' hd (Eventually.of_forall fun j => (hmem j).2 p hp)

/-- In the zero-input dimension, degree-one candidate cost recovers the full singleton space. -/
theorem recoveredSet_zero_goods (C : (Fin 0 → ℝ) → ℝ) (hh : HD1OnPos C) :
    recoveredSet C = Set.univ := by
  have h := hh 0 (fun i => Fin.elim0 i) 2 (by norm_num)
  simp only [smul_zero] at h
  have h0 : C 0 = 0 := by linarith
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro p _
  have hp : p = 0 := Subsingleton.elim _ _
  rw [hp, h0, zero_dotProduct]

/-- Challenge 2, p. 228: recovered requirements satisfy both continuity conditions and nesting. -/
theorem input_challenge_2 {m n : ℕ}
    (C : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hC : ∀ y, StrictlyPositive y → ∀ p, StrictlyPositive p → 0 ≤ C y p)
    (hv : ∀ y, StrictlyPositive y → ConcaveOn ℝ (posPrices n) (C y))
    (hh : ∀ y, StrictlyPositive y → HD1OnPos (C y))
    (hy : ∀ y z, StrictlyPositive y → StrictlyPositive z → y ≤ z →
      ∀ p, StrictlyPositive p → C y p ≤ C z p)
    (hc : Continuous (fun q : posPrices m × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y : posPrices m => recoveredSet (C y.val)) ∧
      LowerHemicontinuous (fun y : posPrices m => recoveredSet (C y.val)) ∧
      ∀ y z : posPrices m, y.val ≤ z.val → recoveredSet (C z.val) ⊆ recoveredSet (C y.val) := by
  by_cases hn : n = 0
  · subst n
    have he : ∀ y : posPrices m, recoveredSet (C y.val) = Set.univ :=
      fun y => recoveredSet_zero_goods _ (hh y y.property)
    refine ⟨recoveredSet_sequentialUpper _ hc, ?_, ?_⟩
    · intro y
      apply lowerHemicontinuousAt_iff.mpr
      intro U _ hhit
      exact Eventually.of_forall fun z => by simpa only [he y, he z] using hhit
    · intro y z _
      rw [he y, he z]
  · let : NeZero n := ⟨hn⟩
    refine ⟨recoveredSet_sequentialUpper _ hc, ?_, ?_⟩
    · exact recoveredSet_lowerHemicontinuous _
        (fun y => candidateCost_monotone_prices (hC y y.property)
          (hv y y.property) (hh y y.property)) (fun y => hh y y.property) hc
    · intro y z hyz x hx
      exact ⟨hx.1, fun p hp => (hy y z y.property z.property hyz p hp).trans (hx.2 p hp)⟩

/-- Challenge 2 in the exact sequential continuity vocabulary of Appendix 4, Definition A4.2. -/
theorem input_challenge_2_book_continuous {m n : ℕ}
    (C : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hC : ∀ y, StrictlyPositive y → ∀ p, StrictlyPositive p → 0 ≤ C y p)
    (hv : ∀ y, StrictlyPositive y → ConcaveOn ℝ (posPrices n) (C y))
    (hh : ∀ y, StrictlyPositive y → HD1OnPos (C y))
    (hy : ∀ y z, StrictlyPositive y → StrictlyPositive z → y ≤ z →
      ∀ p, StrictlyPositive p → C y p ≤ C z p)
    (hc : Continuous (fun q : posPrices m × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y : posPrices m => recoveredSet (C y.val)) ∧
      Consumer.SequentialLower (fun y : posPrices m => recoveredSet (C y.val)) := by
  have h := input_challenge_2 C hC hv hh hy hc
  exact ⟨h.1, fun ys y hy x hx =>
    LowerHemicontinuousAt.exists_seq_tendsto (h.2.1 y) hy hx⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm specified by a production function

Kreps, Problem 9.15, p. 232. The output good occupies the first coordinate exactly
as printed. Functions are represented by ambient real extensions; their economic
domain is the nonnegative input orthant, and recovery of a nonnegative output
supremum explicitly requires nonnegative feasible output. Negative net output is
retained in the hypograph to express free disposal, while the defining output fiber
is nonnegative. Nonempty bounded fibers and closedness derive actual attainment.

Geometry is translated into monotonicity, upper semicontinuity, concavity,
homogeneity, scale inequalities and superadditivity. Profit and conditional input
demand use the existing chapter definitions; first-order sufficiency uses the
attributed calculus lemmas already available in ProfitFOC.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Problem 9.15: output is the first coordinate, followed by the negatives of input quantities. -/
def productionPlan {n : ℕ} (y : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons y (-x)

/-- Read the nonnegative input quantities from the last n signed coordinates. -/
def productionInputs {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => -z i.succ

/-- The production-function hypograph, with output disposal and nonnegative input quantities. -/
def productionTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) := {z | 0 ≤ productionInputs z ∧ z 0 ≤ f (productionInputs z)}

/-- Reading the input quantities of an encoded production plan recovers the original inputs. -/
theorem productionInputs_plan {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    productionInputs (productionPlan y x) = x := by
  ext i
  simp [productionInputs, productionPlan]

/-- Every signed vector is recovered from its first output coordinate and input quantities. -/
theorem productionPlan_inputs {n : ℕ} (z : Fin (n + 1) → ℝ) :
    productionPlan (z 0) (productionInputs z) = z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, productionInputs]

/-- A plan belongs to the technology exactly when inputs are nonnegative and output is feasible. -/
theorem productionTechnology_mem {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {y : ℝ} {x : Fin n → ℝ} :
    productionPlan y x ∈ productionTechnology f ↔ 0 ≤ x ∧ y ≤ f x := by
  change 0 ≤ productionInputs (productionPlan y x) ∧
    productionPlan y x 0 ≤ f (productionInputs (productionPlan y x)) ↔ _
  rw [productionInputs_plan]
  rfl

/-- Adding signed production plans adds their outputs and their input quantities. -/
theorem productionPlan_add {n : ℕ} (y v : ℝ) (x w : Fin n → ℝ) :
    productionPlan y x + productionPlan v w = productionPlan (y + v) (x + w) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, add_comm]

/-- Scaling a signed production plan scales its output and input quantities. -/
theorem productionPlan_smul {n : ℕ} (a y : ℝ) (x : Fin n → ℝ) :
    a • productionPlan y x = productionPlan (a * y) (a • x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, smul_eq_mul]

/-- The exact supremum in Problem 9.15 recovers a nonnegative production function. -/
theorem productionFunction_recovered {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : 0 ≤ x) (hf : 0 ≤ f x) :
    sSup {y : ℝ | 0 ≤ y ∧ productionPlan y x ∈ productionTechnology f} = f x := by
  have he : {y : ℝ | 0 ≤ y ∧ productionPlan y x ∈ productionTechnology f} =
      Set.Icc 0 (f x) := by ext y; simp [productionTechnology_mem, hx]
  rw [he, csSup_Icc hf]

/-- Free disposal is equivalent to monotonicity of the production function on nonnegative
inputs. -/
theorem productionTechnology_freeDisposal {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    FreeDisposal (productionTechnology f) ↔ MonotoneOn f (Set.Ici 0) := by
  constructor
  · intro h x hx w hw hxw
    have hmem : productionPlan (f x) w ∈ productionTechnology f := by
      apply h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [productionPlan]
      · simpa [productionPlan] using neg_le_neg (hxw j)
    exact (productionTechnology_mem.mp hmem).2
  · intro h z hz w hw
    have hi : productionInputs z ≤ productionInputs w := fun i => neg_le_neg (hw i.succ)
    exact ⟨hz.1.trans hi, (hw 0).trans (hz.2.trans (h hz.1 (hz.1.trans hi) hi))⟩

/-- A production-function technology is convex exactly when its production function is concave. -/
theorem productionTechnology_convex {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Convex ℝ (productionTechnology f) ↔ ConcaveOn ℝ (Set.Ici 0) f := by
  constructor
  · intro h
    refine ⟨convex_Ici 0, fun x hx w hw a b ha hb hab => ?_⟩
    have hm := h (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      (productionTechnology_mem.mpr ⟨hw, le_rfl⟩) ha hb hab
    rw [productionPlan_smul, productionPlan_smul, productionPlan_add,
      productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz w hw a b ha hb hab
    have he : productionInputs (a • z + b • w) =
        a • productionInputs z + b • productionInputs w := by ext i; simp [productionInputs]; ring
    refine ⟨?_, ?_⟩
    · rw [he]
      exact add_nonneg (smul_nonneg ha hz.1) (smul_nonneg hb hw.1)
    · change a * z 0 + b * w 0 ≤ _
      rw [he]
      exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 ha)
        (mul_le_mul_of_nonneg_left hw.2 hb)).trans (h.2 hz.1 hw.1 ha hb hab)

/-- Closedness is equivalent to upper semicontinuity on the full nonnegative input orthant. -/
theorem productionTechnology_closed {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsClosed (productionTechnology f) ↔ UpperSemicontinuousOn f (Set.Ici 0) := by
  rw [upperSemicontinuousOn_iff_isClosed_hypograph isClosed_Ici]
  constructor
  · intro h
    have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => productionPlan p.2 p.1) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
        Fin.cons_succ, Pi.neg_apply] <;> fun_prop
    have he : {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.Ici 0 ∧ p.2 ≤ f p.1} =
        (fun p : (Fin n → ℝ) × ℝ => productionPlan p.2 p.1) ⁻¹' productionTechnology f := by
      ext p
      exact productionTechnology_mem.symm
    rw [he]
    exact h.preimage hc
  · intro h
    have hc : Continuous (fun z : Fin (n + 1) → ℝ => (productionInputs z, z 0)) := by
      unfold productionInputs
      fun_prop
    exact h.preimage hc

/-- Technology feasibility under a fixed scale is equivalent to the corresponding output
inequality. -/
theorem productionTechnology_scale {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a : ℝ} (ha : 0 ≤ a) :
    (∀ z ∈ productionTechnology f, a • z ∈ productionTechnology f) ↔
      ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h x hx
    have hm := h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
    rw [productionPlan_smul, productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz
    rw [← productionPlan_inputs z] at hz ⊢
    rw [productionTechnology_mem] at hz
    rw [productionPlan_smul, productionTechnology_mem]
    exact ⟨smul_nonneg ha hz.1, (mul_le_mul_of_nonneg_left hz.2 ha).trans (h _ hz.1)⟩

/-- Decreasing returns, including zero contraction, in production-function form. -/
theorem productionTechnology_decreasingReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    NonincreasingReturns (productionTechnology f) ↔
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h a ha ha1
    exact (productionTechnology_scale ha).mp (fun z hz => h z hz a ha ha1)
  · intro h z hz a ha ha1
    exact (productionTechnology_scale ha).mpr (h a ha ha1) z hz

/-- Increasing returns in production-function form, including the unit scale. -/
theorem productionTechnology_increasingReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    NondecreasingReturns (productionTechnology f) ↔
      ∀ a : ℝ, 1 ≤ a → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h a ha
    exact (productionTechnology_scale (zero_le_one.trans ha)).mp (fun z hz => h z hz a ha)
  · intro h z hz a ha
    exact (productionTechnology_scale (zero_le_one.trans ha)).mpr (h a ha) z hz

/-- Additivity of technology is equivalent to superadditivity on nonnegative inputs. -/
theorem productionTechnology_additive {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Additive (productionTechnology f) ↔
      ∀ x, 0 ≤ x → ∀ w, 0 ≤ w → f x + f w ≤ f (x + w) := by
  constructor
  · intro h x hx w hw
    have hm := h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      _ (productionTechnology_mem.mpr ⟨hw, le_rfl⟩)
    rw [productionPlan_add, productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz v hv
    rw [← productionPlan_inputs z] at hz ⊢
    rw [← productionPlan_inputs v] at hv ⊢
    rw [productionTechnology_mem] at hz hv
    rw [productionPlan_add, productionTechnology_mem]
    exact ⟨add_nonneg hz.1 hv.1, (add_le_add hz.2 hv.2).trans (h _ hz.1 _ hv.1)⟩

/-- Constant returns, including zero scale, is equivalent to positive degree-one homogeneity. -/
theorem productionTechnology_constantReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ConstantReturns (productionTechnology f) ↔
      ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → f (a • x) = a * f x := by
  constructor
  · intro h
    have hscale : ∀ a : ℝ, 0 ≤ a → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) :=
      fun a ha => (productionTechnology_scale ha).mp (fun z hz => h z hz a ha)
    intro x hx a ha
    apply le_antisymm
    · have h := hscale a⁻¹ (inv_nonneg.mpr ha.le) (a • x) (smul_nonneg ha.le hx)
      rw [inv_smul_smul₀ ha.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h ha.le
      simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using h'
    · exact hscale a ha.le x hx
  · intro h z hz a ha
    apply (productionTechnology_scale ha).mpr ?_ z hz
    intro x hx
    rcases ha.eq_or_lt with he | hp
    · subst a
      have h0 := h 0 le_rfl 2 (by norm_num)
      simp only [smul_zero] at h0
      simp only [zero_smul, zero_mul]
      linarith
    · exact (h x hx a hp).ge

/-- For nonnegative output at zero input, no free production is equivalent to f(0) = 0. -/
theorem productionTechnology_noFreeLunch {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : 0 ≤ f 0) : NoFreeLunch (productionTechnology f) ↔ f 0 = 0 := by
  constructor
  · intro h
    have hm : productionPlan (f 0) 0 ∈ productionTechnology f :=
      productionTechnology_mem.mpr ⟨le_rfl, le_rfl⟩
    have hn : 0 ≤ productionPlan (f 0) (0 : Fin n → ℝ) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, hf]
    have he := congrFun (h _ hm hn) 0
    simpa [productionPlan] using he
  · intro h z hz hn
    have hi : productionInputs z = 0 := by
      ext i
      exact le_antisymm (neg_nonpos.mpr (hn i.succ)) (hz.1 i)
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have ho := hz.2
      rw [hi, h] at ho
      exact le_antisymm ho (hn 0)
    · have he := congrFun hi j
      dsimp [productionInputs] at he
      change z j.succ = 0
      linarith

/-- Nonnegative output at zero input ensures the shutdown option. -/
theorem productionTechnology_shutdown {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : 0 ≤ f 0) : InactionPossible (productionTechnology f) := by
  change 0 ≤ productionInputs 0 ∧ 0 ≤ f (productionInputs 0)
  have he : productionInputs (0 : Fin (n + 1) → ℝ) = 0 := by
    ext i
    simp [productionInputs]
  rw [he]
  exact ⟨le_rfl, hf⟩

/-- The signed netput dot product equals output revenue minus input expenditure. -/
theorem productionPlan_profit {n : ℕ} (q y : ℝ) (r x : Fin n → ℝ) :
    Fin.cons q r ⬝ᵥ productionPlan y x = q * y - r ⬝ᵥ x := by
  simp [productionPlan, dotProduct, Fin.sum_univ_succ, Finset.sum_neg_distrib]
  ring

/-- At a positive output price, supply is exactly frontier production with profit-maximizing
inputs. -/
theorem productionTechnology_supply {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {q : ℝ} (hq : 0 < q) (r : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    z ∈ supply (productionTechnology f) (Fin.cons q r) ↔
      0 ≤ productionInputs z ∧ z 0 = f (productionInputs z) ∧
      ∀ x, 0 ≤ x → q * f x - r ⬝ᵥ x ≤
        q * f (productionInputs z) - r ⬝ᵥ productionInputs z := by
  constructor
  · intro hz
    have he : z 0 = f (productionInputs z) := by
      have hh := hz.2 (productionPlan (f (productionInputs z)) (productionInputs z))
        (productionTechnology_mem.mpr ⟨hz.1.1, le_rfl⟩)
      rw [productionPlan_profit, ← productionPlan_inputs z, productionPlan_profit] at hh
      simp only [productionInputs_plan] at hh
      exact le_antisymm hz.1.2 ((mul_le_mul_iff_right₀ hq).mp (by linarith))
    refine ⟨hz.1.1, he, ?_⟩
    intro x hx
    have hh := hz.2 (productionPlan (f x) x) (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
    rw [productionPlan_profit, ← productionPlan_inputs z, productionPlan_profit, he] at hh
    exact hh
  · rintro ⟨hx, he, hm⟩
    refine ⟨⟨hx, he.le⟩, ?_⟩
    intro w hw
    have h := hm (productionInputs w) hw.1
    rw [← productionPlan_inputs w, ← productionPlan_inputs z, productionPlan_profit,
      productionPlan_profit]
    have hl := mul_le_mul_of_nonneg_left hw.2 hq.le
    rw [he]
    linarith

/-- The extended-real profit value equals the input-only supremum, even when it is infinite. -/
theorem productionTechnology_profit {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (r : Fin n → ℝ) :
    profitFn (productionTechnology f) (Fin.cons q r) =
      ⨆ x, ⨆ (_ : 0 ≤ x), ((q * f x - r ⬝ᵥ x : ℝ) : EReal) := by
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    have h := le_iSup₂ (f := fun x (_ : 0 ≤ x) =>
      ((q * f x - r ⬝ᵥ x : ℝ) : EReal)) (productionInputs z) hz.1
    apply le_trans ?_ h
    apply EReal.coe_le_coe_iff.mpr
    rw [← productionPlan_inputs z, productionPlan_profit]
    rw [productionInputs_plan]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hz.2 hq) _
  · apply iSup₂_le
    intro x hx
    have h := le_profitFn (p := Fin.cons q r)
      (productionTechnology_mem.mpr (show 0 ≤ x ∧ f x ≤ f x from ⟨hx, le_rfl⟩))
    rwa [productionPlan_profit] at h

/-- Fixed-output requirements are precisely the chapter's existing production-function input
sets. -/
theorem productionTechnology_inputs {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : ℝ) :
    {x | productionPlan y x ∈ productionTechnology f} = inputReq f y := by
  ext x
  exact productionTechnology_mem

/-- Concavity makes the marginal-product inequalities and complementary slackness necessary and
sufficient. -/
theorem productionFunction_optimal_iff_foc {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hc : ConcaveOn ℝ (Set.Ici 0) f) {q : ℝ} (hq : 0 < q)
    {r x : Fin n → ℝ} (hx : 0 ≤ x) (hd : DifferentiableAt ℝ f x) :
    productionPlan (f x) x ∈ supply (productionTechnology f) (Fin.cons q r) ↔
      (∀ i, q * partialF f x i ≤ r i) ∧
        (fun i => q * partialF f x i - r i) ⬝ᵥ x = 0 := by
  rw [productionTechnology_supply hq]
  rw [productionInputs_plan]
  simp only [productionPlan, Fin.cons_zero, hx, true_and]
  constructor
  · intro h
    have hf := foc_5_C_2 hx h hd
    exact ⟨hf.1, hf.2.2⟩
  · rintro ⟨hle, he⟩
    exact foc_5_C_2_sufficient hc hq.le hx hd hle he

/-- The nonnegative output fiber used in the literal supremum formula of Problem 9.15. -/
def productionFiber {n : ℕ} (Z : Set (Fin (n + 1) → ℝ)) (x : Fin n → ℝ) :
    Set ℝ := {y | 0 ≤ y ∧ productionPlan y x ∈ Z}

/-- The supremum of nonnegative feasible outputs at a fixed input vector (Problem 9.15). -/
noncomputable def productionFunction {n : ℕ}
    (Z : Set (Fin (n + 1) → ℝ)) (x : Fin n → ℝ) : ℝ := sSup (productionFiber Z x)

/-- Closed technology with a nonempty bounded output fiber attains the defining output supremum. -/
theorem productionFunction_attained {n : ℕ} {Z : Set (Fin (n + 1) → ℝ)}
    (hZ : IsClosed Z) {x : Fin n → ℝ} (hne : (productionFiber Z x).Nonempty)
    (hb : BddAbove (productionFiber Z x)) :
    0 ≤ productionFunction Z x ∧ productionPlan (productionFunction Z x) x ∈ Z := by
  have hc : Continuous (fun y : ℝ => productionPlan y x) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
      Fin.cons_succ] <;> fun_prop
  have hclosed : IsClosed (productionFiber Z x) := isClosed_Ici.inter (hZ.preimage hc)
  exact hclosed.csSup_mem hne hb

/-- Output disposal recovers the original nonnegative output fiber from its production function. -/
theorem productionFunction_representation {n : ℕ} {Z : Set (Fin (n + 1) → ℝ)}
    (hZ : IsClosed Z) (hdisp : FreeDisposal Z) {x : Fin n → ℝ}
    (hne : (productionFiber Z x).Nonempty) (hb : BddAbove (productionFiber Z x))
    {y : ℝ} (hy : 0 ≤ y) :
    productionPlan y x ∈ Z ↔ y ≤ productionFunction Z x := by
  constructor
  · intro hm
    exact le_csSup hb ⟨hy, hm⟩
  · intro h
    apply hdisp _ (productionFunction_attained hZ hne hb).2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · exact le_rfl

/-- Upper semicontinuity and positive input prices give an actual cost-minimizing input vector. -/
theorem productionFunction_cost_attainment {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : UpperSemicontinuousOn f (Set.Ici 0)) {y : ℝ}
    (hne : ∃ x, 0 ≤ x ∧ y ≤ f x) {r : Fin n → ℝ} (hr : StrictlyPositive r) :
    ∃ x, x ∈ condDemand f r y ∧ r ⬝ᵥ x = costFn f r y := by
  have hcl : IsClosed (inputReq f y) := by
    rw [← productionTechnology_inputs]
    have hc : Continuous (fun x : Fin n → ℝ => productionPlan y x) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
        Fin.cons_succ, Pi.neg_apply] <;> fun_prop
    exact ((productionTechnology_closed f).mpr hf).preimage hc
  obtain ⟨x, hx⟩ := proposition_9_24_b hcl (inputReq_subset_nonneg f y) hne hr
  exact ⟨x, hx, (supportFn_eq_of_mem_argmin hx).symm⟩

end Kreps.CompetitiveFirms

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient segments, supporting prices and differentiability

Kreps, p. 221. An efficient straight segment need not have a strictly positive
supporting price, even for closed convex free-disposal technology satisfying the
recession condition. The explicit three-good example distinguishes nonnegative
support from support in the open price domain. The positive-price interpretation
of the informal converse therefore needs a supporting-price qualification.

The remaining claims are proved without a convexity assumption on the technology:
a supported midpoint makes both endpoints optimal, all their convex combinations
are subgradients, and distinct endpoints imply nondifferentiability wherever profit
is locally finite. See docs/corrections.md for the precise scope.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A closed convex disposal technology with an efficient segment supported only at zero input
prices. -/
def BoundarySegmentTechnology : Set (Fin 3 → ℝ) :=
  {z | z 0 ≤ 1 ∧ z 1 ≤ 1 ∧ z 2 ≤ -(max 0 (z 0 + z 1)) ^ 2}

/-- The efficient line segment (t, -t, 0) used to examine the converse discussion on p. 221. -/
def boundaryPlan (t : ℝ) : Fin 3 → ℝ := ![t, -t, 0]

/-- The whole line segment between t = -1 and t = 1 is technologically feasible. -/
theorem boundaryPlan_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boundaryPlan t ∈ BoundarySegmentTechnology := by
  change t ≤ 1 ∧ -t ≤ 1 ∧ 0 ≤ -(max 0 (t + -t)) ^ 2
  refine ⟨ht.2, by linarith [ht.1], ?_⟩
  norm_num

/-- No feasible plan weakly dominates a point on the segment unless it is that point. -/
theorem boundaryPlan_efficient {t : ℝ} {w : Fin 3 → ℝ}
    (hw : w ∈ BoundarySegmentTechnology) (hle : boundaryPlan t ≤ w) :
    w = boundaryPlan t := by
  have h0 : t ≤ w 0 := hle 0
  have h1 : -t ≤ w 1 := hle 1
  have h2 : 0 ≤ w 2 := hle 2
  have hm : 0 ≤ w 0 + w 1 := by linarith
  have hquad := hw.2.2
  rw [max_eq_right hm] at hquad
  have hs : w 0 + w 1 = 0 := by nlinarith [sq_nonneg (w 0 + w 1)]
  ext i
  fin_cases i
  · change w 0 = t
    linarith
  · change w 1 = -t
    linarith
  · change w 2 = 0
    nlinarith [sq_nonneg (w 0 + w 1)]

/-- Every point in the central segment fails to maximize profit at every strictly positive
price. -/
theorem boundaryPlan_not_positive_supply {t : ℝ}
    (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    boundaryPlan t ∉ supply BoundarySegmentTechnology p := by
  let e := min (1 / 4 : ℝ) (p 0 / (2 * p 2))
  have hp2 := hp 2
  have he : 0 < e := lt_min (by norm_num) (div_pos (hp 0) (by positivity))
  have he1 : e ≤ 1 / 4 := min_le_left _ _
  have hep : 2 * p 2 * e ≤ p 0 := by
    have h := min_le_right (1 / 4 : ℝ) (p 0 / (2 * p 2))
    have hmul := (le_div_iff₀ (show 0 < 2 * p 2 by positivity)).mp h
    nlinarith
  let w : Fin 3 → ℝ := ![t + e, -t, -e ^ 2]
  have hw : w ∈ BoundarySegmentTechnology := by
    change t + e ≤ 1 ∧ -t ≤ 1 ∧ -e ^ 2 ≤ -(max 0 (t + e + -t)) ^ 2
    have hsum : t + e + -t = e := by ring
    rw [hsum, max_eq_right he.le]
    exact ⟨by linarith [ht.2], by linarith [ht.1], le_rfl⟩
  intro hs
  have h := hs.2 w hw
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, boundaryPlan, w] at h
  have hmul := mul_le_mul_of_nonneg_right hep he.le
  have hpos := mul_pos (hp 0) he
  change p 0 * (t + e) + (p 1 * -t + (p 2 * -e ^ 2 + 0)) ≤
    p 0 * t + (p 1 * -t + (p 2 * 0 + 0)) at h
  nlinarith

/-- The counterexample technology is closed. -/
theorem boundarySegment_closed : IsClosed BoundarySegmentTechnology := by
  exact (isClosed_le (continuous_apply 0) continuous_const).inter
    ((isClosed_le (continuous_apply 1) continuous_const).inter
      (isClosed_le (continuous_apply 2) (by fun_prop)))

/-- The counterexample permits free disposal in every coordinate. -/
theorem boundarySegment_freeDisposal : FreeDisposal BoundarySegmentTechnology := by
  intro z hz w hw
  have hm : max 0 (w 0 + w 1) ≤ max 0 (z 0 + z 1) :=
    max_le_max le_rfl (add_le_add (hw 0) (hw 1))
  refine ⟨(hw 0).trans hz.1, (hw 1).trans hz.2.1, ?_⟩
  have hsq := sq_le_sq₀ (le_max_left 0 (w 0 + w 1)) (le_max_left 0 (z 0 + z 1))
  exact (hw 2).trans (hz.2.2.trans (neg_le_neg (hsq.mpr hm)))

/-- The counterexample is convex, so its efficient segment is not an artifact of nonconvexity. -/
theorem boundarySegment_convex : Convex ℝ BoundarySegmentTechnology := by
  have hlin : ConvexOn ℝ (Set.univ : Set (Fin 3 → ℝ)) (fun z => z 0 + z 1) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hm : ConvexOn ℝ (Set.univ : Set (Fin 3 → ℝ))
      (fun z => max 0 (z 0 + z 1)) := (convexOn_const 0 convex_univ).sup hlin
  have hsq := hm.pow (fun _ _ => le_max_left _ _) 2
  intro x hx y hy a b ha hb hab
  have hv := hsq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  change (max 0 ((a • x + b • y) 0 + (a • x + b • y) 1)) ^ 2 ≤
    a * (max 0 (x 0 + x 1)) ^ 2 + b * (max 0 (y 0 + y 1)) ^ 2 at hv
  refine ⟨?_, ?_, ?_⟩
  · change a * x 0 + b * y 0 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · change a * x 1 + b * y 1 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · change a * x 2 + b * y 2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The counterexample satisfies Kreps's recession condition and has finite positive-price
profits. -/
theorem boundarySegment_recession : RecessionProperty BoundarySegmentTechnology := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨p 0 + p 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h0 := mul_le_mul_of_nonneg_left hz.1 (hp 0).le
  have h1 := mul_le_mul_of_nonneg_left hz.2.1 (hp 1).le
  have h2 : p 2 * z 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp 2).le
    (hz.2.2.trans (neg_nonpos.mpr (sq_nonneg _)))
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  linarith

/-- A nonnegative supporting price with two zero coordinates supports the whole segment. -/
theorem boundaryPlan_zero_price_supply {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boundaryPlan t ∈ supply BoundarySegmentTechnology ![0, 0, 1] := by
  refine ⟨boundaryPlan_mem ht, ?_⟩
  intro z hz
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, boundaryPlan]
  change 0 * z 0 + (0 * z 1 + (1 * z 2 + 0)) ≤
    0 * t + (0 * -t + (1 * 0 + 0))
  nlinarith [hz.2.2, sq_nonneg (max 0 (z 0 + z 1))]

/-- Convex combinations of the displayed efficient plans remain on the displayed line. -/
theorem boundaryPlan_affine (t s a : ℝ) :
    a • boundaryPlan t + (1 - a) • boundaryPlan s = boundaryPlan (a * t + (1 - a) * s) := by
  ext i
  fin_cases i <;> dsimp [boundaryPlan] <;> ring

/-- The counterexample fails the exact improved-combination condition of Proposition 9.5. -/
theorem boundarySegment_not_improvedCombination :
    ¬ ImprovedCombination BoundarySegmentTechnology := by
  intro h
  have h0 := boundaryPlan_mem (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  have h1 := boundaryPlan_mem (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by
    constructor <;> norm_num)
  have hne : boundaryPlan 0 ≠ boundaryPlan (1 / 2) := by
    intro he
    have h := congrFun he 0
    norm_num [boundaryPlan] at h
  obtain ⟨a, d, _, _, hd, hdne, hm⟩ := h _ h0 _ h1 hne
  rw [add_assoc, boundaryPlan_affine] at hm
  have he := boundaryPlan_efficient hm (show boundaryPlan (a * 0 + (1 - a) * (1 / 2)) ≤
    d + boundaryPlan (a * 0 + (1 - a) * (1 / 2)) from le_add_of_nonneg_left hd)
  exact hdne (add_right_cancel (he.trans (zero_add _).symm))

/-- A price supporting the midpoint of two feasible plans supports both endpoint plans. -/
theorem midpoint_support_endpoints {n : ℕ} {Z : Set (Fin n → ℝ)}
    {z w p : Fin n → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hm : ∀ v ∈ Z, p ⬝ᵥ v ≤ p ⬝ᵥ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w)) :
    z ∈ supply Z p ∧ w ∈ supply Z p := by
  have hz' := hm z hz
  have hw' := hm w hw
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hz' hw'
  constructor
  · refine ⟨hz, fun v hv => ?_⟩
    have h := hm v hv
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    linarith
  · refine ⟨hw, fun v hv => ?_⟩
    have h := hm v hv
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    linarith

/-- Every convex combination of two optimal plans is a profit subgradient, even if it is
infeasible. -/
theorem supply_segment_subgradient {n : ℕ} {Z : Set (Fin n → ℝ)}
    {z w p : Fin n → ℝ} (hz : z ∈ supply Z p) (hw : w ∈ supply Z p)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ProfitSubgradient Z p (a • z + (1 - a) • w) := by
  have he : p ⬝ᵥ w = p ⬝ᵥ z := le_antisymm (hz.2 w hw.1) (hw.2 z hz.1)
  constructor
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, he]
    have hv : a * (p ⬝ᵥ z) + (1 - a) * (p ⬝ᵥ z) = p ⬝ᵥ z := by ring
    rw [hv]
    exact ((mem_supply_iff).mp hz).2
  · intro q _
    have hval : q ⬝ᵥ (a • z + (1 - a) • w) ≤ max (q ⬝ᵥ z) (q ⬝ᵥ w) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (q ⬝ᵥ z) (q ⬝ᵥ w)) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (q ⬝ᵥ z) (q ⬝ᵥ w))
        (sub_nonneg.mpr ha1)
      nlinarith
    apply (EReal.coe_le_coe_iff.mpr hval).trans
    rcases le_total (q ⬝ᵥ z) (q ⬝ᵥ w) with h | h
    · rw [max_eq_right h]
      exact le_profitFn hw.1
    · rw [max_eq_left h]
      exact le_profitFn hz.1

/-- Two distinct supported endpoints imply nondifferentiability where profit is locally finite. -/
theorem supported_segment_not_differentiable {n : ℕ} {Z : Set (Fin n → ℝ)}
    (hcl : IsClosed Z) {z w p : Fin n → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hne : z ≠ w)
    (hm : ∀ v ∈ Z, p ⬝ᵥ v ≤ p ⬝ᵥ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w))
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun v => q ⬝ᵥ v) '' Z)) :
    ¬ DifferentiableAt ℝ (profit Z) p := by
  intro hd
  obtain ⟨v, hv, _⟩ := proposition_9_21 hcl ⟨z, hz⟩ hfin hd
  obtain ⟨hzp, hwp⟩ := midpoint_support_endpoints hz hw hm
  rw [hv, Set.mem_singleton_iff] at hzp hwp
  exact hne (hzp.trans hwp.symm)

end Kreps.CompetitiveFirms

set_option linter.style.longLine false
#print axioms Kreps.CompetitiveFirms.NoFreeLunch
#print axioms Kreps.CompetitiveFirms.InactionPossible
#print axioms Kreps.CompetitiveFirms.FreeDisposal
#print axioms Kreps.CompetitiveFirms.Irreversible
#print axioms Kreps.CompetitiveFirms.NonincreasingReturns
#print axioms Kreps.CompetitiveFirms.NondecreasingReturns
#print axioms Kreps.CompetitiveFirms.ConstantReturns
#print axioms Kreps.CompetitiveFirms.Additive
#print axioms Kreps.CompetitiveFirms.IsConvexCone
#print axioms Kreps.CompetitiveFirms.noFreeLunch_iff
#print axioms Kreps.CompetitiveFirms.freeDisposal_iff
#print axioms Kreps.CompetitiveFirms.inaction_of_nonincreasingReturns
#print axioms Kreps.CompetitiveFirms.nonincreasingReturns_empty
#print axioms Kreps.CompetitiveFirms.constantReturns_iff
#print axioms Kreps.CompetitiveFirms.additive_nsmul
#print axioms Kreps.CompetitiveFirms.nonincreasingReturns_of_convex
#print axioms Kreps.CompetitiveFirms.isConvexCone_iff
#print axioms Kreps.CompetitiveFirms.proposition_5_B_1
#print axioms Kreps.CompetitiveFirms.extendVec
#print axioms Kreps.CompetitiveFirms.extendVec_smul
#print axioms Kreps.CompetitiveFirms.extendVec_add
#print axioms Kreps.CompetitiveFirms.extendVec_inj
#print axioms Kreps.CompetitiveFirms.proposition_5_B_2_general
#print axioms Kreps.CompetitiveFirms.proposition_5_B_2
#print axioms Kreps.CompetitiveFirms.example_5_B_1
#print axioms Kreps.CompetitiveFirms.IsTransformationFunction
#print axioms Kreps.CompetitiveFirms.partialAt
#print axioms Kreps.CompetitiveFirms.MRT
#print axioms Kreps.CompetitiveFirms.mrt_slope
#print axioms Kreps.CompetitiveFirms.isTransformationFunction_halfPlane
#print axioms Kreps.CompetitiveFirms.inputsOf
#print axioms Kreps.CompetitiveFirms.singleOutputSet
#print axioms Kreps.CompetitiveFirms.inputsOf_extendVec
#print axioms Kreps.CompetitiveFirms.mem_singleOutputSet
#print axioms Kreps.CompetitiveFirms.extendVec_inputsOf
#print axioms Kreps.CompetitiveFirms.partialF
#print axioms Kreps.CompetitiveFirms.MRTS
#print axioms Kreps.CompetitiveFirms.exercise_5_B_2
#print axioms Kreps.CompetitiveFirms.exercise_5_B_3
#print axioms Kreps.CompetitiveFirms.exercise_5_B_1
#print axioms Kreps.CompetitiveFirms.figure_5_B_8
#print axioms Kreps.CompetitiveFirms.Consumer.Complete
#print axioms Kreps.CompetitiveFirms.Consumer.TransitivePref
#print axioms Kreps.CompetitiveFirms.Consumer.Rational
#print axioms Kreps.CompetitiveFirms.Consumer.PrefChoice
#print axioms Kreps.CompetitiveFirms.Consumer.UtilityPref
#print axioms Kreps.CompetitiveFirms.Consumer.Represents
#print axioms Kreps.CompetitiveFirms.Consumer.Strict
#print axioms Kreps.CompetitiveFirms.Consumer.Indifferent
#print axioms Kreps.CompetitiveFirms.Consumer.utilityPref_rational
#print axioms Kreps.CompetitiveFirms.Consumer.NonnegativeOrthant
#print axioms Kreps.CompetitiveFirms.Consumer.LocallyInsatiable
#print axioms Kreps.CompetitiveFirms.Consumer.Mix
#print axioms Kreps.CompetitiveFirms.Consumer.ConvexMenu
#print axioms Kreps.CompetitiveFirms.Consumer.ConvexPreference
#print axioms Kreps.CompetitiveFirms.Consumer.StrictlyConvexPreference
#print axioms Kreps.CompetitiveFirms.Consumer.ConcaveUtility
#print axioms Kreps.CompetitiveFirms.Consumer.QuasiConcaveUtility
#print axioms Kreps.CompetitiveFirms.Consumer.StrictlyQuasiConcaveUtility
#print axioms Kreps.CompetitiveFirms.Consumer.PositivePrices
#print axioms Kreps.CompetitiveFirms.Consumer.ZeroBundle
#print axioms Kreps.CompetitiveFirms.Consumer.Expenditure
#print axioms Kreps.CompetitiveFirms.Consumer.BudgetSet
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_zero
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_nonneg
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_nonempty
#print axioms Kreps.CompetitiveFirms.Consumer.commodity_expenditure_le
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_coordinate_bound
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_zero
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_continuous
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_isClosed
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_isCompact
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_mix
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_convex
#print axioms Kreps.CompetitiveFirms.Consumer.ScalePrices
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_scalePrices
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_scale
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.nonnegOrthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.mem_nonnegOrthant_iff
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.range_val_nonnegativeOrthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convexCombination_apply
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_nonnegOrthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_1_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_2_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_3_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_4_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_5_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_C_6_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_figure_2_C_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_figure_2_C_4
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_figure_2_C_5
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_figure_2_C_6
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.not_convex_figure_2_C_2
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.not_convex_figure_2_C_3
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.StrictlyPositive
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.definition_2_D_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetHyperplane
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.image_val_krepsBudgetSet
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_zero_wealth
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetHyperplane_orthogonal
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetLine_two_goods
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_subset_of_price_fall
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_ssubset_of_price_fall
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetLine_steeper
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.convex_budgetSet
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSetOn
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSetOn_nonnegOrthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_D_3b
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_D_3a
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_D_4_income
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_D_4_consumption
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_D_4_set
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_D_4
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_D_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_D_2
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.PWDomain
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.DemandCorrespondence
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.DemandFunction
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.HomogeneousZeroCorr
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.WalrasLawCorr
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.HomogeneousZero
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.WalrasLaw
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.toCorrespondence
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.homogeneousZero_iff_corr
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.walrasLaw_iff_corr
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.pwDomain_smul
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_smul
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.vertex_mem_budgetSet
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_eq_imp_proportional
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.demand_depends_only_on_budget
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.walrasianBudgetFamily
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetSet_infinite
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.finite_not_mem_walrasianBudgetFamily
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.normalize_price
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.normalize_wealth
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.priceEffect
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.wealthEffect
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.priceJacobian
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.wealthJacobian
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.prod_eq_sum_single
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.deriv_apply_eq
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.deriv_apply_eq_mulVec
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.engelFunction
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.wealthExpansionPath
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.NormalAt
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.InferiorAt
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.NormalDemand
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.GiffenAt
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.inferiorAt_iff_not_normalAt
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.priceEffect_fderiv
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.demand_2_E_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_1_homogeneous
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.demand_2_E_1_expenditure
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_1_walras_iff
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_7
#print axioms Kreps.CompetitiveFirms.Preference.FullMenus
#print axioms Kreps.CompetitiveFirms.Preference.ChoiceRule
#print axioms Kreps.CompetitiveFirms.Preference.FeasibleOn
#print axioms Kreps.CompetitiveFirms.Preference.Feasible
#print axioms Kreps.CompetitiveFirms.Preference.FiniteNonempty
#print axioms Kreps.CompetitiveFirms.Preference.CoherentOn
#print axioms Kreps.CompetitiveFirms.Preference.Coherent
#print axioms Kreps.CompetitiveFirms.Preference.Complete
#print axioms Kreps.CompetitiveFirms.Preference.TransitivePref
#print axioms Kreps.CompetitiveFirms.Preference.Rational
#print axioms Kreps.CompetitiveFirms.Preference.PrefChoice
#print axioms Kreps.CompetitiveFirms.Preference.UtilityPref
#print axioms Kreps.CompetitiveFirms.Preference.UtilityChoice
#print axioms Kreps.CompetitiveFirms.Preference.Represents
#print axioms Kreps.CompetitiveFirms.Preference.Revealed
#print axioms Kreps.CompetitiveFirms.Preference.Strict
#print axioms Kreps.CompetitiveFirms.Preference.Indifferent
#print axioms Kreps.CompetitiveFirms.Preference.NoBetterThan
#print axioms Kreps.CompetitiveFirms.Preference.complete_refl
#print axioms Kreps.CompetitiveFirms.Preference.prefChoice_feasible
#print axioms Kreps.CompetitiveFirms.Preference.feasible_empty
#print axioms Kreps.CompetitiveFirms.Preference.represents_choice
#print axioms Kreps.CompetitiveFirms.Preference.coherent_iff_on_full
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.euclidDist
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.euclidDist_nonneg
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.euclidDist_comm
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.abs_sub_le_euclidDist
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dist_le_euclidDist
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.euclidDist_le_sqrt_mul_dist
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.euclidDist_add_const
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exists_pos_le_of_pos
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RationalOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.restrictPref
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RepresentsOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.utilityPref
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefMonotone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefStronglyMonotone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.LocallyNonsatiated
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.upperContour
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.lowerContour
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indifferenceSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefStrictlyConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.Homothetic
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.quasilinearDomain
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.unitVec
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.QuasilinearWrt
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefContinuous
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasianDemandOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasianDemand
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasianDemandPref
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtilityOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mem_walrasianDemand_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasianDemand_eq_pref
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasianDemand_eq_pref_of_represents
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtilityOn_eq_of_mem
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtility_eq_of_mem
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.rationalOn_iff_rational
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.representsOn_iff_represents
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RepresentsOn.rationalOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RepresentsOn.strict_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RepresentsOn.indifferent_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.representsOn_utilityPref
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.dotProduct_eq_transpose_mul
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.vecMul_eq_transpose_mul
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.jacobian
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.jacobian_mulVec
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.gradientVec
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.gradient_eq_transpose_jacobian
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.fderiv_apply_eq_gradient_dot
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.partialJacobianFst
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.partialJacobianFst_apply
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hessianMatrix
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.equation_M_A_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.equation_M_A_2
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.equation_M_A_3
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.equation_M_A_5
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.rank_vecMulVec_le_one
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.equation_M_A_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.halfSpace
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.hyperplane
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.hyperplane_normal
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_halfSpace
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_hyperplane
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.isClosed_halfSpace
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_inter_section_3_F
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotCLM
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotCLM_apply
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.gradientVec_dualityDotCLM
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotCLM_gradientVec
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotCLM_injective
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_hasFDerivAt_dot_left
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_abs_dotProduct_le
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_exists_dot_of_clm
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.separation_section_3_F
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFnE
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportArgmin
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFnE_eq_coe
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFnE_eq_bot
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.eq_supportFnE_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn_eq_of_mem_argmin
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn_le
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.le_supportFn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn_smul
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_supportDomain
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn_concaveOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.subset_supportHalfSpace
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.halfspace_inter_eq_closure
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_F_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_F_1_halfspaces
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_F_2
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_F_2_example
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.SupportDifferentiableAt
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.footnote_3_F_14
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.supportFn_bounded_sublevel
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_unique_of_differentiable
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_key_estimate
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.duality_differentiable_of_unique
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_F_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityCounterexampleSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_F_1_nonconvex_counterexample
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.prefs_strict_of_weak_strict
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_1a
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_1b
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.nonnegOrthant_upward
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_1b_orthant
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_1_needs_commodity
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.locallyNonsatiated_no_thick_indifference
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.locallyNonsatiated_not_all_bads
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.definition_3_B_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.prefConvex_iff_of_convex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_of_prefConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.half_mixture_of_prefConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefStrictlyConvex.prefConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_2
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_3_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_B_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.figure_3_B_4_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.figure_3_B_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mc_line_hasDerivAt
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mc_line_hasDerivAt_at
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mc_le_deriv_of_slope
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.definition_M_C_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.definition_M_C_1_strict
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_M_C_2
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.concaveOn_iff_neg_convexOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_1_necessity
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_1_sufficiency
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_1_strict
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_1_convex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.definition_M_C_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.StrictlyQuasiconcaveOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.StrictlyQuasiconvexOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.strictlyQuasiconcaveOn_iff_min
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.quasiconcaveOn_iff_neg_quasiconvexOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.strictlyQuasiconcaveOn_iff_neg
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_M_C_7
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.quasiconcaveOn_of_concaveOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.quasiconcave_not_concave_cube
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.quasiconcaveOn_monotone_comp
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.concave_not_preserved
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.neg_pow_four_strictConcave
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mc_segment_point
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3_necessity
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3_sufficiency
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3_strict_sufficiency
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3_strict_necessity
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.theorem_M_C_3_cube
#print axioms Kreps.CompetitiveFirms.Preference.AsymmetricPref
#print axioms Kreps.CompetitiveFirms.Preference.NegativelyTransitive
#print axioms Kreps.CompetitiveFirms.Preference.WeakFromStrict
#print axioms Kreps.CompetitiveFirms.Preference.IndifferenceFromStrict
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9a
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9b
#print axioms Kreps.CompetitiveFirms.Preference.strict_weak_trans
#print axioms Kreps.CompetitiveFirms.Preference.weak_strict_trans
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9c
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9d
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9e
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9f
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9g
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_9h
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_10
#print axioms Kreps.CompetitiveFirms.Preference.problem_1_9
#print axioms Kreps.CompetitiveFirms.Preference.OrderSeparating
#print axioms Kreps.CompetitiveFirms.Preference.exists_positive_summable
#print axioms Kreps.CompetitiveFirms.Preference.WeightedUtility
#print axioms Kreps.CompetitiveFirms.Preference.weightedTerm_le
#print axioms Kreps.CompetitiveFirms.Preference.weightedUtility_mono
#print axioms Kreps.CompetitiveFirms.Preference.weightedUtility_strict
#print axioms Kreps.CompetitiveFirms.Preference.weightedUtility_represents
#print axioms Kreps.CompetitiveFirms.Preference.represents_of_countable_separating
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_11
#print axioms Kreps.CompetitiveFirms.Preference.strict_iff_utility_lt
#print axioms Kreps.CompetitiveFirms.Preference.countable_separating_of_represents
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_12
#print axioms Kreps.CompetitiveFirms.Preference.NoWorseThan
#print axioms Kreps.CompetitiveFirms.Preference.StrictlyBetterThan
#print axioms Kreps.CompetitiveFirms.Preference.StrictlyWorseThan
#print axioms Kreps.CompetitiveFirms.Preference.ContinuousPreference
#print axioms Kreps.CompetitiveFirms.Preference.MetricContinuousPreference
#print axioms Kreps.CompetitiveFirms.Preference.continuousPreference_iff_metric
#print axioms Kreps.CompetitiveFirms.Preference.continuousPreference_of_continuous_utility
#print axioms Kreps.CompetitiveFirms.Preference.ClosedContours
#print axioms Kreps.CompetitiveFirms.Preference.OpenStrictContours
#print axioms Kreps.CompetitiveFirms.Preference.continuousPreference_openStrictContours
#print axioms Kreps.CompetitiveFirms.Preference.closedContours_iff_openStrictContours
#print axioms Kreps.CompetitiveFirms.Preference.openStrictContours_continuousPreference
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_14c
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_14d
#print axioms Kreps.CompetitiveFirms.Preference.SequenceWeakContinuity
#print axioms Kreps.CompetitiveFirms.Preference.SequenceStrictContinuity
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_14a
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_14b
#print axioms Kreps.CompetitiveFirms.Preference.problem_1_11
#print axioms Kreps.CompetitiveFirms.Preference.exists_strict_between
#print axioms Kreps.CompetitiveFirms.Preference.dense_orderSeparating
#print axioms Kreps.CompetitiveFirms.Preference.represents_of_continuous_connected
#print axioms Kreps.CompetitiveFirms.Preference.NonnegativeOrthant
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_15
#print axioms Kreps.CompetitiveFirms.Preference.proposition_1_15_metric
#print axioms Kreps.CompetitiveFirms.Preference.MonotonePreference
#print axioms Kreps.CompetitiveFirms.Preference.StrictlyMonotonePreference
#print axioms Kreps.CompetitiveFirms.Preference.StrictAllIncreasePreference
#print axioms Kreps.CompetitiveFirms.Preference.GloballyInsatiable
#print axioms Kreps.CompetitiveFirms.Preference.LocallyInsatiable
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_2_monotone
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_2_strict
#print axioms Kreps.CompetitiveFirms.Preference.monotone_all_representations
#print axioms Kreps.CompetitiveFirms.Preference.monotone_of_some_representation
#print axioms Kreps.CompetitiveFirms.Preference.strict_all_representations
#print axioms Kreps.CompetitiveFirms.Preference.strict_of_some_representation
#print axioms Kreps.CompetitiveFirms.Preference.strictlyMonotone_monotone
#print axioms Kreps.CompetitiveFirms.Preference.strictlyMonotone_strictAllIncrease
#print axioms Kreps.CompetitiveFirms.Preference.locallyInsatiable_iff_open
#print axioms Kreps.CompetitiveFirms.Preference.locallyInsatiable_global
#print axioms Kreps.CompetitiveFirms.Preference.globallyInsatiable_iff_utility
#print axioms Kreps.CompetitiveFirms.Preference.locallyInsatiable_iff_utility
#print axioms Kreps.CompetitiveFirms.Preference.RaisedBundle
#print axioms Kreps.CompetitiveFirms.Preference.raisedBundle_dist_le
#print axioms Kreps.CompetitiveFirms.Preference.strictAllIncrease_locallyInsatiable
#print axioms Kreps.CompetitiveFirms.Preference.monotone_locallyInsatiable_strictAllIncrease
#print axioms Kreps.CompetitiveFirms.Preference.continuous_strictAllIncrease_monotone
#print axioms Kreps.CompetitiveFirms.Preference.problem_2_6
#print axioms Kreps.CompetitiveFirms.Preference.UnitSegment
#print axioms Kreps.CompetitiveFirms.Preference.LexicographicPreference
#print axioms Kreps.CompetitiveFirms.Preference.lexicographic_rational
#print axioms Kreps.CompetitiveFirms.Preference.lexicographic_not_representable
#print axioms Kreps.CompetitiveFirms.Preference.problem_1_10
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_9_forward
#print axioms Kreps.CompetitiveFirms.Preference.compact_choice_of_continuous_utility
#print axioms Kreps.CompetitiveFirms.Preference.indifference_on_connected_image
#print axioms Kreps.CompetitiveFirms.Preference.lemma_2_10
#print axioms Kreps.CompetitiveFirms.Preference.monotone_path_crossing
#print axioms Kreps.CompetitiveFirms.Preference.StrictRankSeparator
#print axioms Kreps.CompetitiveFirms.Preference.dense_strictRankSeparator
#print axioms Kreps.CompetitiveFirms.Preference.InteriorRankSet
#print axioms Kreps.CompetitiveFirms.Preference.interiorRank_witness
#print axioms Kreps.CompetitiveFirms.Preference.interiorRank_between
#print axioms Kreps.CompetitiveFirms.Preference.interiorRankSet_countable
#print axioms Kreps.CompetitiveFirms.Preference.RationalUnit
#print axioms Kreps.CompetitiveFirms.Preference.interiorRanks_orderIso
#print axioms Kreps.CompetitiveFirms.Preference.RationalRankValue
#print axioms Kreps.CompetitiveFirms.Preference.rationalRankValue_bounds
#print axioms Kreps.CompetitiveFirms.Preference.rationalRankValue_strictMono
#print axioms Kreps.CompetitiveFirms.Preference.RankCutSet
#print axioms Kreps.CompetitiveFirms.Preference.rankCutSet_nonempty
#print axioms Kreps.CompetitiveFirms.Preference.rankCutSet_bddAbove
#print axioms Kreps.CompetitiveFirms.Preference.RankCutUtility
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_nonneg
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_le_one
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_mono
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_upper
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_lower
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_at_rank
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_strict
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_represents
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_attains_rationals
#print axioms Kreps.CompetitiveFirms.Preference.continuous_of_dense_rational_range
#print axioms Kreps.CompetitiveFirms.Preference.rankCutUtility_continuous
#print axioms Kreps.CompetitiveFirms.Preference.continuous_represents_of_continuous_connected
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_9
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_9_metric
#print axioms Kreps.CompetitiveFirms.Preference.Diagonal
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_continuous
#print axioms Kreps.CompetitiveFirms.Preference.MinCoordinate
#print axioms Kreps.CompetitiveFirms.Preference.MaxCoordinate
#print axioms Kreps.CompetitiveFirms.Preference.minCoordinate_nonneg
#print axioms Kreps.CompetitiveFirms.Preference.minCoordinate_le
#print axioms Kreps.CompetitiveFirms.Preference.le_maxCoordinate
#print axioms Kreps.CompetitiveFirms.Preference.maxCoordinate_nonneg
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_indifference_exists
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_weak_iff
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_indifferent_iff
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_indifference_unique
#print axioms Kreps.CompetitiveFirms.Preference.diagonal_indifference_existsUnique
#print axioms Kreps.CompetitiveFirms.Preference.DiagonalCoordinate
#print axioms Kreps.CompetitiveFirms.Preference.diagonalCoordinate_spec
#print axioms Kreps.CompetitiveFirms.Preference.DiagonalUtility
#print axioms Kreps.CompetitiveFirms.Preference.diagonalUtility_nonneg
#print axioms Kreps.CompetitiveFirms.Preference.diagonalUtility_represents
#print axioms Kreps.CompetitiveFirms.Preference.diagonalUtility_diagonal
#print axioms Kreps.CompetitiveFirms.Preference.continuous_of_full_nonnegative_range
#print axioms Kreps.CompetitiveFirms.Preference.diagonalUtility_continuous
#print axioms Kreps.CompetitiveFirms.Preference.proposition_2_9_monotone
#print axioms Kreps.CompetitiveFirms.Preference.continuous_representation_strictAllIncrease
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RationalOn.refl
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.RationalOn.strict_of_not
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.prefContinuous_iff_continuousPreference
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.PrefContinuous.isClosed_contours
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_3_relation
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_3_needs_rationality
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_2
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.lexPref
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_1_rational
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_1_stronglyMonotone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_1_strictlyConvex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.example_3_C_1_not_representable
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.example_3_C_1_not_continuous
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.extendOrthant
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.extendOrthant_apply
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.extendOrthant_continuous
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.representsOn_extendOrthant
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_C_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_C_1_convex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_C_1_monotone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.representsOn_comp_strictMono
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.jumpTransform
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.discontinuous_representation
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.utility_strict_of_monotone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.prefConvex_iff_quasiconcaveOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.prefStrictlyConvex_iff_strictlyQuasiconcaveOn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.flatUtility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_pref_no_concave_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_C_4
#print axioms Kreps.CompetitiveFirms.Consumer.MarshallianDemand
#print axioms Kreps.CompetitiveFirms.Consumer.mem_marshallianDemand_iff
#print axioms Kreps.CompetitiveFirms.Consumer.mem_marshallianDemand_iff_isMaxOn
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_1a
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_1b
#print axioms Kreps.CompetitiveFirms.Consumer.marshallianDemand_zero
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_1c_convex
#print axioms Kreps.CompetitiveFirms.Consumer.marshallianDemand_subsingleton
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_1c_unique
#print axioms Kreps.CompetitiveFirms.Consumer.preferenceChoice_exhausts_budget
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_1d
#print axioms Kreps.CompetitiveFirms.Consumer.SequentialUpper
#print axioms Kreps.CompetitiveFirms.Consumer.SequentialLower
#print axioms Kreps.CompetitiveFirms.Consumer.ParametricMaxima
#print axioms Kreps.CompetitiveFirms.Consumer.parametricMaxima_nonempty
#print axioms Kreps.CompetitiveFirms.Consumer.parametricMaxima_sequentialUpper
#print axioms Kreps.CompetitiveFirms.Consumer.sequentialUpper_upperHemicontinuousAt
#print axioms Kreps.CompetitiveFirms.Consumer.sequentialLower_of_continuous_selections
#print axioms Kreps.CompetitiveFirms.Consumer.LocalCompactBound
#print axioms Kreps.CompetitiveFirms.Consumer.ParametricValue
#print axioms Kreps.CompetitiveFirms.Consumer.parametricValue_eq_of_maximum
#print axioms Kreps.CompetitiveFirms.Consumer.parametricValue_continuous
#print axioms Kreps.CompetitiveFirms.Consumer.LocalCompactBound.mono
#print axioms Kreps.CompetitiveFirms.Consumer.SequentialUpper.isClosed
#print axioms Kreps.CompetitiveFirms.Consumer.SequentialUpper.isCompact
#print axioms Kreps.CompetitiveFirms.Consumer.continuous_of_singleton_correspondence
#print axioms Kreps.CompetitiveFirms.Consumer.SameObjectiveUpperBounds
#print axioms Kreps.CompetitiveFirms.Consumer.maximum_theorem_auxiliary
#print axioms Kreps.CompetitiveFirms.Consumer.maximum_theorem
#print axioms Kreps.CompetitiveFirms.Consumer.sameObjectiveUpperBounds_iff_value_eq
#print axioms Kreps.CompetitiveFirms.Consumer.PriceIncome
#print axioms Kreps.CompetitiveFirms.Consumer.ScaleBundle
#print axioms Kreps.CompetitiveFirms.Consumer.scaleBundle_zero
#print axioms Kreps.CompetitiveFirms.Consumer.scaleBundle_one
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_scaleBundle
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_pos
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_price_continuous
#print axioms Kreps.CompetitiveFirms.Consumer.expenditure_joint_continuous
#print axioms Kreps.CompetitiveFirms.Consumer.BudgetAdjustmentFactor
#print axioms Kreps.CompetitiveFirms.Consumer.BudgetAdjustment
#print axioms Kreps.CompetitiveFirms.Consumer.budgetAdjustment_self
#print axioms Kreps.CompetitiveFirms.Consumer.budgetAdjustment_feasible
#print axioms Kreps.CompetitiveFirms.Consumer.budgetAdjustment_continuous
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_continuous_selection
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_sequentialLower
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_sequentialUpper
#print axioms Kreps.CompetitiveFirms.Consumer.budgetSet_localCompactBound
#print axioms Kreps.CompetitiveFirms.Consumer.IndirectUtility
#print axioms Kreps.CompetitiveFirms.Consumer.indirectUtility_eq_of_mem
#print axioms Kreps.CompetitiveFirms.Consumer.indirectUtility_zero
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_3a
#print axioms Kreps.CompetitiveFirms.Consumer.consumer_maximum_theorem
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_3b
#print axioms Kreps.CompetitiveFirms.Consumer.marshallianDemand_localCompactBound
#print axioms Kreps.CompetitiveFirms.Consumer.marshallianDemand_isCompact
#print axioms Kreps.CompetitiveFirms.Consumer.marshallianDemand_upperHemicontinuous
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_3c
#print axioms Kreps.CompetitiveFirms.Consumer.proposition_3_3b_unique
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.budgetSet_coord_le
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.isClosed_budgetSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.isCompact_budgetSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.zero_mem_budgetSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.bddAbove_image_budgetSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.le_indirectUtility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_2_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.homogeneousZeroCorr_walrasianDemand
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dotProduct_sub_le_euclidDist
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exists_better_affordable
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_2_ii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.walrasLawCorr_walrasianDemand
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_2_iii_convex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_2_iii_unique
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_2_iii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.deriv_nonpos_of_feasible
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.gradientVec_apply
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.ump_kuhn_tucker
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equations_3_D_2_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_D_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_D_5
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.footnote_3_D_10
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.lagrange_multiplier_marginal_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.ump_kuhn_tucker_sufficient
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.ump_kuhn_tucker_sufficient_concave
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_3_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_3_ii_wealth
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_3_ii_prices
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.pwDomainSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_pwDomainSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_3_iii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtility_eq_kreps
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_D_3_iv
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.indirectUtility_comp
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.empConstraintSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.hicksianDemand
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure_eq_supportFn
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.mem_hicksianDemand_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_isClosed_nonnegOrthant
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.isClosed_empConstraintSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_bddBelow
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure_nonneg
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_dotProduct_pos
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_exists_scale_down
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure_eq_of_mem
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_1_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_3_ii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_1_ii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_3_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_4_convex
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_4_unique
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_3_iii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_4_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_4_printed_counterexample
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_2_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_2_ii_utility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_2_ii_prices
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_convex_strictlyPositive
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_2_iii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure_le_linear
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_E_1_left
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_E_1_right
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_indirectUtility_ge_zero
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_E_4_left
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.equation_3_E_4_right
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.compensated_own_price
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_1_lam_pos
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_E_1_counterexample
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hasDerivAt_line
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hasDerivAt_path
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hasDerivAt_path_apply
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.eventually_pwDomain
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hasDerivAt_eq_zero_of_eventually_const
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.walras_deriv_identity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.homogeneous_deriv_identity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.priceElasticity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.wealthElasticity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.budgetShare
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_1_matrix
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_1_elasticity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_2
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_2_matrix
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_3
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_E_3_matrix
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_2_price
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_2_wealth
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_3
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_3_via_homogeneity
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.HomogeneousOneInWealth
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_4_wealthJacobian
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_4
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_E_4_engel
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.WeakAxiom
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.ValuesInOrthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.compensatedWealth
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.CompensatedLawOfDemand
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.compensatedWealth_pos
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.weakAxiom_iff_compensated
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_F_1_i
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_F_1_ii
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_F_1
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.own_price_compensated_law
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.figure_2_F_4
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.leontiefDemand
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.leontiefDemand_walras
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.leontiefDemand_homogeneous
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.leontiefDemand_orthant
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.leontiefDemand_weakAxiom
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.own_price_strict_counterexample
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.NegSemidef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.NegDef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.PosSemidefMWG
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.PosDefMWG
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.posSemidefMWG_iff_neg
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.posDefMWG_iff_neg
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.NegDef.negSemidef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.posSemidefMWG_iff_posSemidef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.posDefMWG_iff_posDef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutskyMatrix
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutskyMatrix_eq
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutskyMatrix_mulVec
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.hasDerivAt_nonpos_of_right_le
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_F_2
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutsky_diag_nonpos
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.giffen_imp_inferior
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.proposition_2_F_3
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_7
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutsky_det_eq_zero
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.slutsky_not_negDef
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.symmetric_of_two_by_two
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_11
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_9b
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_8
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_5
#print axioms Kreps.CompetitiveFirms.ConsumerChoice.exercise_2_F_5_infinitesimal
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.relations_isOpen_strictlyPositive
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.relations_eventually_strictlyPositive
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_empConstraintSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.shephard_lemma
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotLin
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.dualityDotLin_apply
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.eventually_hasFDerivAt_expenditure
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_2_i
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_2_ii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_2_iii
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_2_iv
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.every_good_has_substitute
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.jacobian_slutsky_comp
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.relations_indirectUtility_gt_zero
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_3
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.slutsky_matrix_properties
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.no_rationalization_of_asymmetric_slutsky
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.hicks_le_slutsky_compensation
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_4
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.royCounterexampleUtility
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.relations_cube_strictMono
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.royCounterexample_demand
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_G_4_printed_counterexample
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exercise_3_G_1
#print axioms Kreps.CompetitiveFirms.profitFn
#print axioms Kreps.CompetitiveFirms.profit
#print axioms Kreps.CompetitiveFirms.supply
#print axioms Kreps.CompetitiveFirms.le_profitFn
#print axioms Kreps.CompetitiveFirms.profitFn_le
#print axioms Kreps.CompetitiveFirms.profitFn_eq_coe
#print axioms Kreps.CompetitiveFirms.profitFn_eq_top
#print axioms Kreps.CompetitiveFirms.profitFn_lt_top_iff
#print axioms Kreps.CompetitiveFirms.profit_eq_of_mem_supply
#print axioms Kreps.CompetitiveFirms.profitFn_eq_of_mem_supply
#print axioms Kreps.CompetitiveFirms.mem_supply_iff
#print axioms Kreps.CompetitiveFirms.profit_eq_neg_supportFn
#print axioms Kreps.CompetitiveFirms.supply_eq_neg_supportArgmin
#print axioms Kreps.CompetitiveFirms.bddAbove_iff_bddBelow_neg
#print axioms Kreps.CompetitiveFirms.oneForOneTech
#print axioms Kreps.CompetitiveFirms.example_5_C_profit_oneForOne
#print axioms Kreps.CompetitiveFirms.exercise_5_C_1
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_i
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_ii
#print axioms Kreps.CompetitiveFirms.exercise_5_C_2
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_ii_real
#print axioms Kreps.CompetitiveFirms.nonneg_of_bdd_freeDisposal
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_iii_nonneg
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_iii
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_iii_counterexample
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_iv
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_v_convex
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_v_strict
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vi
#print axioms Kreps.CompetitiveFirms.hotellingCounterexampleSet
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vi_nonconvex_counterexample
#print axioms Kreps.CompetitiveFirms.law_of_supply
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_psd
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_euler
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii
#print axioms Kreps.CompetitiveFirms.IncreasingReturns
#print axioms Kreps.CompetitiveFirms.PositiveDecreasingReturns
#print axioms Kreps.CompetitiveFirms.PositiveConstantReturns
#print axioms Kreps.CompetitiveFirms.DecreasingReturns
#print axioms Kreps.CompetitiveFirms.decreasingReturns_iff
#print axioms Kreps.CompetitiveFirms.increasingReturns_iff
#print axioms Kreps.CompetitiveFirms.positiveConstantReturns_iff
#print axioms Kreps.CompetitiveFirms.constantReturns_iff_book
#print axioms Kreps.CompetitiveFirms.constantReturns_iff_positive_and_zero
#print axioms Kreps.CompetitiveFirms.proposition_9_1
#print axioms Kreps.CompetitiveFirms.corollary_9_2
#print axioms Kreps.CompetitiveFirms.proposition_9_3_homogeneity
#print axioms Kreps.CompetitiveFirms.profitFn_zero
#print axioms Kreps.CompetitiveFirms.proposition_9_3_convex
#print axioms Kreps.CompetitiveFirms.ProfitSubgradient
#print axioms Kreps.CompetitiveFirms.proposition_9_3_subgradient
#print axioms Kreps.CompetitiveFirms.proposition_9_4
#print axioms Kreps.CompetitiveFirms.ImprovedCombination
#print axioms Kreps.CompetitiveFirms.dot_pos_of_nonneg_ne_zero
#print axioms Kreps.CompetitiveFirms.proposition_9_5
#print axioms Kreps.CompetitiveFirms.proposition_9_6
#print axioms Kreps.CompetitiveFirms.lemma_9_12
#print axioms Kreps.CompetitiveFirms.corollary_9_13
#print axioms Kreps.CompetitiveFirms.supply_cyclic
#print axioms Kreps.CompetitiveFirms.deriv_cyclic
#print axioms Kreps.CompetitiveFirms.sum_range_cast_id
#print axioms Kreps.CompetitiveFirms.thinCycle
#print axioms Kreps.CompetitiveFirms.thinCycle_bound
#print axioms Kreps.CompetitiveFirms.cyclic_symm
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_symm
#print axioms Kreps.CompetitiveFirms.abs_dotProduct_le_norm
#print axioms Kreps.CompetitiveFirms.hotelling_of_continuousAt
#print axioms Kreps.CompetitiveFirms.supply_continuousAt_of_single
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_general
#print axioms Kreps.CompetitiveFirms.ssY
#print axioms Kreps.CompetitiveFirms.ssSupply
#print axioms Kreps.CompetitiveFirms.ssSupply_mem_supply
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_symm_instance
#print axioms Kreps.CompetitiveFirms.ss_supply_eq
#print axioms Kreps.CompetitiveFirms.proposition_5_C_1_vii_general_instance
#print axioms Kreps.CompetitiveFirms.normalizedPlan
#print axioms Kreps.CompetitiveFirms.RecessionProperty
#print axioms Kreps.CompetitiveFirms.FinitePositiveProfit
#print axioms Kreps.CompetitiveFirms.nonpos_of_positive_tests
#print axioms Kreps.CompetitiveFirms.recession_of_finitePositiveProfit
#print axioms Kreps.CompetitiveFirms.norm_normalizedPlan
#print axioms Kreps.CompetitiveFirms.finitePositiveProfit_of_recession
#print axioms Kreps.CompetitiveFirms.recession_iff_finitePositiveProfit
#print axioms Kreps.CompetitiveFirms.RationalizesProduction
#print axioms Kreps.CompetitiveFirms.ProductionInequalities
#print axioms Kreps.CompetitiveFirms.ProductionUpperSet
#print axioms Kreps.CompetitiveFirms.proposition_9_10_bounds
#print axioms Kreps.CompetitiveFirms.proposition_9_10
#print axioms Kreps.CompetitiveFirms.FreeDisposalHull
#print axioms Kreps.CompetitiveFirms.subset_freeDisposalHull
#print axioms Kreps.CompetitiveFirms.freeDisposal_freeDisposalHull
#print axioms Kreps.CompetitiveFirms.convex_freeDisposalHull
#print axioms Kreps.CompetitiveFirms.freeDisposalHull_min
#print axioms Kreps.CompetitiveFirms.freeDisposalHull_eq_add
#print axioms Kreps.CompetitiveFirms.isClosed_freeDisposalHull
#print axioms Kreps.CompetitiveFirms.profit_bound_freeDisposalHull
#print axioms Kreps.CompetitiveFirms.proposition_9_11_rationalizes
#print axioms Kreps.CompetitiveFirms.proposition_9_11
#print axioms Kreps.CompetitiveFirms.proposition_9_11_minimal
#print axioms Kreps.CompetitiveFirms.problem_9_6
#print axioms Kreps.CompetitiveFirms.bounded_profit_upper_section
#print axioms Kreps.CompetitiveFirms.compact_profit_upper_section
#print axioms Kreps.CompetitiveFirms.supply_nonempty_of_locally_finite
#print axioms Kreps.CompetitiveFirms.finitePositiveProfit_eventually
#print axioms Kreps.CompetitiveFirms.proposition_9_7
#print axioms Kreps.CompetitiveFirms.recession_of_compact_generator
#print axioms Kreps.CompetitiveFirms.proposition_9_11_recession
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expDomain
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.lt_expenditure_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.expenditure_lt_iff
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_indirectUtility_zero_wealth
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.exp_continuousAt_indirectUtility_prices
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_E_2_iv
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.HD1OnPos
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.MonotoneOnPos
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.posPrices
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_strictlyPositive_of_le
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_apply_eq_dot
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_concave_le_tangent
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_euler
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_gradient_nonneg
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_supergradient_mem
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_H_1
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.integ_exists_supergradient
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.proposition_3_H_1_general
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.isClosed_recoveredSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.convex_recoveredSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet_subset_orthant
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet_upward
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet_antitone
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet_ssubset
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.subset_recoveredSet
#print axioms Kreps.CompetitiveFirms.ClassicalDemand.recoveredSet_generates_expenditure
#print axioms Kreps.CompetitiveFirms.profit_continuousOn_of_finite
#print axioms Kreps.CompetitiveFirms.profit_continuousAt_of_locally_finite
#print axioms Kreps.CompetitiveFirms.ProfitUpperSection
#print axioms Kreps.CompetitiveFirms.locally_bounded_profit_upper_sections_of_locally_finite
#print axioms Kreps.CompetitiveFirms.locally_bounded_profit_upper_sections
#print axioms Kreps.CompetitiveFirms.profit_upper_sections_sequentialUpper
#print axioms Kreps.CompetitiveFirms.lemma_9_8
#print axioms Kreps.CompetitiveFirms.proposition_9_9
#print axioms Kreps.CompetitiveFirms.ClosedFreeDisposalHull
#print axioms Kreps.CompetitiveFirms.subset_closedFreeDisposalHull
#print axioms Kreps.CompetitiveFirms.closedFreeDisposalHull_geometry
#print axioms Kreps.CompetitiveFirms.freeDisposal_closure
#print axioms Kreps.CompetitiveFirms.closedFreeDisposalHull_disposal
#print axioms Kreps.CompetitiveFirms.profitFn_mono
#print axioms Kreps.CompetitiveFirms.closedFreeDisposalHull_eq
#print axioms Kreps.CompetitiveFirms.profitFn_closedFreeDisposalHull
#print axioms Kreps.CompetitiveFirms.proposition_9_16
#print axioms Kreps.CompetitiveFirms.corollary_9_19
#print axioms Kreps.CompetitiveFirms.closedFreeDisposalHull_eq_of_positive_profit
#print axioms Kreps.CompetitiveFirms.proposition_9_17
#print axioms Kreps.CompetitiveFirms.corollary_9_18_recovery
#print axioms Kreps.CompetitiveFirms.problem_9_8
#print axioms Kreps.CompetitiveFirms.profitSubgradient_iff_supply
#print axioms Kreps.CompetitiveFirms.corollary_9_18_subgradient_hull
#print axioms Kreps.CompetitiveFirms.RecoveredTechnology
#print axioms Kreps.CompetitiveFirms.recoveredTechnology_closed
#print axioms Kreps.CompetitiveFirms.recoveredTechnology_convex
#print axioms Kreps.CompetitiveFirms.recoveredTechnology_disposal
#print axioms Kreps.CompetitiveFirms.homogeneous_subgradient_linear
#print axioms Kreps.CompetitiveFirms.recoveredTechnology_attainment
#print axioms Kreps.CompetitiveFirms.proposition_9_14
#print axioms Kreps.CompetitiveFirms.eventually_lt_of_hasDerivAt_neg
#print axioms Kreps.CompetitiveFirms.exists_dir_of_not_nonneg_multiple
#print axioms Kreps.CompetitiveFirms.foc_5_C_1
#print axioms Kreps.CompetitiveFirms.foc_5_C_1_ratio
#print axioms Kreps.CompetitiveFirms.foc_5_C_1_sufficient
#print axioms Kreps.CompetitiveFirms.cubeTransformation
#print axioms Kreps.CompetitiveFirms.foc_5_C_1_needs_cq
#print axioms Kreps.CompetitiveFirms.foc_5_C_2
#print axioms Kreps.CompetitiveFirms.foc_5_C_2_mrts
#print axioms Kreps.CompetitiveFirms.concave_le_tangent
#print axioms Kreps.CompetitiveFirms.foc_5_C_2_sufficient
#print axioms Kreps.CompetitiveFirms.inputReq
#print axioms Kreps.CompetitiveFirms.costFn
#print axioms Kreps.CompetitiveFirms.costFnE
#print axioms Kreps.CompetitiveFirms.condDemand
#print axioms Kreps.CompetitiveFirms.inputReq_subset_nonneg
#print axioms Kreps.CompetitiveFirms.dot_nonneg_of_nonneg
#print axioms Kreps.CompetitiveFirms.bddBelow_of_subset_nonneg
#print axioms Kreps.CompetitiveFirms.vcost_smul
#print axioms Kreps.CompetitiveFirms.vcost_mono
#print axioms Kreps.CompetitiveFirms.vcost_concaveOn
#print axioms Kreps.CompetitiveFirms.vcost_iii
#print axioms Kreps.CompetitiveFirms.vdemand_smul
#print axioms Kreps.CompetitiveFirms.vdemand_convex
#print axioms Kreps.CompetitiveFirms.vdemand_strict
#print axioms Kreps.CompetitiveFirms.supportFn_hasFDerivAt_of_compact
#print axioms Kreps.CompetitiveFirms.vcost_shephard
#print axioms Kreps.CompetitiveFirms.vdemand_law
#print axioms Kreps.CompetitiveFirms.vdemand_derivative
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_i_hom
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_i_mono
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_ii
#print axioms Kreps.CompetitiveFirms.continuous_extendVec_neg
#print axioms Kreps.CompetitiveFirms.inputReq_eq_section
#print axioms Kreps.CompetitiveFirms.isClosed_inputReq
#print axioms Kreps.CompetitiveFirms.upward_inputReq
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_iii
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_iv
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_v_convex
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_v_strict
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_vi
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_vii
#print axioms Kreps.CompetitiveFirms.inputReq_smul
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_viii
#print axioms Kreps.CompetitiveFirms.proposition_5_C_2_ix
#print axioms Kreps.CompetitiveFirms.exercise_5_C_5_i
#print axioms Kreps.CompetitiveFirms.exercise_5_C_5_ii
#print axioms Kreps.CompetitiveFirms.NonnegativeInputs
#print axioms Kreps.CompetitiveFirms.proposition_9_24_a
#print axioms Kreps.CompetitiveFirms.compact_cost_sublevel
#print axioms Kreps.CompetitiveFirms.proposition_9_24_b
#print axioms Kreps.CompetitiveFirms.proposition_9_24_c
#print axioms Kreps.CompetitiveFirms.proposition_9_24_d
#print axioms Kreps.CompetitiveFirms.proposition_9_24_e
#print axioms Kreps.CompetitiveFirms.CostSupergradient
#print axioms Kreps.CompetitiveFirms.proposition_9_24_f
#print axioms Kreps.CompetitiveFirms.proposition_9_24_j
#print axioms Kreps.CompetitiveFirms.WeakNesting
#print axioms Kreps.CompetitiveFirms.StrongNesting
#print axioms Kreps.CompetitiveFirms.proposition_9_25_weak
#print axioms Kreps.CompetitiveFirms.proposition_9_25_strong
#print axioms Kreps.CompetitiveFirms.nonnegative_cost_supergradient
#print axioms Kreps.CompetitiveFirms.proposition_9_24_i
#print axioms Kreps.CompetitiveFirms.ComprehensiveHull
#print axioms Kreps.CompetitiveFirms.comprehensiveHull_eq_neg
#print axioms Kreps.CompetitiveFirms.closed_comprehensiveHull_eq_neg
#print axioms Kreps.CompetitiveFirms.nonnegative_closed_comprehensiveHull
#print axioms Kreps.CompetitiveFirms.finitePositiveProfit_neg_inputs
#print axioms Kreps.CompetitiveFirms.profit_neg_inputs
#print axioms Kreps.CompetitiveFirms.proposition_9_24_h_value
#print axioms Kreps.CompetitiveFirms.proposition_9_24_h_identification
#print axioms Kreps.CompetitiveFirms.continuousAt_selection_of_singleton
#print axioms Kreps.CompetitiveFirms.supply_sequentialUpper
#print axioms Kreps.CompetitiveFirms.supply_upperHemicontinuousAt
#print axioms Kreps.CompetitiveFirms.proposition_9_22
#print axioms Kreps.CompetitiveFirms.proposition_9_21
#print axioms Kreps.CompetitiveFirms.proposition_9_22_iff
#print axioms Kreps.CompetitiveFirms.problem_9_3
#print axioms Kreps.CompetitiveFirms.proposition_9_9_singleton
#print axioms Kreps.CompetitiveFirms.proposition_9_24_g
#print axioms Kreps.CompetitiveFirms.proposition_9_24_j_converse
#print axioms Kreps.CompetitiveFirms.proposition_9_24_j_iff
#print axioms Kreps.CompetitiveFirms.proposition_9_24_j_neighborhood
#print axioms Kreps.CompetitiveFirms.proposition_9_24_j_symmetry
#print axioms Kreps.CompetitiveFirms.profitFn_closedConvexHull
#print axioms Kreps.CompetitiveFirms.upper_halfspace_inter_eq_closure
#print axioms Kreps.CompetitiveFirms.proposition_9_20_a
#print axioms Kreps.CompetitiveFirms.bounded_of_all_profits_finite
#print axioms Kreps.CompetitiveFirms.proposition_9_20_b
#print axioms Kreps.CompetitiveFirms.global_exists_supergradient
#print axioms Kreps.CompetitiveFirms.RecoveredSupportSet
#print axioms Kreps.CompetitiveFirms.recoveredSupportSet_geometry
#print axioms Kreps.CompetitiveFirms.proposition_9_20_c
#print axioms Kreps.CompetitiveFirms.InputGraph
#print axioms Kreps.CompetitiveFirms.SignedInputGraph
#print axioms Kreps.CompetitiveFirms.FeasibleOutputs
#print axioms Kreps.CompetitiveFirms.NonnegativeOutputs
#print axioms Kreps.CompetitiveFirms.InputDisposal
#print axioms Kreps.CompetitiveFirms.proposition_9_23_a
#print axioms Kreps.CompetitiveFirms.proposition_9_23_b
#print axioms Kreps.CompetitiveFirms.proposition_9_23_c
#print axioms Kreps.CompetitiveFirms.proposition_9_23_d
#print axioms Kreps.CompetitiveFirms.proposition_9_23_d_fibers
#print axioms Kreps.CompetitiveFirms.inputGraph_convex_iff_signed
#print axioms Kreps.CompetitiveFirms.proposition_9_23_e
#print axioms Kreps.CompetitiveFirms.inputGraph_closed_iff_signed
#print axioms Kreps.CompetitiveFirms.proposition_9_23_e_fibers
#print axioms Kreps.CompetitiveFirms.DisconnectedRequirements
#print axioms Kreps.CompetitiveFirms.proposition_9_23_c_counterexample
#print axioms Kreps.CompetitiveFirms.proposition_9_23_d_counterexample
#print axioms Kreps.CompetitiveFirms.HyperbolicRequirements
#print axioms Kreps.CompetitiveFirms.hyperbolicRequirements_closed
#print axioms Kreps.CompetitiveFirms.hyperbolicRequirements_domain
#print axioms Kreps.CompetitiveFirms.proposition_9_23_e_counterexample
#print axioms Kreps.CompetitiveFirms.ParametricCost
#print axioms Kreps.CompetitiveFirms.parametricCost_lowerSemicontinuous
#print axioms Kreps.CompetitiveFirms.parametricCost_upperSemicontinuous
#print axioms Kreps.CompetitiveFirms.parametricCost_argmin_sequentialUpper
#print axioms Kreps.CompetitiveFirms.proposition_9_26_lower
#print axioms Kreps.CompetitiveFirms.proposition_9_26_continuous
#print axioms Kreps.CompetitiveFirms.problem_9_14
#print axioms Kreps.CompetitiveFirms.JumpThreshold
#print axioms Kreps.CompetitiveFirms.JumpRequirements
#print axioms Kreps.CompetitiveFirms.jumpRequirements_closed
#print axioms Kreps.CompetitiveFirms.jumpRequirements_nesting
#print axioms Kreps.CompetitiveFirms.jumpRequirements_cost
#print axioms Kreps.CompetitiveFirms.jumpRequirements_cost_discontinuous
#print axioms Kreps.CompetitiveFirms.five_commodity_netput
#print axioms Kreps.CompetitiveFirms.ThreePlanTechnology
#print axioms Kreps.CompetitiveFirms.threePlan_profit
#print axioms Kreps.CompetitiveFirms.threePlan_supply
#print axioms Kreps.CompetitiveFirms.threePlan_extra_subgradient
#print axioms Kreps.CompetitiveFirms.threePlan_extra_in_hull
#print axioms Kreps.CompetitiveFirms.shutdown_iff_nonnegative_profit
#print axioms Kreps.CompetitiveFirms.LeftHalfspace
#print axioms Kreps.CompetitiveFirms.leftHalfspace_geometry
#print axioms Kreps.CompetitiveFirms.leftHalfspace_profit_top
#print axioms Kreps.CompetitiveFirms.problem_9_7_infinite_profit
#print axioms Kreps.CompetitiveFirms.problem_9_8_full
#print axioms Kreps.CompetitiveFirms.profitFn_univ_nonzero
#print axioms Kreps.CompetitiveFirms.ClosedUnattainedTechnology
#print axioms Kreps.CompetitiveFirms.closedUnattained_closed
#print axioms Kreps.CompetitiveFirms.closedUnattained_cost_negative
#print axioms Kreps.CompetitiveFirms.closedUnattained_near_zero
#print axioms Kreps.CompetitiveFirms.closedUnattained_profit_zero
#print axioms Kreps.CompetitiveFirms.closedUnattained_supply_empty
#print axioms Kreps.CompetitiveFirms.profitFn_univ_finite_domain
#print axioms Kreps.CompetitiveFirms.profitFn_univ_not_continuous_zero
#print axioms Kreps.CompetitiveFirms.StrictNegativeTechnology
#print axioms Kreps.CompetitiveFirms.strictNegative_profit_zero
#print axioms Kreps.CompetitiveFirms.problem_9_2_nonidentification
#print axioms Kreps.CompetitiveFirms.strictNegative_supply_empty
#print axioms Kreps.CompetitiveFirms.nonpositiveTechnology_recession
#print axioms Kreps.CompetitiveFirms.problem_9_7_zero_price_unbounded_supply
#print axioms Kreps.CompetitiveFirms.nonpositiveTechnology_regular
#print axioms Kreps.CompetitiveFirms.FiniteValueDomain
#print axioms Kreps.CompetitiveFirms.finiteValueDomain_convex
#print axioms Kreps.CompetitiveFirms.problem_9_10b
#print axioms Kreps.CompetitiveFirms.profitFn_lowerSemicontinuous
#print axioms Kreps.CompetitiveFirms.profitFn_not_bot
#print axioms Kreps.CompetitiveFirms.profit_convexOn_finiteDomain
#print axioms Kreps.CompetitiveFirms.profit_continuousOn_interior_domain
#print axioms Kreps.CompetitiveFirms.profitFn_continuousOn_interior_complement
#print axioms Kreps.CompetitiveFirms.profitFn_continuousAt_top
#print axioms Kreps.CompetitiveFirms.profitFn_continuousOn_interior_domain
#print axioms Kreps.CompetitiveFirms.NegativeFiniteDomainCone
#print axioms Kreps.CompetitiveFirms.RecoveredExtendedTechnology
#print axioms Kreps.CompetitiveFirms.negativeFiniteDomainCone_geometry
#print axioms Kreps.CompetitiveFirms.recoveredExtendedTechnology_add_direction
#print axioms Kreps.CompetitiveFirms.SqrtTechnology
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_closed
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_zero
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_plan
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_bound
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_attained
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_formula
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_top_input
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_top_output
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_top_zero_input
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_finite_domain
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_profit_zero
#print axioms Kreps.CompetitiveFirms.sqrtTechnology_boundary_discontinuous
#print axioms Kreps.CompetitiveFirms.AdditiveTechnology
#print axioms Kreps.CompetitiveFirms.additive_nat_succ_smul
#print axioms Kreps.CompetitiveFirms.additive_positive_profit_top
#print axioms Kreps.CompetitiveFirms.problem_9_5b
#print axioms Kreps.CompetitiveFirms.additive_shutdown_profit
#print axioms Kreps.CompetitiveFirms.IntegerOutputTechnology
#print axioms Kreps.CompetitiveFirms.integerOutput_additive
#print axioms Kreps.CompetitiveFirms.integerOutput_not_increasingReturns
#print axioms Kreps.CompetitiveFirms.AxesTechnology
#print axioms Kreps.CompetitiveFirms.axes_increasingReturns
#print axioms Kreps.CompetitiveFirms.axes_not_additive
#print axioms Kreps.CompetitiveFirms.additive_strictly_negative_profit
#print axioms Kreps.CompetitiveFirms.continuousAt_projected_supply
#print axioms Kreps.CompetitiveFirms.problem_9_4
#print axioms Kreps.CompetitiveFirms.recession_nonpositive_ray
#print axioms Kreps.CompetitiveFirms.productionUpperSet_geometry
#print axioms Kreps.CompetitiveFirms.productionUpperSet_not_recession
#print axioms Kreps.CompetitiveFirms.one_good_upperSet_recession
#print axioms Kreps.CompetitiveFirms.convex_of_gradient_derivative_nonnegative
#print axioms Kreps.CompetitiveFirms.homogeneous_zero_derivative
#print axioms Kreps.CompetitiveFirms.symmetric_jacobian_dot
#print axioms Kreps.CompetitiveFirms.candidate_supply_profit_derivative
#print axioms Kreps.CompetitiveFirms.profit_hessian_convex
#print axioms Kreps.CompetitiveFirms.smooth_profit_criterion
#print axioms Kreps.CompetitiveFirms.smooth_supply_criterion
#print axioms Kreps.CompetitiveFirms.smooth_supply_necessary
#print axioms Kreps.CompetitiveFirms.smooth_supply_iff
#print axioms Kreps.CompetitiveFirms.smooth_profit_necessary
#print axioms Kreps.CompetitiveFirms.smooth_profit_iff
#print axioms Kreps.CompetitiveFirms.RationalizesInputs
#print axioms Kreps.CompetitiveFirms.InputDataUpperSet
#print axioms Kreps.CompetitiveFirms.input_data_bounds
#print axioms Kreps.CompetitiveFirms.input_data_rationalization
#print axioms Kreps.CompetitiveFirms.input_cost_bound_comprehensiveHull
#print axioms Kreps.CompetitiveFirms.finite_input_data_rationalization
#print axioms Kreps.CompetitiveFirms.comprehensive_input_data_minimal
#print axioms Kreps.CompetitiveFirms.LocallyHigherOutputs
#print axioms Kreps.CompetitiveFirms.locallyHigherOutputs_of_dominated
#print axioms Kreps.CompetitiveFirms.nested_input_local_improvement_iff
#print axioms Kreps.CompetitiveFirms.InteriorFeasibleOutputs
#print axioms Kreps.CompetitiveFirms.interiorFeasibleOutputs_locallyHigher
#print axioms Kreps.CompetitiveFirms.input_challenge_1
#print axioms Kreps.CompetitiveFirms.input_challenge_1_literal
#print axioms Kreps.CompetitiveFirms.lowerHemicontinuous_iff_sequentialLower
#print axioms Kreps.CompetitiveFirms.lowerHemicontinuousWithinAt_iff_subtype
#print axioms Kreps.CompetitiveFirms.input_challenge_1_book
#print axioms Kreps.CompetitiveFirms.candidateCost_monotone_prices
#print axioms Kreps.CompetitiveFirms.normalized_positive_price
#print axioms Kreps.CompetitiveFirms.recoveredSet_strict_approximation
#print axioms Kreps.CompetitiveFirms.recoveredSet_lowerHemicontinuous
#print axioms Kreps.CompetitiveFirms.recoveredSet_sequentialUpper
#print axioms Kreps.CompetitiveFirms.recoveredSet_zero_goods
#print axioms Kreps.CompetitiveFirms.input_challenge_2
#print axioms Kreps.CompetitiveFirms.input_challenge_2_book_continuous
#print axioms Kreps.CompetitiveFirms.productionPlan
#print axioms Kreps.CompetitiveFirms.productionInputs
#print axioms Kreps.CompetitiveFirms.productionTechnology
#print axioms Kreps.CompetitiveFirms.productionInputs_plan
#print axioms Kreps.CompetitiveFirms.productionPlan_inputs
#print axioms Kreps.CompetitiveFirms.productionTechnology_mem
#print axioms Kreps.CompetitiveFirms.productionPlan_add
#print axioms Kreps.CompetitiveFirms.productionPlan_smul
#print axioms Kreps.CompetitiveFirms.productionFunction_recovered
#print axioms Kreps.CompetitiveFirms.productionTechnology_freeDisposal
#print axioms Kreps.CompetitiveFirms.productionTechnology_convex
#print axioms Kreps.CompetitiveFirms.productionTechnology_closed
#print axioms Kreps.CompetitiveFirms.productionTechnology_scale
#print axioms Kreps.CompetitiveFirms.productionTechnology_decreasingReturns
#print axioms Kreps.CompetitiveFirms.productionTechnology_increasingReturns
#print axioms Kreps.CompetitiveFirms.productionTechnology_additive
#print axioms Kreps.CompetitiveFirms.productionTechnology_constantReturns
#print axioms Kreps.CompetitiveFirms.productionTechnology_noFreeLunch
#print axioms Kreps.CompetitiveFirms.productionTechnology_shutdown
#print axioms Kreps.CompetitiveFirms.productionPlan_profit
#print axioms Kreps.CompetitiveFirms.productionTechnology_supply
#print axioms Kreps.CompetitiveFirms.productionTechnology_profit
#print axioms Kreps.CompetitiveFirms.productionTechnology_inputs
#print axioms Kreps.CompetitiveFirms.productionFunction_optimal_iff_foc
#print axioms Kreps.CompetitiveFirms.productionFiber
#print axioms Kreps.CompetitiveFirms.productionFunction
#print axioms Kreps.CompetitiveFirms.productionFunction_attained
#print axioms Kreps.CompetitiveFirms.productionFunction_representation
#print axioms Kreps.CompetitiveFirms.productionFunction_cost_attainment
#print axioms Kreps.CompetitiveFirms.BoundarySegmentTechnology
#print axioms Kreps.CompetitiveFirms.boundaryPlan
#print axioms Kreps.CompetitiveFirms.boundaryPlan_mem
#print axioms Kreps.CompetitiveFirms.boundaryPlan_efficient
#print axioms Kreps.CompetitiveFirms.boundaryPlan_not_positive_supply
#print axioms Kreps.CompetitiveFirms.boundarySegment_closed
#print axioms Kreps.CompetitiveFirms.boundarySegment_freeDisposal
#print axioms Kreps.CompetitiveFirms.boundarySegment_convex
#print axioms Kreps.CompetitiveFirms.boundarySegment_recession
#print axioms Kreps.CompetitiveFirms.boundaryPlan_zero_price_supply
#print axioms Kreps.CompetitiveFirms.boundaryPlan_affine
#print axioms Kreps.CompetitiveFirms.boundarySegment_not_improvedCombination
#print axioms Kreps.CompetitiveFirms.midpoint_support_endpoints
#print axioms Kreps.CompetitiveFirms.supply_segment_subgradient
#print axioms Kreps.CompetitiveFirms.supported_segment_not_differentiable
