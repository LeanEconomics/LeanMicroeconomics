import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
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
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.OrderClosed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.Deriv.Abs
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Commodities and consumption sets

MWG, Sections 2.B and 2.C, pp. 17–20. A commodity vector is a point of `ℝ^L`, encoded as
`Fin L → ℝ`. The standard consumption set is the nonnegative orthant `ℝ^L_+`; it is convex
(p. 19). The six consumption sets drawn in Figures 2.C.1–2.C.6 are defined for `L = 2`
(good `0` is the horizontal axis, good `1` the vertical axis), and the text's claims on
p. 20 are proved: the sets of Figures 2.C.1, 2.C.4, 2.C.5 and 2.C.6 are convex, and those of
Figures 2.C.2 and 2.C.3 are not.

The orthant is bridged to Kreps' `NonnegativeOrthant` subtype (Kreps I, Chapter 3).
-/

namespace Kreps.ClassicDemandTheory.ConsumerChoice

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+ = {x ∈ ℝ^L : x_ℓ ≥ 0}`. -/
def nonnegOrthant (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ l, 0 ≤ x l}

/-- Membership in `ℝ^L_+` is the pointwise order `0 ≤ x`. -/
theorem mem_nonnegOrthant_iff {L : ℕ} (x : Fin L → ℝ) : x ∈ nonnegOrthant L ↔ 0 ≤ x :=
  Iff.rfl

/-- Bridge: MWG's `ℝ^L_+` is exactly the carrier of Kreps' `NonnegativeOrthant L`. -/
theorem range_val_nonnegativeOrthant (L : ℕ) :
    Set.range (Subtype.val : Kreps.ClassicDemandTheory.ConsumerDemand.NonnegativeOrthant L → Fin L →
      ℝ) =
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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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
theorem image_val_krepsBudgetSet {L : ℕ} (p :
  Kreps.ClassicDemandTheory.ConsumerDemand.PositivePrices L)
    (y : NNReal) :
    Subtype.val '' Kreps.ClassicDemandTheory.ConsumerDemand.BudgetSet p y = budgetSet p.val (y : ℝ)
      := by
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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Filter Topology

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Strict preference and indifference

Kreps I, §1.4, Propositions 1.9-1.10, pp. 9-10, and Problem 1.9, p. 26.
The two presentations of rational preference are equivalent: complete, transitive
weak preference, or asymmetric, negatively transitive strict preference.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Countable utility representation

Kreps I, §1.5, Propositions 1.11-1.12, pp. 10-12. Positive summable weights on a
countable separating subset give a utility representation. Conversely, rational
interval witnesses, together with attained minima above rational cutoffs, provide a
countable separating subset of any represented preference. This is the book's
countability argument with the gap case expressed without infimum notation.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Continuous preferences

Kreps I, Definition 1.13 and Proposition 1.14, pp. 13-14; Problem 1.11.
Continuity is expressed by openness of the strict graph. The metric characterization
uses exactly the common-radius condition in the definition. The contour results hold
on any topological space; the sequence equivalences require a sequential space.
-/

open Filter Topology

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Utility representation on the nonnegative orthant

Kreps I, Proposition 1.15, pp. 14-15. Connectedness supplies an intermediate
strict preference, and a countable dense subset supplies the separator required
by Proposition 1.12. This uses the alternative topological argument invited on p. 15.
The conclusion asserts a utility representation, without claiming its continuity.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Monotonicity and insatiability

Kreps I, Section 2.1, pp. 31-32: Definitions 2.1 and 2.3, Proposition 2.2,
and the positive implications in Problem 2.6. Coordinatewise strict increases
are kept distinct from a weak increase with at least one strict coordinate.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Lexicographic preferences have no real utility representation

Kreps I, Problem 1.10, p. 26. On the unit square these preferences are complete
and transitive. A putative representation would put disjoint nonempty utility
intervals above each first coordinate; selecting a rational inside each interval
would inject the uncountable unit interval into the rationals.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Continuous utility and intermediate indifference

Kreps I, the forward direction of Proposition 2.9, the compact-choice consequence
on p. 35, and Lemma 2.10, pp. 36, 38. The connected-image lemma proves the path
crossing result without assuming a continuous numerical representation. It is an
ingredient of that representation construction, not a use of the desired conclusion.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Countable dense ranks for the general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. The general proof here uses Cantor's
isomorphism theorem on the interior ranks of a countable dense subset. It handles
attained and unattained extrema without assuming monotonicity. Problem 2.14's
particular recursive assignment is a separate source-map obligation.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# A bounded utility from dense rational ranks

The construction supporting the general Proposition 2.9 assigns each bundle
the supremum of its lower rational ranks. Adding zero makes every cut nonempty;
the rational scale lies in (0,1), so all cuts are bounded, even at extreme ranks.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/GeneralContinuousRepresentation.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# The general continuous-representation theorem

Kreps I, Proposition 2.9, pp. 35-38. Countable dense ranks and their rational
completion give a continuous utility without any monotonicity assumption.
Open strict contours prove continuity at every bundle, including extreme ranks.
The proof works on any separable connected space and is specialized below to
every finite-dimensional nonnegative orthant, including dimension zero.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Every indifference class meets the diagonal

Kreps I, the diagonal construction in Steps 2-3, pp. 37-38. The book brackets
a bundle between the diagonal bundles formed from its minimum and maximum
coordinates. Lemma 2.10 supplies an indifferent diagonal bundle. Positive dimension
is explicit because those coordinate extrema require a nonempty set of goods.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# The diagonal continuous representation

Kreps I, Steps 3-5 of the construction on pp. 37-38. Each bundle has a unique
indifferent diagonal coordinate. That coordinate represents the preference and
is continuous. The continuity proof uses open strict contours and the exact
nonnegative range, including its zero endpoint. The extra monotonicity assumptions
remain explicit; this module does not claim the general converse of Proposition 2.9.
-/

namespace Kreps.ClassicDemandTheory.PreferenceProperties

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

end Kreps.ClassicDemandTheory.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UtilityRepresentation.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties Filter
  Topology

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
noncomputable def extendOrthant (v :
  Kreps.ClassicDemandTheory.PreferenceProperties.NonnegativeOrthant L → ℝ)
    (x : Fin L → ℝ) : ℝ := v ⟨x ⊔ 0, le_sup_right⟩

/-- On `ℝ^L_+` the extension agrees with the subtype utility. -/
theorem extendOrthant_apply (v : Kreps.ClassicDemandTheory.PreferenceProperties.NonnegativeOrthant L
  → ℝ)
    {x : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) : extendOrthant v x = v ⟨x, hx⟩ := by
  unfold extendOrthant
  congr
  exact sup_eq_left.mpr hx

/-- The extension of a continuous subtype utility is continuous on all of `ℝ^L`. -/
theorem extendOrthant_continuous {v :
  Kreps.ClassicDemandTheory.PreferenceProperties.NonnegativeOrthant L → ℝ}
    (hv : Continuous v) : Continuous (extendOrthant v) :=
  hv.comp ((continuous_pi fun l => (continuous_apply l).max continuous_const).subtype_mk _)

/-- A representation on Kreps's orthant subtype extends to a representation on `ℝ^L_+`. -/
theorem representsOn_extendOrthant {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    {v : Kreps.ClassicDemandTheory.PreferenceProperties.NonnegativeOrthant L → ℝ}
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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# The consumer's problem and its basic properties

Kreps I, Proposition 3.1 and Definition 3.2, pp. 52-54. Demand is the full set
of utility-maximizing budget-feasible bundles. Continuous utility guarantees
existence; quasi-concavity gives a convex solution set and strict quasi-concavity
gives uniqueness. Local insatiability implies exhaustion of the budget.
All results permit zero income; none assumes a maximizer as an existence premise.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Correspondences and parametric maxima

Kreps I, Appendix 4, pp. 471-477. The book's upper semicontinuity is the
sequential closed-graph condition. It must not be confused with open-set upper
hemicontinuity in the absence of a local compact bound. These general lemmas
provide the existence and limit steps used in the maximum theorem.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Continuity and local boundedness of the budget correspondence

Kreps I, the proof of Proposition 3.3, pp. 55-56. The graph is closed and nearby
budgets lie in a common compact coordinate box. For lower semicontinuity we use
the printed recovery formula `(y'/y) * (p · x)/(p' · x) * x`, with the zero
bundle handled separately. The formula supplies a continuous feasible selection
through every feasible bundle, including the zero-income case.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Marshallian demand and indirect utility

Kreps I, Definition 3.2 and Proposition 3.3, pp. 54-56. The budget correspondence
satisfies all hypotheses of the maximum theorem, so demand is nonempty, locally
bounded and upper semicontinuous, and indirect utility is continuous. The domain
includes zero income. On every subset where demand is singleton-valued its
selection is relatively continuous, which includes the book's open subsets.
-/

namespace Kreps.ClassicDemandTheory.ConsumerDemand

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

end Kreps.ClassicDemandTheory.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties Filter
  Topology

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
      Kreps.ClassicDemandTheory.ConsumerDemand.IndirectUtility (fun a :
        Kreps.ClassicDemandTheory.ConsumerDemand.NonnegativeOrthant L =>
        u a.1) ⟨p, hp⟩ (⟨w, hw⟩ : NNReal) := by
  unfold indirectUtility indirectUtilityOn Kreps.ClassicDemandTheory.ConsumerDemand.IndirectUtility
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
  have hu' : Continuous (fun a : Kreps.ClassicDemandTheory.ConsumerDemand.NonnegativeOrthant L => u
    a.1) := by
    have := (continuousOn_iff_continuous_domRestrict.mp hcont)
    exact this.comp (continuous_subtype_val.subtype_mk
      fun (a : Kreps.ClassicDemandTheory.ConsumerDemand.NonnegativeOrthant L) => fun l => a.2 l)
  have hK := (Kreps.ClassicDemandTheory.ConsumerDemand.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : pwDomainSet L → Kreps.ClassicDemandTheory.ConsumerDemand.PriceIncome L :=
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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties Filter
  Topology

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClassicalDemand/ExpContinuity.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpContinuity.lean
at commit 1d3b13b. Only namespace and import substitutions are applied.

# Continuity of the expenditure function

MWG, Proposition 3.E.2(iv), p. 59 (proof omitted in the book). The expenditure function
`e(p, ū)` of a continuous utility representing a locally nonsatiated `≿` on `ℝ^L_+` is jointly
continuous on `{(p, ū) : p ≫ 0, ū attainable}`.

The proof runs through the indirect utility function (Proposition 3.D.3(iv), proved in part A
with Berge's theorem): for `c ≥ 0`, `c < e(p, ū) ⟺ v(p, c) < ū`, and for `c > 0`,
`e(p, ū) < c ⟺ ū < v(p, c)` (`lt_expenditure_iff`, `expenditure_lt_iff`).
-/

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties
  Filter Topology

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Properties of indirect utility, including zero income

Kreps I, Proposition 11.4, pp. 269–270. Continuity and quasiconvexity include the
zero-income boundary. The large-income limit uses extended reals, so it includes
both bounded and unbounded utility without an extra boundedness assumption.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- Positive prices and nonnegative income, including the boundary of Proposition 11.4. -/
def NonnegativeIncomeDomain (k : ℕ) : Set ((Fin k → ℝ) × ℝ) :=
  {q | StrictlyPositive q.1 ∧ 0 ≤ q.2}

/-- The price-income domain with zero income included is convex. -/
theorem convex_nonnegativeIncomeDomain : Convex ℝ (NonnegativeIncomeDomain k) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change 0 < a * q.1 i + b * q'.1 i
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hq.1 i))
        (mul_nonneg hb (hq'.1 i).le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hq'.1 i
  · exact add_nonneg (mul_nonneg ha hq.2) (mul_nonneg hb hq'.2)

/-- **Proposition 11.4:** continuity extends to zero income in the relative topology. -/
theorem indirectUtility_continuousOn_nonnegative {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      (NonnegativeIncomeDomain k) := by
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.1) := by
    exact (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.2)
  have hK := (ConsumerDemand.consumer_maximum_theorem hu').2.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : NonnegativeIncomeDomain k → ConsumerDemand.PriceIncome k :=
    fun q => (⟨q.1.1, q.2.1⟩, Real.toNNReal q.1.2)
  have hφ : Continuous φ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_real_toNNReal.comp (continuous_snd.comp continuous_subtype_val))
  convert hK.comp hφ using 1
  funext q
  simp only [Set.domRestrict_apply, Function.comp_apply, φ]
  rw [indirectUtility_eq_kreps u q.1.1 q.2.1 q.1.2 q.2.2]
  congr
  exact (max_eq_left q.2.2).symm

/-- **Proposition 11.4:** quasiconvexity includes budgets with zero income. -/
theorem indirectUtility_quasiconvex_nonnegative {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    QuasiconvexOn ℝ (NonnegativeIncomeDomain k)
      (fun q => indirectUtility u q.1 q.2) := by
  intro t q hq q' hq' a b ha hb hab
  refine ⟨convex_nonnegativeIncomeDomain hq.1 hq'.1 ha hb hab, ?_⟩
  refine csSup_le ⟨u 0, 0, zero_mem_budgetSet _
    (add_nonneg (mul_nonneg ha hq.1.2) (mul_nonneg hb hq'.1.2)), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hspend : a * (q.1 ⬝ᵥ x) + b * (q'.1 ⬝ᵥ x) ≤ a * q.2 + b * q'.2 := by
    simpa only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      add_dotProduct, smul_dotProduct, smul_eq_mul] using hx.2
  by_cases h1 : q.1 ⬝ᵥ x ≤ q.2
  · exact (le_indirectUtility hu hq.1.1 ⟨hx.1, h1⟩).trans hq.2
  · have h2 : q'.1 ⬝ᵥ x ≤ q'.2 := by
      by_contra hn
      have h1' := lt_of_not_ge h1
      have h2' := lt_of_not_ge hn
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        simp only [zero_add] at hab
        subst hab
        linarith
    exact (le_indirectUtility hu hq'.1.1 ⟨hx.1, h2⟩).trans hq'.2

/-- Indirect utility is nondecreasing in nonnegative income, without nonsatiation. -/
theorem indirectUtility_monotone_income {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    indirectUtility u p y ≤ indirectUtility u p z := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
  rw [indirectUtility_eq_of_mem hx]
  exact le_indirectUtility hu hp ⟨hx.1.1, hx.1.2.trans hyz⟩

/-- **Proposition 11.4:** strictly positive income gives utility strictly above the origin. -/
theorem indirectUtility_eq_zero_iff {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p y = u 0 ↔ y = 0 := by
  constructor
  · intro he
    by_contra hn
    have h := proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp
      (le_refl 0) (lt_of_le_of_ne hy (Ne.symm hn))
    rw [exp_indirectUtility_zero_wealth u hp, he] at h
    exact (lt_irrefl _ h)
  · rintro rfl
    exact exp_indirectUtility_zero_wealth u hp

/-- **Proposition 11.4:** increasing every price strictly lowers utility at positive income. -/
theorem indirectUtility_strict_prices {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p q : Fin k → ℝ} (hp : StrictlyPositive p) (hpq : ∀ i, p i < q i)
    {y : ℝ} (hy : 0 < y) : indirectUtility u q y < indirectUtility u p y := by
  have hq : StrictlyPositive q := fun i => (hp i).trans (hpq i)
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hq hy.le
  have hxne : x ≠ 0 := by
    intro he
    have heq : indirectUtility u q y = u 0 := by rw [indirectUtility_eq_of_mem hx, he]
    exact hy.ne' ((indirectUtility_eq_zero_iff hu hl hq hy.le).mp heq)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
  have hxi : 0 < x i := lt_of_le_of_ne (hx.1.1 i) (Ne.symm hi)
  have hcost : p ⬝ᵥ x < q ⬝ᵥ x := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_right (hpq j).le (hx.1.1 j)
    · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hpq i) hxi⟩
  obtain ⟨z, hz, hbudget, hbetter⟩ := exists_better_affordable hl p hx.1.1
    (hcost.trans_le hx.1.2)
  rw [indirectUtility_eq_of_mem hx]
  exact (lt_of_not_ge hbetter.2).trans_le (le_indirectUtility hu hp ⟨hz, hbudget.le⟩)

/-- **Proposition 11.4:** income tending to infinity reaches the extended supremum of utility. -/
theorem indirectUtility_tendsto_sup {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    Tendsto (fun y : ℝ≥0 => (indirectUtility u p y : EReal)) atTop
      (𝓝 (sSup ((fun x => (u x : EReal)) '' nonnegOrthant k))) := by
  apply tendsto_atTop_isLUB
  · intro y z hyz
    exact EReal.coe_le_coe_iff.mpr (indirectUtility_monotone_income hu hp y.2 hyz)
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp y.2
      change (indirectUtility u p y : EReal) ≤ _
      have hv : indirectUtility u p (y : ℝ) = u x := indirectUtility_eq_of_mem hx
      exact (EReal.coe_le_coe_iff.mpr hv.le).trans (le_sSup ⟨x, hx.1.1, rfl⟩)
    · intro z hz
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      have hc : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)
      exact (EReal.coe_le_coe_iff.mpr (le_indirectUtility hu hp ⟨hx, le_rfl⟩)).trans
        (hz ⟨(⟨p ⬝ᵥ x, hc⟩ : ℝ≥0), rfl⟩)

/-- **Proposition 11.4:** the complete properties of indirect utility, including the
zero-income boundary and the possibly infinite large-income limit. -/
theorem proposition_11_4 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      (NonnegativeIncomeDomain k) ∧
    QuasiconvexOn ℝ (NonnegativeIncomeDomain k) (fun q => indirectUtility u q.1 q.2) ∧
    (∀ p, StrictlyPositive p → StrictMonoOn (indirectUtility u p) (Set.Ici 0)) ∧
    (∀ p q, StrictlyPositive p → StrictlyPositive q → p ≤ q → ∀ y, 0 ≤ y →
      indirectUtility u q y ≤ indirectUtility u p y) ∧
    (∀ p q, StrictlyPositive p → (∀ i, p i < q i) → ∀ y, 0 < y →
      indirectUtility u q y < indirectUtility u p y) ∧
    (∀ p y a, 0 < a → indirectUtility u (a • p) (a * y) = indirectUtility u p y) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y → (indirectUtility u p y = u 0 ↔ y = 0)) ∧
    (∀ p, StrictlyPositive p →
      Tendsto (fun y : ℝ≥0 => (indirectUtility u p y : EReal)) atTop
        (𝓝 (sSup ((fun x => (u x : EReal)) '' nonnegOrthant k)))) := by
  refine ⟨indirectUtility_continuousOn_nonnegative hu, indirectUtility_quasiconvex_nonnegative hu,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy z _ hyz
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hy hyz
  · intro p q hp hq hpq y hy
    exact proposition_3_D_3_ii_prices hu hp hq hpq hy
  · intro p q hp hpq y hy
    exact indirectUtility_strict_prices hu hl hp hpq hy
  · intro p y a ha
    exact proposition_3_D_3_i u p y ha
  · intro p hp y hy
    exact indirectUtility_eq_zero_iff hu hl hp hy
  · intro p hp
    exact indirectUtility_tendsto_sup hu hp

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Basic.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Expenditure minimization from primitive utility assumptions

Kreps I, Sections 10.1–10.4, pp. 233–239. Utilities are defined on the ambient commodity
space and all economic hypotheses restrict them to the nonnegative orthant. The lower
endpoint `v = u 0` is included. An admissible target has a strictly better attainable
utility level, expressing `v < sup u` without assuming that utility is bounded above.
Supporting optimization proofs are attributed local copies of the MWG development.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Assumption 10.1:** every consumption bundle has a strictly preferred alternative. -/
def GloballyInsatiable (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∃ y ∈ nonnegOrthant k, u x < u y

/-- The target interval of p. 235, including its lower endpoint and excluding its supremum. -/
def AdmissibleTarget (u : (Fin k → ℝ) → ℝ) (v : ℝ) : Prop :=
  u 0 ≤ v ∧ ∃ x ∈ nonnegOrthant k, v < u x

/-- The Hicksian demand correspondence is the complete set of expenditure minimizers. -/
abbrev HicksianDemand := @ClassicalDemand.hicksianDemand

/-- The expenditure function is the infimum of expenditure on the upper contour set. -/
noncomputable abbrev ExpenditureFunction := @ClassicalDemand.expenditure

/-- **Proposition 10.2(a):** scaling all positive prices preserves all minimizers. -/
theorem proposition_10_2a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ)
    {a : ℝ} (ha : 0 < a) : HicksianDemand u (a • p) v = HicksianDemand u p v :=
  proposition_3_E_3_i u p v ha

/-- **Proposition 10.2(b):** continuous utility and an admissible target ensure attainment. -/
theorem proposition_10_2b {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v) : (HicksianDemand u p v).Nonempty := by
  obtain ⟨x, hx, hvx⟩ := hv.2
  exact exercise_3_E_3 hu hp ⟨x, hx, hvx.le⟩

/-- **Proposition 10.2(c):** quasiconcavity gives a convex set of minimizing bundles. -/
theorem proposition_10_2c_convex {u : (Fin k → ℝ) → ℝ}
    (hu : QuasiconcaveOn ℝ (nonnegOrthant k) u) (p : Fin k → ℝ) (v : ℝ) :
    Convex ℝ (HicksianDemand u p v) := exercise_3_E_4_convex hu p v

/-- **Proposition 10.2(c):** strict quasiconcavity gives a unique, attained solution. -/
theorem proposition_10_2c_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : AdmissibleTarget u v) :
    ∃! x, x ∈ HicksianDemand u p v := by
  obtain ⟨x, hx⟩ := proposition_10_2b hu hp hv
  exact ⟨x, hx, fun y hy => exercise_3_E_4_unique hu hq hp v hy hx⟩

/-- **Proposition 10.2(d):** every minimizer gives exactly the target utility. -/
theorem proposition_10_2d {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : u 0 ≤ v) {x : Fin k → ℝ} (hx : x ∈ HicksianDemand u p v) :
    u x = v := proposition_3_E_3_ii hu hp hv hx

/-- Below or at zero-bundle utility, zero is the unique expenditure minimizer (p. 235). -/
theorem hicksianDemand_below_zero {u : (Fin k → ℝ) → ℝ} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : v ≤ u 0) : HicksianDemand u p v = {0} := by
  ext x
  constructor
  · intro hx
    have hle := hx.2 0 ⟨fun _ => le_rfl, hv⟩
    rw [dotProduct_zero] at hle
    by_contra hne
    exact (not_lt_of_ge hle) (exp_dotProduct_pos hp hx.1.1 hne)
  · rintro rfl
    refine ⟨⟨fun _ => le_rfl, hv⟩, fun y hy => ?_⟩
    rw [dotProduct_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hy.1 i)

/-- **Proposition 10.4(a):** expenditure is homogeneous of degree one in prices. -/
theorem proposition_10_4a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ)
    {a : ℝ} (ha : 0 < a) : ExpenditureFunction u (a • p) v = a * ExpenditureFunction u p v :=
  proposition_3_E_2_i u p v ha

/-- **Proposition 10.4(b):** at zero-bundle utility, minimum expenditure is zero. -/
theorem proposition_10_4b_zero (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : ExpenditureFunction u p (u 0) = 0 := by
  have hx : (0 : Fin k → ℝ) ∈ HicksianDemand u p (u 0) := by
    rw [hicksianDemand_below_zero hp le_rfl]
    exact Set.mem_singleton 0
  simpa using expenditure_eq_of_mem hx

/-- **Proposition 10.4(b):** a strictly higher attainable target costs strictly more than zero. -/
theorem proposition_10_4b_pos {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v) (hv0 : u 0 < v) :
    0 < ExpenditureFunction u p v := by
  obtain ⟨x, hx⟩ := proposition_10_2b hu hp hv
  change 0 < expenditure u p v
  rw [expenditure_eq_of_mem hx]
  apply exp_dotProduct_pos hp hx.1.1
  intro heq
  subst x
  exact (not_le_of_gt hv0) hx.1.2

/-- **Proposition 10.4(c):** strict increase in target utility, including the lower endpoint. -/
theorem proposition_10_4c_utility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v w : ℝ} (hv : u 0 ≤ v) (hw : AdmissibleTarget u w) (hvw : v < w) :
    ExpenditureFunction u p v < ExpenditureFunction u p w := by
  rcases hv.eq_or_lt with heq | hlt
  · rw [← heq, proposition_10_4b_zero u hp]
    exact proposition_10_4b_pos hu hp hw (hv.trans_lt hvw)
  · obtain ⟨x, hx, hwx⟩ := hw.2
    exact proposition_3_E_2_ii_utility hu hp hlt hvw ⟨x, hx, hwx.le⟩

/-- **Proposition 10.4(c):** increasing prices weakly increases expenditure. -/
theorem proposition_10_4c_prices (u : (Fin k → ℝ) → ℝ) {p q : Fin k → ℝ}
    (hp : StrictlyPositive p) (hpq : p ≤ q) (v : ℝ) :
    ExpenditureFunction u p v ≤ ExpenditureFunction u q v :=
  proposition_3_E_2_ii_prices u hp hpq v

/-- **Proposition 10.4(d):** expenditure is concave in strictly positive prices. -/
theorem proposition_10_4d (u : (Fin k → ℝ) → ℝ) (v : ℝ) :
    ConcaveOn ℝ {p : Fin k → ℝ | StrictlyPositive p}
      (fun p => ExpenditureFunction u p v) := proposition_3_E_2_iii u v

/-- **Proposition 10.5(a,b):** a minimizing bundle defines a supporting linear upper bound. -/
theorem proposition_10_5_support {u : (Fin k → ℝ) → ℝ} {p : Fin k → ℝ} {v : ℝ}
    {x : Fin k → ℝ} (hx : x ∈ HicksianDemand u p v) :
    ExpenditureFunction u p v = p ⬝ᵥ x ∧
      ∀ q, StrictlyPositive q → ExpenditureFunction u q v ≤ q ⬝ᵥ x :=
  ⟨expenditure_eq_of_mem hx, fun _ hq => (expenditure_le_linear hx hq).1⟩

/-- **Proposition 10.4(e):** globally insatiable utility requires unbounded expenditure. -/
theorem proposition_10_4e {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hg : GloballyInsatiable u)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (K : ℝ) :
    ∃ v, AdmissibleTarget u v ∧ K < ExpenditureFunction u p v := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp (le_max_right K 0)
  obtain ⟨y, hy, hxy⟩ := hg x hx.1.1
  obtain ⟨z, hz, hyz⟩ := hg y hy
  have hzero := hx.2 0 (zero_mem_budgetSet p (le_max_right K 0))
  have hv : AdmissibleTarget u (u y) := ⟨hzero.trans hxy.le, z, hz, hyz⟩
  refine ⟨u y, hv, ?_⟩
  obtain ⟨w, hw⟩ := proposition_10_2b hu hp hv
  change K < expenditure u p (u y)
  rw [expenditure_eq_of_mem hw]
  by_contra hn
  have hb : w ∈ budgetSet p (max K 0) :=
    ⟨hw.1.1, (le_of_not_gt hn).trans (le_max_left K 0)⟩
  exact (not_le_of_gt hxy) (hw.1.2.trans (hx.2 w hb))

/-- **Proposition 10.3(b), value-function part:** continuity jointly in prices and utility. -/
theorem proposition_10_3b_value {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    ContinuousOn (fun z : (Fin k → ℝ) × ℝ => ExpenditureFunction u z.1 z.2)
      {z | StrictlyPositive z.1 ∧ AdmissibleTarget u z.2} := by
  apply (proposition_3_E_2_iv (representsOn_utilityPref _ u) hu hl).mono
  intro z hz
  obtain ⟨x, hx, hvx⟩ := hz.2.2
  exact ⟨hz.1, x, hx, hvx.le⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ComprehensiveHull.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Comprehensive convex hulls

Kreps I, Definition 10.7 and Propositions 10.8 and 10.10, pp. 240–242.
The hull consists of vectors above a convex combination of the original set.
This definition works in the whole commodity space. Nonnegativity is required
separately where the book uses it, in particular in the later closedness result.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Definition 10.7:** upward closure of the convex hull of a set. -/
def ComprehensiveConvexHull (X : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ y ∈ convexHull ℝ X, y ≤ x}

/-- Every original point belongs to its comprehensive convex hull. -/
theorem subset_comprehensiveConvexHull (X : Set (Fin k → ℝ)) :
    X ⊆ ComprehensiveConvexHull X := fun x hx =>
  ⟨x, subset_convexHull ℝ X hx, le_rfl⟩

/-- The comprehensive convex hull is comprehensive upward. -/
theorem comprehensiveConvexHull_upward {X : Set (Fin k → ℝ)} {x y : Fin k → ℝ}
    (hx : x ∈ ComprehensiveConvexHull X) (hxy : x ≤ y) :
    y ∈ ComprehensiveConvexHull X := by
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.trans hxy⟩

/-- The comprehensive convex hull is convex. -/
theorem comprehensiveConvexHull_convex (X : Set (Fin k → ℝ)) :
    Convex ℝ (ComprehensiveConvexHull X) := by
  rintro x ⟨x', hx', hxx⟩ y ⟨y', hy', hyy⟩ a b ha hb hab
  refine ⟨a • x' + b • y', (convex_convexHull ℝ X) hx' hy' ha hb hab, ?_⟩
  intro i
  exact add_le_add (mul_le_mul_of_nonneg_left (hxx i) ha)
    (mul_le_mul_of_nonneg_left (hyy i) hb)

/-- **Definition 10.7:** this hull is contained in every convex comprehensive superset. -/
theorem comprehensiveConvexHull_minimal {X Y : Set (Fin k → ℝ)} (hXY : X ⊆ Y)
    (hY : Convex ℝ Y) (hup : ∀ x ∈ Y, ∀ y, x ≤ y → y ∈ Y) :
    ComprehensiveConvexHull X ⊆ Y := by
  rintro x ⟨y, hy, hyx⟩
  exact hup y (convexHull_min hXY hY hy) x hyx

/-- A set equals its comprehensive convex hull precisely when convex and comprehensive. -/
theorem comprehensiveConvexHull_eq_iff (X : Set (Fin k → ℝ)) :
    ComprehensiveConvexHull X = X ↔
      Convex ℝ X ∧ ∀ x ∈ X, ∀ y, x ≤ y → y ∈ X := by
  constructor
  · intro h
    refine ⟨h ▸ comprehensiveConvexHull_convex X, ?_⟩
    intro x hx y hxy
    rw [← h] at hx ⊢
    exact comprehensiveConvexHull_upward hx hxy
  · rintro ⟨hc, hup⟩
    exact Set.Subset.antisymm (comprehensiveConvexHull_minimal Set.Subset.rfl hc hup)
      (subset_comprehensiveConvexHull X)

/-- **Proposition 10.8:** finite convex combinations followed by an upward increase. -/
theorem proposition_10_8 {X : Set (Fin k → ℝ)} {x : Fin k → ℝ} :
    x ∈ ComprehensiveConvexHull X ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → (Fin k → ℝ)),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ X) ∧ (∑ i, w i • z i) ≤ x := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ι, fi, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    exact ⟨ι, fi, w, z, hw, hsum, hz, hyx⟩
  · rintro ⟨ι, fi, w, z, hw, hsum, hz, hle⟩
    exact ⟨_, mem_convexHull_of_exists_fintype w z hw hsum hz rfl, hle⟩

/-- **Proposition 10.10:** monotone quasiconcave utility has exactly comprehensive convex
upper contour sets, with no continuity assumption. -/
theorem proposition_10_10 (u : (Fin k → ℝ) → ℝ) :
    (QuasiconcaveOn ℝ (nonnegOrthant k) u ∧ MonotoneOn u (nonnegOrthant k)) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet u v := by
  constructor
  · rintro ⟨hq, hm⟩ v
    apply (comprehensiveConvexHull_eq_iff _).mpr
    refine ⟨hq v, ?_⟩
    intro x hx y hxy
    have hy : y ∈ nonnegOrthant k := fun i => (hx.1 i).trans (hxy i)
    exact ⟨hy, hx.2.trans (hm hx.1 hy hxy)⟩
  · intro h
    refine ⟨fun v => ((comprehensiveConvexHull_eq_iff _).mp (h v)).1, ?_⟩
    intro x hx y _ hxy
    exact (((comprehensiveConvexHull_eq_iff _).mp (h (u x))).2 x ⟨hx, le_rfl⟩ y hxy).2

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CostSupport.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Compact minimization and nonconvex Shephard differentiation

Selected proofs copied from MWGProduction/Cost.lean at repository commit 1d3b13b.
Only imports, namespace and documentation are adapted. These prove the general
optimization facts needed in Kreps I, Propositions 10.5–10.6 and 10.14.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {n : ℕ}

/-- Adapted supporting result from MWG Production, dot_nonneg_of_nonneg. -/
theorem dot_nonneg_of_nonneg {w z : Fin n → ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ w ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)

/-- Adapted supporting result from MWG Production, bddBelow_of_subset_nonneg. -/
theorem bddBelow_of_subset_nonneg {V : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z})
    {w : Fin n → ℝ} (hw : 0 ≤ w) : BddBelow ((fun z => w ⬝ᵥ z) '' V) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact dot_nonneg_of_nonneg hw (hV hz)⟩

/-- Adapted supporting result from MWG Production, vcost_mono. -/
theorem vcost_mono {V V' : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z}) (hsub : V' ⊆ V)
    (hne : V'.Nonempty) {w : Fin n → ℝ} (hw : 0 ≤ w) : supportFn V w ≤ supportFn V' w :=
  csInf_le_csInf (bddBelow_of_subset_nonneg hV hw) (hne.image _) (Set.image_mono hsub)

/-- Adapted supporting result from MWG Production, vcost_iii. -/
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

/-- Adapted supporting result from MWG Production, supportFn_hasFDerivAt_of_compact. -/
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

/-- Adapted supporting result from MWG Production, vcost_shephard. -/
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

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Recovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Expenditure equivalence and recovery of regular utility

Kreps I, Sections 10.5–10.6, pp. 242–248. Comprehensive convexification preserves
expenditure. For continuous, nondecreasing, quasiconcave utility, the full family
of expenditures recovers every upper contour and the utility itself. Extended-real
expenditure records infeasible targets as infinity, including targets above a bounded
utility's supremum. The general construction from nonconvex utility is completed
in `HullUtility` and `UtilityRecovery`.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Comprehensive convexification preserves the nonnegative consumption domain. -/
theorem comprehensiveConvexHull_nonnegative {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) : ComprehensiveConvexHull X ⊆ nonnegOrthant k := by
  rintro x ⟨y, hy, hyx⟩
  have hy0 := convexHull_min hX (convex_nonnegOrthant k) hy
  exact fun i => (hy0 i).trans (hyx i)

/-- The first direction of Proposition 10.11: taking the comprehensive convex hull
preserves expenditure on a nonempty nonnegative set. -/
theorem comprehensiveConvexHull_expenditure {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) (hne : X.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : supportFn (ComprehensiveConvexHull X) p = supportFn X p := by
  have hbounded := bddBelow_of_subset_nonneg hX (fun i => (hp i).le)
  have hboundedHull := bddBelow_of_subset_nonneg (comprehensiveConvexHull_nonnegative hX)
    (fun i => (hp i).le)
  apply le_antisymm
  · exact csInf_le_csInf hboundedHull (hne.image _) (Set.image_mono
      (subset_comprehensiveConvexHull X))
  · apply le_supportFn (hne.mono (subset_comprehensiveConvexHull X))
    rintro x ⟨y, hy, hyx⟩
    have hhalf : X ⊆ halfSpace p (supportFn X p) := fun z hz => supportFn_le hbounded hz
    have hlow : supportFn X p ≤ p ⬝ᵥ y :=
      convexHull_min hhalf (convex_halfSpace p _) hy
    exact hlow.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyx i) (hp i).le)

/-- Extended-real expenditure handles empty upper contours by returning infinity. -/
noncomputable def ExtendedExpenditure (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ) :
    EReal := supportFnE (empConstraintSet u v) p

/-- Comprehensive convexification preserves extended expenditure, including empty sets. -/
theorem comprehensiveConvexHull_extendedExpenditure {X : Set (Fin k → ℝ)}
    (hX : X ⊆ nonnegOrthant k) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    supportFnE (ComprehensiveConvexHull X) p = supportFnE X p := by
  rcases X.eq_empty_or_nonempty with h | hne
  · rw [h]
    simp [ComprehensiveConvexHull, supportFnE]
  · rw [supportFnE_eq_coe (hne.mono (subset_comprehensiveConvexHull X))
      (bddBelow_of_subset_nonneg (comprehensiveConvexHull_nonnegative hX) (fun i => (hp i).le)),
      supportFnE_eq_coe hne (bddBelow_of_subset_nonneg hX (fun i => (hp i).le)),
      comprehensiveConvexHull_expenditure hX hne hp]

/-- **Proposition 10.11, forward direction:** equality of comprehensive convex contours
gives equality of expenditure at every strictly positive price, without continuity. -/
theorem proposition_10_11_forward {u w : (Fin k → ℝ) → ℝ} {v : ℝ}
    (h : ComprehensiveConvexHull (empConstraintSet u v) =
      ComprehensiveConvexHull (empConstraintSet w v)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : ExtendedExpenditure u p v = ExtendedExpenditure w p v := by
  unfold ExtendedExpenditure
  rw [← comprehensiveConvexHull_extendedExpenditure (X := empConstraintSet u v)
      (fun _ hx => hx.1) hp,
      ← comprehensiveConvexHull_extendedExpenditure (X := empConstraintSet w v)
      (fun _ hx => hx.1) hp, h]

/-- **Equation (10.3)** for a continuous, monotone, quasiconcave utility itself.
This applies to the recovered utility once its construction in 10.13 has been established. -/
theorem regular_utility_contour_recovery {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (v : ℝ) (x : Fin k → ℝ) :
    x ∈ empConstraintSet u v ↔
      ∀ p, StrictlyPositive p → ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  apply vcost_iii (isClosed_empConstraintSet hu v) (hq v)
  · intro y hy z hyz
    have hz : z ∈ nonnegOrthant k := fun i => (hy.1 i).trans (hyz i)
    exact ⟨hz, hy.2.trans (hm hy.1 hz hyz)⟩
  · exact fun _ hx => hx.1

/-- **Equation (10.4)** recovers a regular utility as an attained maximum over target levels. -/
theorem regular_utility_recovered_maximum {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p →
      ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} (u x) := by
  refine ⟨(regular_utility_contour_recovery hu hq hm (u x) x).mp ⟨hx, le_rfl⟩, ?_⟩
  intro v hv
  exact ((regular_utility_contour_recovery hu hq hm v x).mpr hv).2

/-- Continuous monotone quasiconcave utilities with the same expenditures agree on every
consumption bundle (the uniqueness conclusion discussed on p. 244). -/
theorem regular_utility_unique {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hqu : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hqw : QuasiconcaveOn ℝ (nonnegOrthant k) w)
    (hmu : MonotoneOn u (nonnegOrthant k)) (hmw : MonotoneOn w (nonnegOrthant k))
    (he : ∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = w x := by
  have hux := (regular_utility_recovered_maximum hu hqu hmu hx).1
  have hwx := (regular_utility_recovered_maximum hw hqw hmw hx).1
  apply le_antisymm
  · apply (regular_utility_recovered_maximum hw hqw hmw hx).2
    intro p hp
    rw [← he p hp]
    exact hux p hp
  · apply (regular_utility_recovered_maximum hu hqu hmu hx).2
    intro p hp
    rw [he p hp]
    exact hwx p hp

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/HullUtility.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# The utility induced by comprehensive convexification

Kreps I, Proposition 10.13, pp. 245–247. Carathéodory's dimension bound puts at least
one original bundle in a compact box. This proves finiteness of the numerical
construction. Further results prove monotonicity, quasiconcavity and lower
semicontinuity, including boundary bundles. Supremum attainment, upper
semicontinuity and the exact upper-contour identity are separate remaining obligations.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

variable {k : ℕ}

/-- A hull witness contains an original bundle bounded by dimension plus one times the target. -/
theorem comprehensiveConvexHull_bounded_witness {X : Set (Fin k → ℝ)}
    (hX : ∀ z ∈ X, 0 ≤ z) {x : Fin k → ℝ} (hx : x ∈ ComprehensiveConvexHull X) :
    ∃ z ∈ X, z ≤ (k + 1 : ℝ) • x := by
  classical
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hc : Fintype.card ι ≤ k + 1 := by
    have hc := hai.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    simpa using hc
  have hne : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hw1
  let := hne
  have hi : ∃ i, 1 ≤ (k + 1 : ℝ) * w i := by
    by_contra h
    push Not at h
    have hs := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun i _ => h i)
    simp only [← Finset.mul_sum, hw1, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    have hc' : (Fintype.card ι : ℝ) ≤ k + 1 := by exact_mod_cast hc
    linarith
  obtain ⟨i, hi⟩ := hi
  refine ⟨z i, hz ⟨i, rfl⟩, fun j => ?_⟩
  have hz0 := hX (z i) (hz ⟨i, rfl⟩) j
  have hterm : w i * z i j ≤ y j := by
    have hs := Finset.single_le_sum (f := fun t => w t * z t j)
      (fun t _ => mul_nonneg (hw t).le (hX (z t) (hz ⟨t, rfl⟩) j))
      (Finset.mem_univ i)
    have he := congrFun hwz j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rwa [he] at hs
  change z i j ≤ (k + 1 : ℝ) * x j
  have hmul := mul_le_mul_of_nonneg_left (hterm.trans (hyx j))
    (show (0 : ℝ) ≤ k + 1 by positivity)
  have hlo := mul_le_mul_of_nonneg_right hi hz0
  nlinarith

open ClassicalDemand ConsumerChoice

/-- Targets attainable by a comprehensive convex mixture below the reference bundle. -/
def HullUtilityValues (u : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : Set ℝ :=
  {v | x ∈ ComprehensiveConvexHull (empConstraintSet u v)}

/-- The original utility level is always one of the hull's attainable values. -/
theorem hullUtilityValues_nonempty (u : (Fin k → ℝ) → ℝ) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : (HullUtilityValues u x).Nonempty :=
  ⟨u x, subset_comprehensiveConvexHull _ ⟨hx, le_rfl⟩⟩

/-- **Proposition 10.13, finiteness:** continuity bounds hull utility by a compact-box maximum.
No global or local insatiability assumption is needed. -/
theorem hullUtilityValues_bddAbove {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : BddAbove (HullUtilityValues u x) := by
  let K := Set.Icc (0 : Fin k → ℝ) ((k + 1 : ℝ) • x)
  have hK0 : (0 : Fin k → ℝ) ∈ K :=
    ⟨le_rfl, fun i => mul_nonneg (by positivity) (hx i)⟩
  have hK : IsCompact K := isCompact_Icc
  have hsub : K ⊆ nonnegOrthant k := fun _ hz => hz.1
  obtain ⟨z, _, hm⟩ := hK.exists_isMaxOn ⟨0, hK0⟩ (hu.mono hsub)
  refine ⟨u z, ?_⟩
  intro v hv
  obtain ⟨w, hw, hbound⟩ := comprehensiveConvexHull_bounded_witness
    (fun _ hz => hz.1) hv
  exact hw.2.trans (hm ⟨hw.1, hbound⟩)

/-- The numerical hull utility in equation (10.1). -/
noncomputable def HullUtility (u : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  sSup (HullUtilityValues u x)

/-- The hull construction weakly increases utility. -/
theorem utility_le_hullUtility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : u x ≤ HullUtility u x :=
  le_csSup (hullUtilityValues_bddAbove hu hx)
    (subset_comprehensiveConvexHull _ ⟨hx, le_rfl⟩)

/-- Hull utility is nondecreasing on the orthant. -/
theorem hullUtility_monotone {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : MonotoneOn (HullUtility u) (nonnegOrthant k) := by
  intro x hx y hy hxy
  apply csSup_le (hullUtilityValues_nonempty u hx)
  intro v hv
  exact le_csSup (hullUtilityValues_bddAbove hu hy) (comprehensiveConvexHull_upward hv hxy)

/-- Comprehensive convexification respects inclusion. -/
theorem comprehensiveConvexHull_mono {X Y : Set (Fin k → ℝ)} (hXY : X ⊆ Y) :
    ComprehensiveConvexHull X ⊆ ComprehensiveConvexHull Y := by
  rintro x ⟨z, hz, hzx⟩
  exact ⟨z, convexHull_mono hXY hz, hzx⟩

/-- **Proposition 10.13, shape:** the finite hull utility is quasiconcave. -/
theorem hullUtility_quasiconcave {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) := by
  intro v x hx y hy a b ha hb hab
  have hz := convex_nonnegOrthant k hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hrv
  obtain ⟨vx, hvx, hrvx⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u hx.1)
    (hrv.trans_le hx.2)
  obtain ⟨vy, hvy, hrvy⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u hy.1)
    (hrv.trans_le hy.2)
  have hxr : x ∈ ComprehensiveConvexHull (empConstraintSet u r) :=
    comprehensiveConvexHull_mono (X := empConstraintSet u vx) (Y := empConstraintSet u r)
      (fun _ hz => ⟨hz.1, hrvx.le.trans hz.2⟩) hvx
  have hyr : y ∈ ComprehensiveConvexHull (empConstraintSet u r) :=
    comprehensiveConvexHull_mono (X := empConstraintSet u vy) (Y := empConstraintSet u r)
      (fun _ hz => ⟨hz.1, hrvy.le.trans hz.2⟩) hvy
  exact le_csSup (hullUtilityValues_bddAbove hu hz)
    (comprehensiveConvexHull_convex _ hxr hyr ha hb hab)

open Filter Topology

/-- A finite family of strict utility improvements survives a common small contraction. -/
theorem finite_scale_down {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {ι : Type*} [Finite ι]
    (z : ι → Fin k → ℝ) (hz : ∀ i, z i ∈ nonnegOrthant k) {r : ℝ}
    (hr : ∀ i, r < u (z i)) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i, r < u (a • z i) := by
  have hlim : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ i, r < u (a • z i) := by
    rw [eventually_all]
    intro i
    have hpath : Tendsto (fun a : ℝ => a • z i) (𝓝[<] 1) (𝓝[nonnegOrthant k] z i) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun a : ℝ => a • z i) (𝓝 1) (𝓝 ((1 : ℝ) • z i)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha j
        exact mul_nonneg ha.1.le (hz i j)
    exact ((hu (z i) (hz i)).tendsto.comp hpath).eventually (lt_mem_nhds (hr i))
  have hI : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hau⟩ := (hI.and hlim).exists
  exact ⟨a, ha.1, ha.2, hau⟩

/-- **Proposition 10.13, lower continuity:** hull utility is lower semicontinuous,
including points on the boundary of the nonnegative orthant. -/
theorem hullUtility_lowerSemicontinuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    LowerSemicontinuous (fun x : nonnegOrthant k => HullUtility u x.val) := by
  intro x r hr
  obtain ⟨v, hv, hrv⟩ := exists_lt_of_lt_csSup (hullUtilityValues_nonempty u x.property) hr
  obtain ⟨q, hrq, hqv⟩ := exists_between hrv
  obtain ⟨ι, _, w, z, hw, hw1, hz, hzx⟩ := proposition_10_8.mp hv
  obtain ⟨a, ha0, ha1, hau⟩ := finite_scale_down hu z (fun i => (hz i).1)
    (fun i => hqv.trans_le (hz i).2)
  have hnear : ∀ᶠ y : nonnegOrthant k in 𝓝 x, a • x.val ≤ y.val := by
    have hc : ∀ i, Continuous (fun y : nonnegOrthant k => y.val i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    change ∀ᶠ y : nonnegOrthant k in 𝓝 x, ∀ i, a * x.val i ≤ y.val i
    rw [eventually_all]
    intro i
    by_cases hz : x.val i = 0
    · exact Eventually.of_forall fun y => by simpa [hz] using y.property i
    · have hxi : 0 < x.val i := lt_of_le_of_ne (x.property i) (Ne.symm hz)
      have hax : a * x.val i < x.val i := by nlinarith
      exact ((hc i).continuousAt.eventually (eventually_gt_nhds hax)).mono fun _ h => h.le
  filter_upwards [hnear] with y hy
  apply hrq.trans_le
  apply le_csSup (hullUtilityValues_bddAbove hu y.property)
  apply proposition_10_8.mpr
  refine ⟨ι, inferInstance, w, fun i => a • z i, hw, hw1, ?_, ?_⟩
  · intro i
    exact ⟨fun j => mul_nonneg ha0.le ((hz i).1 j), (hau i).le⟩
  · have he : (∑ i, w i • (a • z i)) = a • (∑ i, w i • z i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm _ _ _
    rw [he]
    exact fun j => (mul_le_mul_of_nonneg_left (hzx j) ha0.le).trans (hy j)

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClosedHull.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Closed comprehensive convex hulls and expenditure equivalence

Kreps I, Proposition 10.9 and Propositions 10.11–10.12, pp. 241–244.
Carathéodory embeds every convex mixture into a fixed family of dimension plus one.
Weights and weighted bundles have compact bounds. A closed perspective treats vanishing
weights correctly, yielding closedness and a parameterized closed-graph theorem.
Positive-price separation then recovers each hull, including empty sets via extended costs.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open Filter Topology
variable {k : ℕ}

/-- The closed perspective permits nonnegative residual vectors at zero weight. -/
def HullPerspective (X : Set (Fin k → ℝ)) : Set (ℝ × (Fin k → ℝ)) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 ≠ 0 → q.1⁻¹ • q.2 ∈ X)}

/-- Closedness of the perspective includes limits where the mixing weight vanishes. -/
theorem hullPerspective_closed {X : Set (Fin k → ℝ)} (hX : IsClosed X) :
    IsClosed (HullPerspective X) := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have ha := continuous_fst.tendsto q₀ |>.comp ht
  have hv := continuous_snd.tendsto q₀ |>.comp ht
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ha
      (Eventually.of_forall fun n => (hq n).1),
    le_of_tendsto_of_tendsto tendsto_const_nhds hv
      (Eventually.of_forall fun n => (hq n).2.1), ?_⟩
  intro hn
  have hn' : ∀ᶠ n in atTop, (q n).1 ≠ 0 :=
    ha.eventually (eventually_ne_nhds hn)
  apply hX.mem_of_tendsto (ha.inv₀ hn |>.smul hv)
  exact hn'.mono fun n h => (hq n).2.2 h

/-- Carathéodory embeds every hull witness into a fixed family of dimension plus one terms. -/
theorem comprehensiveConvexHull_fixed_perspective {X : Set (Fin k → ℝ)}
    (hX : ∀ z ∈ X, 0 ≤ z) {x : Fin k → ℝ} (hx : x ∈ ComprehensiveConvexHull X) :
    ∃ (a : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin k → ℝ),
      (∀ i, (a i, v i) ∈ HullPerspective X) ∧ ∑ i, a i = 1 ∧ ∑ i, v i ≤ x := by
  classical
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hc : Fintype.card ι ≤ Fintype.card (Fin (k + 1)) := by
    have hc := hai.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let a : Fin (k + 1) → ℝ := fun j => ∑ i, if e i = j then w i else 0
  let v : Fin (k + 1) → Fin k → ℝ := fun j => ∑ i, if e i = j then w i • z i else 0
  have ha (i : ι) : a (e i) = w i := by simp [a, e.injective.eq_iff]
  have hv (i : ι) : v (e i) = w i • z i := by simp [v, e.injective.eq_iff]
  refine ⟨a, v, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ha, hv]
      refine ⟨(hw i).le, fun l => mul_nonneg (hw i).le (hX (z i) (hz ⟨i, rfl⟩) l), ?_⟩
      intro hi
      simpa [smul_smul, hi] using hz ⟨i, rfl⟩
    · have hnot : ∀ i, e i ≠ j := by simpa using hj
      have ha0 : a j = 0 := by simp [a, hnot]
      have hv0 : v j = 0 := by simp [v, hnot]
      simp only [HullPerspective, Set.mem_ofPred_eq, ha0, hv0, le_refl, ne_eq, not_true_eq_false,
        false_implies, and_self]
  · dsimp [a]
    rw [Finset.sum_comm]
    simpa using hw1
  · dsimp [v]
    rw [Finset.sum_comm]
    simpa [hwz] using hyx

/-- Conversely, zero-weight residuals only add a comprehensive upward displacement. -/
theorem comprehensiveConvexHull_of_fixed_perspective {X : Set (Fin k → ℝ)}
    {x : Fin k → ℝ} (a : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin k → ℝ)
    (hp : ∀ i, (a i, v i) ∈ HullPerspective X)
    (ha : ∑ i, a i = 1) (hv : ∑ i, v i ≤ x) : x ∈ ComprehensiveConvexHull X := by
  classical
  have hi : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => h i
    linarith
  obtain ⟨i₀, hi₀⟩ := hi
  let z₀ := (a i₀)⁻¹ • v i₀
  have hz₀ : z₀ ∈ X := (hp i₀).2.2 hi₀
  let z := fun i => if a i = 0 then z₀ else (a i)⁻¹ • v i
  have hz : ∀ i, z i ∈ X := by
    intro i
    dsimp [z]
    split_ifs with hi
    · exact hz₀
    · exact (hp i).2.2 hi
  have hsum : ∑ i, a i • z i ≤ ∑ i, v i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : a i = 0
    · simp only [hi, zero_smul]
      exact (hp i).2.1
    · simp [z, hi, smul_smul]
  exact ⟨_, mem_convexHull_of_exists_fintype a z (fun i => (hp i).1) ha hz rfl, hsum.trans hv⟩

/-- **Proposition 10.9:** a closed nonnegative set has a closed comprehensive convex hull. -/
theorem proposition_10_9 {X : Set (Fin k → ℝ)} (hclosed : IsClosed X)
    (hX : ∀ z ∈ X, 0 ≤ z) : IsClosed (ComprehensiveConvexHull X) := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx ht
  choose a v hp ha hv using fun n => comprehensiveConvexHull_fixed_perspective hX (hx n)
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hxm (n : ℕ) (j : Fin k) : x n j ≤ M j := hM ⟨n, rfl⟩ j
  let q := fun n => (a n, v n)
  let K := Set.Icc (0 : (Fin (k + 1) → ℝ) × (Fin (k + 1) → Fin k → ℝ))
    ((1 : Fin (k + 1) → ℝ), fun _ => M)
  have hq : ∀ n, q n ∈ K := by
    intro n
    refine ⟨⟨fun i => (hp n i).1, fun i => (hp n i).2.1⟩, ?_, ?_⟩
    · intro i
      change a n i ≤ 1
      have h := Finset.single_le_sum (fun j _ => (hp n j).1) (Finset.mem_univ i)
      simpa only [ha n] using h
    · intro i j
      have h : v n i ≤ ∑ t, v n t :=
        Finset.single_le_sum (fun t _ => (hp n t).2.1) (Finset.mem_univ i)
      exact (h j).trans ((hv n j).trans (hxm n j))
  obtain ⟨q₀, _, φ, hφ, hqt⟩ := (isCompact_Icc : IsCompact K).tendsto_subseq hq
  have hpers : ∀ i, (q₀.1 i, q₀.2 i) ∈ HullPerspective X := by
    intro i
    have hc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
        (Fin (k + 1) → Fin k → ℝ) => (q.1 i, q.2 i)) := by fun_prop
    exact (hullPerspective_closed hclosed).mem_of_tendsto
      (hc.continuousAt.tendsto.comp hqt) (Eventually.of_forall fun n => hp (φ n) i)
  have hac : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.1 i) := by fun_prop
  have hvc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.2 i) := by fun_prop
  have ha₀ : ∑ i, q₀.1 i = 1 := by
    have hlim := hac.continuousAt.tendsto.comp hqt
    have hconst : Tendsto (fun n => ∑ i, a (φ n) i) atTop (𝓝 (1 : ℝ)) := by
      simpa only [ha] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hlim hconst
  have hv₀ : ∑ i, q₀.2 i ≤ x₀ :=
    le_of_tendsto_of_tendsto (hvc.continuousAt.tendsto.comp hqt)
      (ht.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hv (φ n))
  exact comprehensiveConvexHull_of_fixed_perspective q₀.1 q₀.2 hpers ha₀ hv₀

open ClassicalDemand ConsumerChoice

/-- Positive-price cost inequalities recover the comprehensive convex hull of a closed set. -/
theorem comprehensiveConvexHull_recovered {X : Set (Fin k → ℝ)} (hclosed : IsClosed X)
    (hX : ∀ z ∈ X, 0 ≤ z) (x : Fin k → ℝ) :
    x ∈ ComprehensiveConvexHull X ↔ ∀ p : Fin k → ℝ, StrictlyPositive p →
      supportFnE X p ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  rw [vcost_iii (proposition_10_9 hclosed hX) (comprehensiveConvexHull_convex X)
    (fun _ hx _ hxy => comprehensiveConvexHull_upward hx hxy)
    (comprehensiveConvexHull_nonnegative hX)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [comprehensiveConvexHull_extendedExpenditure hX hp]

/-- **Proposition 10.11:** equality of expenditure at a target is equivalent to equality
of its comprehensive convex upper contours. Empty contours use infinite expenditure. -/
theorem proposition_10_11_iff {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) (v : ℝ) :
    ComprehensiveConvexHull (empConstraintSet u v) =
      ComprehensiveConvexHull (empConstraintSet w v) ↔
        ∀ p, StrictlyPositive p → ExtendedExpenditure u p v = ExtendedExpenditure w p v := by
  constructor
  · exact fun h _ hp => proposition_10_11_forward h hp
  · intro he
    ext x
    rw [comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hx => hx.1),
      comprehensiveConvexHull_recovered (isClosed_empConstraintSet hw v) (fun _ hx => hx.1)]
    exact forall_congr' fun p => forall_congr' fun hp => by
      change (ExtendedExpenditure u p v ≤ _) ↔ (ExtendedExpenditure w p v ≤ _)
      rw [he p hp]

/-- **Corollary 10.12:** the expenditure functions agree exactly when all their hulls agree. -/
theorem corollary_10_12 {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) :
    (∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) =
        ComprehensiveConvexHull (empConstraintSet w v) :=
  ⟨fun h v => (proposition_10_11_iff hu hw v).mpr fun p hp => h p hp v,
    fun h p hp v => (proposition_10_11_iff hu hw v).mp (h v) p hp⟩

/-- A closed parameterized constraint graph has a closed perspective graph. -/
theorem hullPerspective_closed_graph {X : ℝ → Set (Fin k → ℝ)}
    (hX : IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ X q.1}) :
    IsClosed {q : ℝ × (ℝ × (Fin k → ℝ)) | q.2 ∈ HullPerspective (X q.1)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have hr := continuous_fst.tendsto q₀ |>.comp ht
  have ha := (continuous_fst.comp continuous_snd).tendsto q₀ |>.comp ht
  have hv := (continuous_snd.comp continuous_snd).tendsto q₀ |>.comp ht
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ha
      (Eventually.of_forall fun n => (hq n).1),
    le_of_tendsto_of_tendsto tendsto_const_nhds hv
      (Eventually.of_forall fun n => (hq n).2.1), ?_⟩
  intro hn
  have hn' : ∀ᶠ n in atTop, (q n).2.1 ≠ 0 := ha.eventually (eventually_ne_nhds hn)
  exact hX.mem_of_tendsto (hr.prodMk_nhds (ha.inv₀ hn |>.smul hv))
    (hn'.mono fun n h => (hq n).2.2 h)

/-- Comprehensive convexification preserves a closed graph of nonnegative constraint sets. -/
theorem comprehensiveConvexHull_closed_graph {X : ℝ → Set (Fin k → ℝ)}
    (hclosed : IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ X q.1})
    (hX : ∀ r z, z ∈ X r → 0 ≤ z) :
    IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ ComprehensiveConvexHull (X q.1)} := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro t t₀ ht hlim
  have hxt := continuous_snd.tendsto t₀ |>.comp hlim
  choose a v hp ha hv using fun n => comprehensiveConvexHull_fixed_perspective
    (hX (t n).1) (ht n)
  obtain ⟨M, hM⟩ := hxt.bddAbove_range
  let q := fun n => (a n, v n)
  let K := Set.Icc (0 : (Fin (k + 1) → ℝ) × (Fin (k + 1) → Fin k → ℝ))
    ((1 : Fin (k + 1) → ℝ), fun _ => M)
  have hq : ∀ n, q n ∈ K := by
    intro n
    refine ⟨⟨fun i => (hp n i).1, fun i => (hp n i).2.1⟩, ?_, ?_⟩
    · intro i
      change a n i ≤ 1
      have h := Finset.single_le_sum (fun j _ => (hp n j).1) (Finset.mem_univ i)
      simpa only [ha n] using h
    · intro i j
      have h : v n i ≤ ∑ t, v n t :=
        Finset.single_le_sum (fun t _ => (hp n t).2.1) (Finset.mem_univ i)
      exact (h j).trans ((hv n j).trans (hM ⟨n, rfl⟩ j))
  obtain ⟨q₀, _, φ, hφ, hqt⟩ := (isCompact_Icc : IsCompact K).tendsto_subseq hq
  have hpers : ∀ i, (q₀.1 i, q₀.2 i) ∈ HullPerspective (X t₀.1) := by
    intro i
    have hc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
        (Fin (k + 1) → Fin k → ℝ) => (q.1 i, q.2 i)) := by fun_prop
    exact (hullPerspective_closed_graph hclosed).mem_of_tendsto
      (((continuous_fst.tendsto t₀).comp (hlim.comp hφ.tendsto_atTop)).prodMk_nhds
        (hc.continuousAt.tendsto.comp hqt)) (Eventually.of_forall fun n => hp (φ n) i)
  have hac : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.1 i) := by fun_prop
  have hvc : Continuous (fun q : (Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → Fin k → ℝ) => ∑ i, q.2 i) := by fun_prop
  have ha₀ : ∑ i, q₀.1 i = 1 := by
    have hlim := hac.continuousAt.tendsto.comp hqt
    have hconst : Tendsto (fun n => ∑ i, a (φ n) i) atTop (𝓝 (1 : ℝ)) := by
      simpa only [ha] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hlim hconst
  have hv₀ : ∑ i, q₀.2 i ≤ t₀.2 :=
    le_of_tendsto_of_tendsto (hvc.continuousAt.tendsto.comp hqt)
      (hxt.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hv (φ n))
  exact comprehensiveConvexHull_of_fixed_perspective q₀.1 q₀.2 hpers ha₀ hv₀

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/UtilityRecovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# The complete construction and recovery of equivalent utility

Kreps I, Propositions 10.13–10.14, pp. 245–248. The parameterized closed-graph theorem
gives supremum attainment and exact upper contours. The constructed utility is continuous,
monotone and quasiconcave, retains local insatiability, has the original expenditure,
and is uniquely recovered by all positive-price inequalities. Infeasible targets use
extended-real expenditure so that all real target levels are included.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Continuity of utility makes its joint target/bundle upper-contour graph closed. -/
theorem utility_contour_graph_closed {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    IsClosed {q : ℝ × (Fin k → ℝ) | q.2 ∈ empConstraintSet u q.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq ht
  have hr := continuous_fst.tendsto q₀ |>.comp ht
  have hx := continuous_snd.tendsto q₀ |>.comp ht
  have hx₀ : q₀.2 ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hq n).1)
  have hulim := (hu q₀.2 hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx, Eventually.of_forall fun n => (hq n).1⟩)
  exact ⟨hx₀, le_of_tendsto_of_tendsto hr hulim (Eventually.of_forall fun n => (hq n).2)⟩

/-- **Proposition 10.13:** the supremum defining hull utility is attained. -/
theorem hullUtility_attained {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) : HullUtility u x ∈ HullUtilityValues u x := by
  have hclosed := comprehensiveConvexHull_closed_graph (utility_contour_graph_closed hu)
    (fun _ _ hz => hz.1)
  have hc : IsClosed (HullUtilityValues u x) :=
    hclosed.preimage (by fun_prop : Continuous (fun v : ℝ => (v, x)))
  exact hc.csSup_mem (hullUtilityValues_nonempty u hx) (hullUtilityValues_bddAbove hu hx)

/-- **Equation (10.2):** the hull's upper contours are exactly the convexified original contours. -/
theorem hullUtility_upperContour {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) :
    ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet (HullUtility u) v := by
  ext x
  constructor
  · intro hx
    have hx₀ := comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) hx
    exact ⟨hx₀, le_csSup (hullUtilityValues_bddAbove hu hx₀) hx⟩
  · intro hx
    exact comprehensiveConvexHull_mono (X := empConstraintSet u (HullUtility u x))
      (Y := empConstraintSet u v) (fun _ hz => ⟨hz.1, hx.2.trans hz.2⟩)
      (hullUtility_attained hu hx.1)

/-- Hull utility is upper semicontinuous on the whole consumption domain. -/
theorem hullUtility_upperSemicontinuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    UpperSemicontinuous (fun x : nonnegOrthant k => HullUtility u x.val) := by
  intro x r hr
  have hclosed : IsClosed {y : nonnegOrthant k | r ≤ HullUtility u y.val} := by
    have hc := (proposition_10_9 (isClosed_empConstraintSet hu r) (fun _ hz => hz.1)).preimage
      (continuous_subtype_val : Continuous (fun y : nonnegOrthant k => y.val))
    rw [hullUtility_upperContour hu r] at hc
    simpa only [empConstraintSet, Set.preimage_ofPred_eq,
      Subtype.coe_prop, true_and] using hc
  have hn := hclosed.isOpen_compl.mem_nhds (not_le_of_gt hr)
  filter_upwards [hn] with y hy
  exact lt_of_not_ge hy

/-- **Proposition 10.13, continuity:** convexification preserves continuous utility,
including boundary consumption bundles. -/
theorem hullUtility_continuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : ContinuousOn (HullUtility u) (nonnegOrthant k) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_lower_upperSemicontinuous.mpr
      ⟨hullUtility_lowerSemicontinuous hu, hullUtility_upperSemicontinuous hu⟩)

/-- **Proposition 10.13:** the constructed utility has exactly the original expenditure. -/
theorem hullUtility_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p) (v : ℝ) :
    ExtendedExpenditure (HullUtility u) p v = ExtendedExpenditure u p v := by
  unfold ExtendedExpenditure
  rw [← hullUtility_upperContour hu v]
  exact comprehensiveConvexHull_extendedExpenditure (fun _ hz => hz.1) hp

/-- **Proposition 10.14, equation (10.3):** all positive prices recover the constructed contours. -/
theorem proposition_10_14_contours {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) (x : Fin k → ℝ) :
    x ∈ empConstraintSet (HullUtility u) v ↔
      ∀ p, StrictlyPositive p → ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal) := by
  rw [← hullUtility_upperContour hu v]
  exact comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) x

/-- **Proposition 10.14, equation (10.4):** the recovered utility is an attained maximum. -/
theorem proposition_10_14_maximum {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p →
      ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} (HullUtility u x) := by
  refine ⟨(proposition_10_14_contours hu _ x).mp ⟨hx, le_rfl⟩, ?_⟩
  intro v hv
  exact ((proposition_10_14_contours hu v x).mpr hv).2

/-- **Proposition 10.13:** comprehensive convexification preserves local insatiability. -/
theorem hullUtility_locallyNonsatiated {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u)) := by
  classical
  intro x hx ε hε
  obtain ⟨ι, _, w, z, hw, hw1, hz, hzx⟩ := proposition_10_8.mp (hullUtility_attained hu hx)
  have hne : Nonempty ι := by
    by_contra hn
    have : IsEmpty ι := not_nonempty_iff.mp hn
    simp at hw1
  let := hne
  let F : (ι → Fin k → ℝ) → Fin k → ℝ :=
    fun y => x + ((∑ i, w i • y i) - ∑ i, w i • z i)
  have hF : Continuous (fun y => euclidDist (F y) x) := by
    unfold euclidDist F
    fun_prop
  have hFx : euclidDist (F z) x < ε := by simpa [F, euclidDist] using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) z hFx
  choose y hy hd hyu using fun i => hl (z i) (hz i).1 (δ / 2) (half_pos hδ)
  have hyd : dist y z < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    exact (dist_le_euclidDist (y i) (z i)).trans_lt ((hd i).trans_lt (half_lt_self hδ))
  have hbetter (i : ι) : HullUtility u x < u (y i) :=
    (hz i).2.trans_lt (lt_of_not_ge (hyu i).2)
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => u (y i))
    Finset.univ_nonempty
  have hsum : ∑ i, w i • y i ≤ F y := by
    intro j
    have h := hzx j
    change (∑ i, w i • y i) j ≤ x j + ((∑ i, w i • y i) j - (∑ i, w i • z i) j)
    linarith
  have hFy : F y ∈ nonnegOrthant k := by
    intro j
    apply le_trans ?_ (hsum j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i j)
  have hval : u (y i₀) ≤ HullUtility u (F y) := by
    apply le_csSup (hullUtilityValues_bddAbove hu hFy)
    exact proposition_10_8.mpr ⟨ι, inferInstance, w, y, hw, hw1,
      fun i => ⟨hy i, hmin i (Finset.mem_univ i)⟩, hsum⟩
  have hstrict := (hbetter i₀).trans_le hval
  exact ⟨F y, hFy, (hball hyd).le, hstrict.le, not_le_of_gt hstrict⟩

/-- **Proposition 10.13:** the recovered utility is unique among continuous monotone
quasiconcave utilities with the original expenditures. -/
theorem hullUtility_unique {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hqw : QuasiconcaveOn ℝ (nonnegOrthant k) w) (hmw : MonotoneOn w (nonnegOrthant k))
    (he : ∀ p, StrictlyPositive p → ∀ v, ExtendedExpenditure u p v = ExtendedExpenditure w p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : HullUtility u x = w x :=
  regular_utility_unique (hullUtility_continuous hu) hw (hullUtility_quasiconcave hu) hqw
    (hullUtility_monotone hu) hmw
    (fun p hp v => (hullUtility_expenditure hu hp v).trans (he p hp v)) hx

/-- **Proposition 10.13:** the explicit construction has all stated regularity properties,
the exact upper contours, and preserves local insatiability when present. -/
theorem proposition_10_13 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (HullUtility u) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) ∧
      MonotoneOn (HullUtility u) (nonnegOrthant k) ∧
      (∀ v, ComprehensiveConvexHull (empConstraintSet u v) = empConstraintSet (HullUtility u) v) ∧
      (LocallyNonsatiated (nonnegOrthant k) (utilityPref u) →
        LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u))) :=
  ⟨hullUtility_continuous hu, hullUtility_quasiconcave hu, hullUtility_monotone hu,
    hullUtility_upperContour hu, hullUtility_locallyNonsatiated hu⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Calculus along price–wealth lines

Supporting lemmas for the differential results of MWG, Sections 2.E–2.F (pp. 27–35). The
book differentiates identities such as `x(αp, αw) - x(p, w) = 0` or `p·x(p, w) = w` "with
respect to" a parameter. Here this is made rigorous: if `(p, w) ↦ x(p, w)` has Fréchet
derivative `D` at `(p, w)`, then along the line `t ↦ (p + t v, w + t c)` the demand has
derivative `D(v, c)`; and an identity holding on the open domain `p ≫ 0, w > 0` holds for all
`t` near `0`, so its derivative vanishes.
-/

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Implications of homogeneity and Walras' law for price and wealth effects

MWG, Section 2.E, pp. 27–28: Propositions 2.E.1–2.E.3 (equations (2.E.1)–(2.E.7)), the
elasticity forms, and Exercise 2.E.2 (p. 28). Demand is differentiable at the point in
question, in the Fréchet sense (`HasFDerivAt` of `(p, w) ↦ x(p, w)`), at an interior point
`p ≫ 0`, `w > 0`. Elasticities are taken where `x_ℓ(p, w) ≠ 0`, where they are defined.
-/

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# Negative and positive (semi)definite matrices

MWG, Mathematical Appendix, Definition M.D.1 (p. 935), and footnote 11 of Chapter 2 (p. 34):
definiteness does not presuppose symmetry. A real square matrix `M` is negative semidefinite
if `z·Mz ≤ 0` for all `z`, negative definite if `z·Mz < 0` for all `z ≠ 0`, and positive
(semi)definite with the inequalities reversed. `M` is positive (semi)definite iff `-M` is
negative (semi)definite (p. 935). For symmetric matrices the notions agree with Mathlib's
`Matrix.PosDef` and `Matrix.PosSemidef` (bridges below).
-/

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ConsumerChoice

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

end Kreps.ClassicDemandTheory.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties Filter
  Topology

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
    Kreps.ClassicDemandTheory.ConsumerChoice.hessianMatrix (fun q => expenditure u q ub) p =
      jacobian D := by
  have heq : (fun y => gradientVec (fderiv ℝ (fun q => expenditure u q ub) y)) =ᶠ[𝓝 p] hf := by
    filter_upwards [eventually_hasFDerivAt_expenditure hu hq hhf hp] with y hy
    rw [hy.fderiv, gradientVec_dualityDotCLM]
  rw [Kreps.ClassicDemandTheory.ConsumerChoice.hessianMatrix, (hD.congr_of_eventuallyEq heq).fderiv]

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClassicalDemand/IntegrabilityBasic.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

Attributed local copy of
  MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/IntegrabilityBasic.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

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

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Kreps.ClassicDemandTheory.ConsumerChoice Kreps.ClassicDemandTheory.PreferenceProperties
  Filter Topology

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

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateExpenditure.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Recovering upper contours from a candidate expenditure function

Kreps I, Proposition 10.15, pp. 249–250. The target set is arbitrary in these results,
so in particular it can be the book's interval `[0, v̄)`, with finite or infinite upper
endpoint. Every result follows from properties of the expenditure function itself.
Attainment is proved by supporting-hyperplane separation, with no differentiability
assumption on expenditure.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The price-section properties of a candidate expenditure function in Proposition 10.15. -/
structure RegularPriceSection (E : (Fin k → ℝ) → ℝ) : Prop where
  /-- Continuity at strictly positive prices. -/
  continuous : ContinuousOn E (posPrices k)
  /-- Concavity in prices. -/
  concave : ConcaveOn ℝ (posPrices k) E
  /-- Homogeneity of degree one. -/
  homogeneous : HD1OnPos E
  /-- Monotonicity in prices. -/
  monotone : MonotoneOnPos E

/-- Equation (10.5), the recovered upper contour at a fixed target utility. -/
abbrev RecoveredContour := @ClassicalDemand.recoveredSet

/-- **Proposition 10.15:** every recovered contour is closed, convex and comprehensive. -/
theorem proposition_10_15_geometry (E : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredContour E) ∧ Convex ℝ (RecoveredContour E) ∧
      ∀ x ∈ RecoveredContour E, ∀ y, x ≤ y → y ∈ RecoveredContour E :=
  ⟨isClosed_recoveredSet E, convex_recoveredSet E,
    fun _ hx _ hxy => recoveredSet_upward hx hxy⟩

/-- **Proposition 10.15:** the candidate expenditure is attained on its recovered contour. -/
theorem proposition_10_15_attainment {E : (Fin k → ℝ) → ℝ}
    (hE : RegularPriceSection E) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ x ∈ RecoveredContour E, p ⬝ᵥ x = E p ∧
      ∀ y ∈ RecoveredContour E, p ⬝ᵥ x ≤ p ⬝ᵥ y := by
  obtain ⟨hne, heq⟩ := proposition_3_H_1_general hE.concave hE.continuous
    hE.homogeneous hE.monotone hp
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx.1, ?_, hx.2⟩
  exact (supportFn_eq_of_mem_argmin hx).symm.trans heq

/-- **Proposition 10.15:** strict increase in target utility gives strictly nested contours. -/
theorem proposition_10_15_nesting {E F : (Fin k → ℝ) → ℝ}
    (hE : RegularPriceSection E) (hlt : ∀ p, StrictlyPositive p → E p < F p) :
    RecoveredContour F ⊂ RecoveredContour E := by
  refine ⟨fun x hx => ⟨hx.1, fun p hp => (hlt p hp).le.trans (hx.2 p hp)⟩, ?_⟩
  intro hsub
  obtain ⟨x, hx, heq, _⟩ := proposition_10_15_attainment hE (p := 1) (fun _ => one_pos)
  have hbad := (hsub hx).2 1 (fun _ => one_pos)
  rw [heq] at hbad
  exact (not_le_of_gt (hlt 1 (fun _ => one_pos))) hbad

/-- **Proposition 10.15:** unbounded expenditure eventually excludes each fixed bundle. -/
theorem proposition_10_15_exclusion (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ)
    (hunbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ v ∈ I, K < e p v)
    (x : Fin k → ℝ) : ∃ v ∈ I, x ∉ RecoveredContour (fun p => e p v) := by
  obtain ⟨v, hv, hlt⟩ := hunbounded 1 (fun _ => one_pos) ((1 : Fin k → ℝ) ⬝ᵥ x)
  exact ⟨v, hv, fun hx => (not_le_of_gt hlt) (hx.2 1 (fun _ => one_pos))⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateUtility.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Utility from a candidate expenditure function

Kreps I, Proposition 10.16, pp. 250–251. The target domain is a nonnegative interval
containing zero and having no maximum. This allows both a finite open upper endpoint
and an unbounded interval. Compact feasible target sets give an attained maximum.
Exact upper contours imply upper semicontinuity, monotonicity and quasiconcavity.
Separation and continuity of expenditure from above give local insatiability without
assuming continuity of the constructed utility. The primitive hypotheses are slightly
weaker than the book's joint-continuity assumption: target continuity suffices here.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Primitive candidate-expenditure assumptions on a possibly bounded target interval. -/
structure CandidateSystem (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- The lower endpoint is included. -/
  zero_mem : 0 ∈ I
  /-- Every permitted target is nonnegative. -/
  nonnegative : ∀ v ∈ I, 0 ≤ v
  /-- Every level between zero and a permitted target is permitted. -/
  downward : ∀ v ∈ I, Set.Icc 0 v ⊆ I
  /-- The upper endpoint is excluded, or the interval is unbounded. -/
  no_max : ∀ v ∈ I, ∃ w ∈ I, v < w
  /-- Each target has a regular price section. -/
  price : ∀ v ∈ I, RegularPriceSection (fun p => e p v)
  /-- Expenditure is continuous in the target on its full interval. -/
  target_continuous : ∀ p, StrictlyPositive p → ContinuousOn (e p) I
  /-- Expenditure increases strictly with the target. -/
  target_strictMono : ∀ p, StrictlyPositive p → StrictMonoOn (e p) I
  /-- Zero utility has zero expenditure. -/
  zero : ∀ p, StrictlyPositive p → e p 0 = 0
  /-- Expenditure is unbounded as the target approaches its upper endpoint. -/
  unbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ v ∈ I, K < e p v

/-- Feasible target levels in equation (10.6). -/
def CandidateValues (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : Fin k → ℝ) : Set ℝ :=
  {v | v ∈ I ∧ x ∈ RecoveredContour (fun p => e p v)}

/-- Equation (10.6), before attainment is established. -/
noncomputable def CandidateUtility (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ)
    (x : Fin k → ℝ) : ℝ := sSup (CandidateValues e I x)

/-- Zero is a feasible target at each consumption bundle. -/
theorem candidateValues_zero {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    0 ∈ CandidateValues e I x := by
  refine ⟨h.zero_mem, hx, fun p hp => ?_⟩
  change e p 0 ≤ p ⬝ᵥ x
  rw [h.zero p hp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)

/-- Unbounded expenditure bounds all feasible target levels strictly below an excluded target. -/
theorem candidateValues_bounded {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (x : Fin k → ℝ) :
    ∃ b ∈ I, ∀ v ∈ CandidateValues e I x, v < b := by
  obtain ⟨b, hb, hcost⟩ := h.unbounded 1 (fun _ => one_pos) ((1 : Fin k → ℝ) ⬝ᵥ x)
  refine ⟨b, hb, fun v hv => ?_⟩
  by_contra hvb
  have hmono := (h.target_strictMono 1 (fun _ => one_pos)).monotoneOn hb hv.1
    (le_of_not_gt hvb)
  exact (not_le_of_gt hcost) (hmono.trans (hv.2.2 1 (fun _ => one_pos)))

/-- The feasible targets form a compact set even when the allowed target interval has
a finite open upper endpoint. -/
theorem candidateValues_compact {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsCompact (CandidateValues e I x) := by
  obtain ⟨b, hb, hbound⟩ := candidateValues_bounded h x
  have hclosed : IsClosed (CandidateValues e I x) := by
    apply isSeqClosed_iff_isClosed.mp
    intro v v₀ hv ht
    have hv₀ : v₀ ∈ Set.Icc 0 b := isClosed_Icc.mem_of_tendsto ht
      (Eventually.of_forall fun n => ⟨h.nonnegative _ (hv n).1, (hbound _ (hv n)).le⟩)
    have hvI := h.downward b hb hv₀
    refine ⟨hvI, hx, fun p hp => ?_⟩
    have hlim := (h.target_continuous p hp v₀ hvI).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hv n).1⟩)
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (hv n).2.2 p hp)
  exact isCompact_Icc.of_isClosed_subset hclosed
    (fun v hv => ⟨h.nonnegative v hv.1, (hbound v hv).le⟩)

/-- **Proposition 10.16:** the supremum in equation (10.6) is an attained maximum. -/
theorem candidateUtility_greatest {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest (CandidateValues e I x) (CandidateUtility e I x) := by
  obtain ⟨v, hv⟩ := (candidateValues_compact h hx).exists_isGreatest
    ⟨0, candidateValues_zero h hx⟩
  simpa only [CandidateUtility, hv.csSup_eq] using hv

/-- The recovered utility has precisely the candidate upper contours on its target domain. -/
theorem candidateUtility_contour {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {v : ℝ} (hv : v ∈ I) :
    empConstraintSet (CandidateUtility e I) v = RecoveredContour (fun p => e p v) := by
  ext x
  constructor
  · intro hx
    have hu := (candidateUtility_greatest h hx.1).1
    exact ⟨hx.1, fun p hp => ((h.target_strictMono p hp).monotoneOn hv hu.1 hx.2).trans
      (hu.2.2 p hp)⟩
  · intro hx
    exact ⟨hx.1, (candidateUtility_greatest h hx.1).2 ⟨hv, hx⟩⟩

/-- **Proposition 10.16:** recovered utility is nondecreasing. -/
theorem candidateUtility_monotone {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : MonotoneOn (CandidateUtility e I) (nonnegOrthant k) := by
  intro x hx y hy hxy
  have hu := (candidateUtility_greatest h hx).1
  exact (candidateUtility_greatest h hy).2 ⟨hu.1, recoveredSet_upward hu.2 hxy⟩

/-- Upper contours at arbitrary real targets are closed, including targets outside the
candidate's interval. -/
theorem candidateUtility_closed_contour {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (r : ℝ) :
    IsClosed (empConstraintSet (CandidateUtility e I) r) := by
  by_cases hr : r ≤ 0
  · have heq : empConstraintSet (CandidateUtility e I) r = nonnegOrthant k := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hr.trans
        ((candidateUtility_greatest h hx).2 (candidateValues_zero h hx))⟩⟩
    rw [heq]
    exact exp_isClosed_nonnegOrthant k
  · by_cases hrI : r ∈ I
    · rw [candidateUtility_contour h hrI]
      exact isClosed_recoveredSet _
    · have heq : empConstraintSet (CandidateUtility e I) r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hrI (h.downward _ (candidateUtility_greatest h hx.1).1.1
          ⟨(lt_of_not_ge hr).le, hx.2⟩)
      rw [heq]
      exact isClosed_empty

/-- **Proposition 10.16:** recovered utility is upper semicontinuous. -/
theorem candidateUtility_upperSemicontinuous {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    UpperSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) := by
  intro x r hr
  have hc : IsClosed {y : nonnegOrthant k | r ≤ CandidateUtility e I y.val} := by
    simpa only [empConstraintSet, Set.preimage_ofPred_eq, Subtype.coe_prop, true_and] using
      (candidateUtility_closed_contour h r).preimage
        (continuous_subtype_val : Continuous (fun y : nonnegOrthant k => y.val))
  filter_upwards [hc.isOpen_compl.mem_nhds (not_le_of_gt hr)] with y hy
  exact lt_of_not_ge hy

/-- **Proposition 10.16:** recovered utility is quasiconcave. -/
theorem candidateUtility_quasiconcave {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : QuasiconcaveOn ℝ (nonnegOrthant k) (CandidateUtility e I) := by
  intro r x hx y hy a b ha hb hab
  have hz := convex_nonnegOrthant k hx.1 hy.1 ha hb hab
  by_cases hr : r ≤ 0
  · exact ⟨hz, hr.trans ((candidateUtility_greatest h hz).2 (candidateValues_zero h hz))⟩
  · have hrI := h.downward _ (candidateUtility_greatest h hx.1).1.1
      ⟨(lt_of_not_ge hr).le, hx.2⟩
    have hcx : x ∈ RecoveredContour (fun p => e p r) := by
      rw [← candidateUtility_contour h hrI]; exact hx
    have hcy : y ∈ RecoveredContour (fun p => e p r) := by
      rw [← candidateUtility_contour h hrI]; exact hy
    have hcz := convex_recoveredSet (fun p => e p r) hcx hcy ha hb hab
    change a • x + b • y ∈ RecoveredContour (fun p => e p r) at hcz
    rwa [← candidateUtility_contour h hrI] at hcz

/-- The candidate function is exactly the constructed utility's expenditure. -/
theorem candidateUtility_expenditure {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {v : ℝ} (hv : v ∈ I) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : expenditure (CandidateUtility e I) p v = e p v := by
  obtain ⟨x, hx, heq, hmin⟩ := proposition_10_15_attainment (h.price v hv) hp
  change supportFn (empConstraintSet (CandidateUtility e I) v) p = e p v
  rw [candidateUtility_contour h hv]
  exact (supportFn_eq_of_mem_argmin ⟨hx, hmin⟩).trans heq

/-- Continuity of candidate expenditure from above puts each contour in the closure
of its strictly better contours. -/
theorem candidateUtility_mem_closure_better {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    x ∈ closure {y | y ∈ nonnegOrthant k ∧ CandidateUtility e I x < CandidateUtility e I y} := by
  let u := CandidateUtility e I
  let Z : Set (Fin k → ℝ) := {y | y ∈ nonnegOrthant k ∧ u x < u y}
  have hux := (candidateUtility_greatest h hx).1
  have hZc : Convex ℝ Z := by
    intro y hy z hz a b ha hb hab
    have hc := candidateUtility_quasiconcave h (min (u y) (u z))
      ⟨hy.1, min_le_left _ _⟩ ⟨hz.1, min_le_right _ _⟩ ha hb hab
    exact ⟨hc.1, (lt_min hy.2 hz.2).trans_le hc.2⟩
  have hZu : ∀ y ∈ Z, ∀ z, y ≤ z → z ∈ Z := by
    intro y hy z hyz
    have hz : z ∈ nonnegOrthant k := fun i => (hy.1 i).trans (hyz i)
    exact ⟨hz, hy.2.trans_le (candidateUtility_monotone h hy.1 hz hyz)⟩
  have hZclu : ∀ y ∈ closure Z, ∀ z, y ≤ z → z ∈ closure Z := by
    intro y hy z hyz
    have hm : Set.MapsTo (fun t => t + (z - y)) Z Z := by
      intro t ht
      exact hZu t ht _ (le_add_of_nonneg_right (sub_nonneg.mpr hyz))
    have hc := map_mem_closure (by fun_prop : Continuous (fun t => t + (z - y))) hy hm
    have he : y + (z - y) = z := by abel
    rwa [he] at hc
  have hZn : closure Z ⊆ nonnegOrthant k :=
    closure_minimal (fun _ hz => hz.1) (exp_isClosed_nonnegOrthant k)
  obtain ⟨w, hw, huw⟩ := h.no_max _ hux.1
  have hne : (closure Z).Nonempty := by
    obtain ⟨z, hz, _, _⟩ := proposition_10_15_attainment (h.price w hw)
      (p := 1) (fun _ => one_pos)
    exact ⟨z, subset_closure ⟨hz.1, huw.trans_le
      ((candidateUtility_greatest h hz.1).2 ⟨hw, hz⟩)⟩⟩
  apply (vcost_iii isClosed_closure hZc.closure hZclu hZn x).mpr
  intro p hp
  have hb := bddBelow_of_subset_nonneg hZn (fun i => (hp i).le)
  rw [supportFnE_eq_coe hne hb]
  apply EReal.coe_le_coe_iff.mpr
  apply le_trans ?_ (hux.2.2 p hp)
  have hI : ∀ᶠ v : ℝ in 𝓝[>] (u x), v ∈ I ∧ u x < v := by
    filter_upwards [Ioo_mem_nhdsGT huw] with v hv
    exact ⟨h.downward w hw ⟨(h.nonnegative _ hux.1).trans hv.1.le, hv.2.le⟩, hv.1⟩
  have hlim : Tendsto (e p) (𝓝[>] (u x)) (𝓝 (e p (u x))) :=
    (h.target_continuous p hp _ hux.1).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hI.mono fun _ hv => hv.1)))
  apply ge_of_tendsto hlim
  filter_upwards [hI] with v hv
  obtain ⟨z, hz, heq, _⟩ := proposition_10_15_attainment (h.price v hv.1) hp
  rw [← heq]
  apply supportFn_le hb
  exact subset_closure ⟨hz.1, hv.2.trans_le
    ((candidateUtility_greatest h hz.1).2 ⟨hv.1, hz⟩)⟩

/-- **Proposition 10.16:** recovered utility is locally insatiable, including at the boundary. -/
theorem candidateUtility_locallyNonsatiated {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (CandidateUtility e I)) := by
  intro x hx ε hε
  have hc : Continuous (fun y : Fin k → ℝ => euclidDist y x) := by
    unfold euclidDist
    fun_prop
  have hn : {y : Fin k → ℝ | euclidDist y x < ε} ∈ 𝓝 x :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa [euclidDist] using hε)
  obtain ⟨y, hy, hyu⟩ := (mem_closure_iff_nhds.mp
    (candidateUtility_mem_closure_better h hx)) _ hn
  exact ⟨y, hyu.1, hy.le, hyu.2.le, not_le_of_gt hyu.2⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Inverting a candidate indirect utility

Kreps I, Proposition 11.8, pp. 272–274. The inverse income is constructed as the
infimum of incomes reaching a target. Continuity and unbounded strict increase prove
that the infimum is attained and is the unique inverse. Its expenditure properties
are derived from the primitive candidate indirect-utility assumptions.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- **Proposition 11.8:** the primitive assumptions on a normalized candidate indirect utility. -/
structure CandidateIndirect (V : (Fin k → ℝ) → ℝ → ℝ) : Prop where
  /-- Joint continuity, including zero income. -/
  continuous : ContinuousOn (fun q : (Fin k → ℝ) × ℝ => V q.1 q.2)
    (NonnegativeIncomeDomain k)
  /-- Strict increase in nonnegative income at each strictly positive price. -/
  income_strictMono : ∀ p, StrictlyPositive p → StrictMonoOn (V p) (Set.Ici 0)
  /-- Weakly higher prices cannot raise utility. -/
  prices_antitone : ∀ p q, StrictlyPositive p → StrictlyPositive q → p ≤ q →
    ∀ y, 0 ≤ y → V q y ≤ V p y
  /-- Strict increases of every price lower utility at positive income. -/
  prices_strict : ∀ p q, StrictlyPositive p → (∀ i, p i < q i) →
    ∀ y, 0 < y → V q y < V p y
  /-- Joint degree-zero homogeneity. -/
  homogeneous : ∀ p y, StrictlyPositive p → 0 ≤ y → ∀ a, 0 < a → V (a • p) (a * y) = V p y
  /-- Convex sublevel sets on the full price-income domain. -/
  quasiconvex : QuasiconvexOn ℝ (NonnegativeIncomeDomain k) (fun q => V q.1 q.2)
  /-- Normalization at zero income. -/
  zero : ∀ p, StrictlyPositive p → V p 0 = 0
  /-- Utility is unbounded as income increases. -/
  unbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ y, 0 ≤ y ∧ K < V p y

/-- The expenditure candidate is the infimum income needed to reach the given target. -/
noncomputable def IncomeInverse (V : (Fin k → ℝ) → ℝ → ℝ) (p : Fin k → ℝ) (v : ℝ) : ℝ :=
  sInf {y | 0 ≤ y ∧ v ≤ V p y}

/-- Every nonnegative target has a nonnegative income producing exactly that utility. -/
theorem candidateIndirect_surjective {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v : ℝ} (hv : 0 ≤ v) :
    ∃ y, 0 ≤ y ∧ V p y = v := by
  obtain ⟨b, hb, hvb⟩ := h.unbounded p hp v
  have hc : ContinuousOn (V p) (Set.Ici 0) :=
    h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hp, hy⟩)
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hb
    (hc.mono fun _ hy => hy.1) (show v ∈ Set.Icc (V p 0) (V p b) by
      rw [h.zero p hp]; exact ⟨hv, hvb.le⟩)
  exact ⟨y, hy.1, heq⟩

/-- The infimum construction agrees with every nonnegative exact inverse income. -/
theorem incomeInverse_eq_of_value {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v y : ℝ}
    (hy : 0 ≤ y) (hyv : V p y = v) : IncomeInverse V p v = y := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hy, hyv.ge⟩, ?_⟩
  intro z hz
  exact ((h.income_strictMono p hp).le_iff_le hy hz.1).mp (hyv.trans_le hz.2)

/-- The constructed inverse is nonnegative and attains its target. -/
theorem incomeInverse_spec {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ IncomeInverse V p v ∧ V p (IncomeInverse V p v) = v := by
  obtain ⟨y, hy, hyv⟩ := candidateIndirect_surjective h hp hv
  rw [incomeInverse_eq_of_value h hp hy hyv]
  exact ⟨hy, hyv⟩

/-- The value function and constructed income inverse undo each other on feasible incomes. -/
theorem incomeInverse_value {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    IncomeInverse V p (V p y) = y := incomeInverse_eq_of_value h hp hy rfl

/-- A target is below indirect utility exactly when its inverse income is affordable. -/
theorem incomeInverse_le_iff {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) :
    IncomeInverse V p v ≤ y ↔ v ≤ V p y := by
  have hs := incomeInverse_spec h hp hv
  simpa only [hs.2] using ((h.income_strictMono p hp).le_iff_le hs.1 hy).symm

/-- The inverse income is strictly increasing with the target. -/
theorem incomeInverse_strictMono {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (IncomeInverse V p) (Set.Ici 0) := by
  intro v hv w hw hvw
  have hv' := incomeInverse_spec h hp hv
  have hw' := incomeInverse_spec h hp hw
  apply ((h.income_strictMono p hp).lt_iff_lt hv'.1 hw'.1).mp
  rw [hv'.2, hw'.2]
  exact hvw

/-- A candidate indirect utility is nonnegative at nonnegative income. -/
theorem candidateIndirect_nonnegative {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ V p y := by
  rw [← h.zero p hp]
  exact (h.income_strictMono p hp).monotoneOn (by simp) hy hy

/-- The inverse income is continuous on its entire nonnegative target domain. -/
theorem incomeInverse_continuous {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ContinuousOn (IncomeInverse V p) (Set.Ici 0) := by
  let f : ℝ≥0 → ℝ≥0 := fun v => ⟨IncomeInverse V p v, (incomeInverse_spec h hp v.2).1⟩
  have hm : Monotone f := fun v w hvw =>
    (incomeInverse_strictMono h hp).monotoneOn v.2 w.2 hvw
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨V p y, candidateIndirect_nonnegative h hp y.2⟩, ?_⟩
    apply Subtype.ext
    exact incomeInverse_value h hp y.2
  have hc := continuous_subtype_val.comp (hm.continuous_of_surjective hs)
  exact continuousOn_iff_continuous_domRestrict.mpr hc

/-- Quasiconvexity of indirect utility makes inverse income concave in prices. -/
theorem incomeInverse_concave {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : ConcaveOn ℝ (posPrices k) (fun p => IncomeInverse V p v) := by
  refine ⟨exp_convex_strictlyPositive k, ?_⟩
  intro p hp q hq a b ha hb hab
  have hpi := incomeInverse_spec h hp hv
  have hqi := incomeInverse_spec h hq hv
  have hprice := (exp_convex_strictlyPositive k) hp hq ha hb hab
  have hy : 0 ≤ a * IncomeInverse V p v + b * IncomeInverse V q v :=
    add_nonneg (mul_nonneg ha hpi.1) (mul_nonneg hb hqi.1)
  have hqv := h.quasiconvex v (x := (p, IncomeInverse V p v))
    (y := (q, IncomeInverse V q v)) ⟨⟨hp, hpi.1⟩, hpi.2.le⟩
    ⟨⟨hq, hqi.1⟩, hqi.2.le⟩ ha hb hab
  have hs := incomeInverse_spec h hprice hv
  apply ((h.income_strictMono _ hprice).le_iff_le hy hs.1).mp
  rw [hs.2]
  exact hqv.2

/-- The inverse income is homogeneous of degree one in prices. -/
theorem incomeInverse_homogeneous {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : HD1OnPos (fun p => IncomeInverse V p v) := by
  intro p hp a ha
  have hs := incomeInverse_spec h hp hv
  apply incomeInverse_eq_of_value h (fun i => mul_pos ha (hp i)) (mul_nonneg ha.le hs.1)
  exact (h.homogeneous p _ hp hs.1 a ha).trans hs.2

/-- The inverse income is nondecreasing in prices. -/
theorem incomeInverse_monotone_prices {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : MonotoneOnPos (fun p => IncomeInverse V p v) := by
  intro p q hp hpq
  have hq : StrictlyPositive q := fun i => (hp i).trans_le (hpq i)
  have hs := incomeInverse_spec h hq hv
  apply (incomeInverse_le_iff h hp hv hs.1).mpr
  exact hs.2.symm.trans_le (h.prices_antitone p q hp hq hpq _ hs.1)

/-- **Proof of Proposition 11.8:** the inverse satisfies all Chapter 10 expenditure assumptions. -/
theorem incomeInverse_candidateSystem {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    CandidateSystem (IncomeInverse V) (Set.Ici 0) := by
  refine ⟨by simp, fun _ hv => hv, fun _ _ _ hw => hw.1,
    fun v hv => ⟨v + 1, by change 0 ≤ v at hv; change 0 ≤ v + 1; linarith,
      by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hc := incomeInverse_concave h hv
    exact ⟨hc.continuousOn (relations_isOpen_strictlyPositive k), hc,
      incomeInverse_homogeneous h hv, incomeInverse_monotone_prices h hv⟩
  · intro p hp
    exact incomeInverse_continuous h hp
  · intro p hp
    exact incomeInverse_strictMono h hp
  · intro p hp
    exact incomeInverse_eq_of_value h hp (le_refl 0) (h.zero p hp)
  · intro p hp K
    let y := max K 0 + 1
    have hy : 0 ≤ y := by dsimp [y]; positivity
    refine ⟨V p y, candidateIndirect_nonnegative h hp hy, ?_⟩
    rw [incomeInverse_value h hp hy]
    dsimp [y]
    linarith [le_max_left K 0]

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Duality of utility and indirect utility

Kreps I, Propositions 11.5–11.7, pp. 270–271. The proofs use the actual comprehensive
convex hull construction from Chapter 10. Empty upper contours are handled by extended
expenditure; no nonsatiation assumption is added to the printed continuity hypotheses.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure

variable {k : ℕ}

/-- A target is attainable in a budget iff its extended expenditure does not exceed income. -/
theorem indirectUtility_ge_iff_extendedExpenditure_le {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) (v : ℝ) :
    v ≤ indirectUtility u p y ↔ ExtendedExpenditure u p v ≤ (y : EReal) := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
    rw [indirectUtility_eq_of_mem hx] at hv
    exact (iInf₂_le x (show x ∈ empConstraintSet u v from ⟨hx.1.1, hv⟩)).trans
      (EReal.coe_le_coe_iff.mpr hx.1.2)
  · intro he
    by_cases hne : (empConstraintSet u v).Nonempty
    · obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp hne
      have hcost : ((p ⬝ᵥ x : ℝ) : EReal) = ExtendedExpenditure u p v :=
        (eq_supportFnE_iff hx.1).mpr hx
      have hbudget : p ⬝ᵥ x ≤ y := EReal.coe_le_coe_iff.mp (hcost.trans_le he)
      exact hx.1.2.trans (le_indirectUtility hu hp ⟨hx.1.1, hbudget⟩)
    · have hset := Set.not_nonempty_iff_eq_empty.mp hne
      simp [ExtendedExpenditure, supportFnE, hset] at he

/-- All positive-price indirect-utility inequalities recover a convexified upper contour. -/
theorem hull_mem_iff_indirectUtility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) :
    x ∈ ComprehensiveConvexHull (empConstraintSet u v) ↔
      ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x) := by
  rw [comprehensiveConvexHull_recovered (isClosed_empConstraintSet hu v) (fun _ hz => hz.1)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact (indirectUtility_ge_iff_extendedExpenditure_le hu hp
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) v).symm

/-- Inclusion of all convexified contours orders indirect utility at every budget. -/
theorem indirectUtility_le_of_hulls_subset {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k))
    (hh : ∀ v, ComprehensiveConvexHull (empConstraintSet u v) ⊆
      ComprehensiveConvexHull (empConstraintSet w v))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p y ≤ indirectUtility w p y := by
  obtain ⟨x, hx⟩ := proposition_3_D_1 hu hp hy
  rw [indirectUtility_eq_of_mem hx]
  have hxu : x ∈ ComprehensiveConvexHull (empConstraintSet u (u x)) :=
    subset_comprehensiveConvexHull _ ⟨hx.1.1, le_rfl⟩
  have h := (hull_mem_iff_indirectUtility hw (u x) hx.1.1).mp (hh (u x) hxu) p hp
  exact h.trans (indirectUtility_monotone_income hw hp
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1.1 i)) hx.1.2)

/-- **Proposition 11.5:** indirect utilities agree iff every comprehensive convex contour agrees. -/
theorem proposition_11_5 {u w : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hw : ContinuousOn w (nonnegOrthant k)) :
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y → indirectUtility u p y = indirectUtility w p y) ↔
      ∀ v, ComprehensiveConvexHull (empConstraintSet u v) =
        ComprehensiveConvexHull (empConstraintSet w v) := by
  constructor
  · intro hv v
    ext x
    by_cases hx : x ∈ nonnegOrthant k
    · rw [hull_mem_iff_indirectUtility hu v hx, hull_mem_iff_indirectUtility hw v hx]
      exact forall_congr' fun p => forall_congr' fun hp => by
        rw [hv p hp (p ⬝ᵥ x) (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))]
    · have hxu : x ∉ ComprehensiveConvexHull (empConstraintSet u v) :=
        fun h => hx (comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) h)
      have hxw : x ∉ ComprehensiveConvexHull (empConstraintSet w v) :=
        fun h => hx (comprehensiveConvexHull_nonnegative (fun _ hz => hz.1) h)
      exact iff_of_false hxu hxw
  · intro hh p hp y hy
    exact le_antisymm
      (indirectUtility_le_of_hulls_subset hu hw (fun v => (hh v).le) hp hy)
      (indirectUtility_le_of_hulls_subset hw hu (fun v => (hh v).ge) hp hy)

/-- **Corollary 11.6:** the actual Chapter 10 hull utility preserves indirect utility and
has the asserted continuity, monotonicity, quasiconcavity and conditional nonsatiation. -/
theorem corollary_11_6 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) :
    ContinuousOn (HullUtility u) (nonnegOrthant k) ∧
      MonotoneOn (HullUtility u) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (HullUtility u) ∧
      (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
        indirectUtility (HullUtility u) p y = indirectUtility u p y) ∧
      (LocallyNonsatiated (nonnegOrthant k) (utilityPref u) →
        LocallyNonsatiated (nonnegOrthant k) (utilityPref (HullUtility u))) := by
  refine ⟨hullUtility_continuous hu, hullUtility_monotone hu, hullUtility_quasiconcave hu,
    ?_, hullUtility_locallyNonsatiated hu⟩
  apply (proposition_11_5 (hullUtility_continuous hu) hu).mpr
  intro v
  rw [(proposition_10_10 _).mp ⟨hullUtility_quasiconcave hu, hullUtility_monotone hu⟩ v]
  exact (hullUtility_upperContour hu v).symm

/-- **Proposition 11.7, equation (11.4):** the original regular utility is an attained maximum. -/
theorem proposition_11_7 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) {x : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x)} (u x) := by
  have heq : {v | ∀ p, StrictlyPositive p → v ≤ indirectUtility u p (p ⬝ᵥ x)} =
      {v | ∀ p, StrictlyPositive p →
        ExtendedExpenditure u p v ≤ ((p ⬝ᵥ x : ℝ) : EReal)} := by
    ext v
    exact forall_congr' fun p => forall_congr' fun hp =>
      indirectUtility_ge_iff_extendedExpenditure_le hu hp
        (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) v
  rw [heq]
  exact regular_utility_recovered_maximum hu hq hm hx

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Shephard.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Differentiability and Hicksian demand

Kreps I, Propositions 10.5–10.6, pp. 239–240. Strict positivity of prices gives a
neighborhood where expenditure is finite. Differentiability identifies the unique
minimizer. Conversely, a unique minimizer gives differentiability even when the
utility's upper contour set is nonconvex.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Strictly positive prices remain positive in a neighborhood. -/
theorem eventually_positive_prices {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, StrictlyPositive q := by
  unfold StrictlyPositive
  rw [eventually_all]
  intro i
  exact (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (hp i))

/-- **Proposition 10.5:** differentiability identifies the unique minimizing bundle. -/
theorem proposition_10_5 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v)
    (hd : DifferentiableAt ℝ (fun q => ExpenditureFunction u q v) p) :
    ∃ x, x ∈ HicksianDemand u p v ∧ (∀ y ∈ HicksianDemand u p v, y = x) ∧
      fderiv ℝ (fun q => ExpenditureFunction u q v) p = dualityDotCLM x := by
  obtain ⟨z, hz, hvz⟩ := hv.2
  apply duality_unique_of_differentiable (isClosed_empConstraintSet hu v) ⟨z, hz, hvz.le⟩
  refine ⟨?_, hd⟩
  filter_upwards [eventually_positive_prices hp] with q hq
  exact exp_bddBelow hq v

/-- **Proposition 10.6:** a unique Hicksian bundle is the expenditure gradient. -/
theorem proposition_10_6 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ} (hx : HicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => ExpenditureFunction u q v) (dualityDotCLM x) p :=
  vcost_shephard (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) hp hx

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/DemandContinuity.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Continuity and local boundedness of expenditure minimizers

Kreps I, Proposition 10.3, pp. 236–237. Local compact containment follows directly
from positive prices and a feasible bundle whose utility exceeds the target.
The book's sequential upper condition follows from continuity of utility and
the expenditure value, using the demand correspondence's complete solution set.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Positive prices and admissible utility targets, with the subspace topology. -/
abbrev ExpenditureDomain (u : (Fin k → ℝ) → ℝ) :=
  {z : (Fin k → ℝ) × ℝ // StrictlyPositive z.1 ∧ AdmissibleTarget u z.2}

/-- The Hicksian correspondence on its economic parameter domain. -/
def HicksianCorrespondence (u : (Fin k → ℝ) → ℝ) (z : ExpenditureDomain u) :
    Set (Fin k → ℝ) := HicksianDemand u z.val.1 z.val.2

/-- **Proposition 10.3(a), value part:** fixed-target expenditure is continuous in prices. -/
theorem proposition_10_3a_value (u : (Fin k → ℝ) → ℝ) (v : ℝ) :
    ContinuousOn (fun p => ExpenditureFunction u p v)
      {p : Fin k → ℝ | StrictlyPositive p} := by
  apply (proposition_10_4d u v).continuousOn
  have heq : {p : Fin k → ℝ | StrictlyPositive p} =
      ⋂ i : Fin k, {p : Fin k → ℝ | 0 < p i} := by
    ext p
    simp [StrictlyPositive]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- **Proposition 10.3(a,b), bound:** a fixed compact budget contains all nearby minimizers. -/
theorem hicksian_localCompactBound (u : (Fin k → ℝ) → ℝ) :
    ConsumerDemand.LocalCompactBound (HicksianCorrespondence u) := by
  intro θ
  obtain ⟨z, hz, hvz⟩ := θ.property.2.2
  let p := θ.val.1
  let K := budgetSet p (4 * (p ⬝ᵥ z))
  refine ⟨K, isCompact_budgetSet θ.property.1 _, ?_⟩
  have hprices : ∀ᶠ η : ExpenditureDomain u in 𝓝 θ,
      ∀ i, p i / 2 ≤ η.val.1 i ∧ η.val.1 i ≤ 2 * p i := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun η : ExpenditureDomain u => η.val.1 i) := by fun_prop
    have hpi : 0 < p i := θ.property.1 i
    have hlo := hc.continuousAt.eventually (eventually_gt_nhds (by linarith : p i / 2 < p i))
    have hhi := hc.continuousAt.eventually (eventually_lt_nhds (by linarith : p i < 2 * p i))
    filter_upwards [hlo, hhi] with η hηlo hηhi
    exact ⟨hηlo.le, hηhi.le⟩
  have htarget : ∀ᶠ η : ExpenditureDomain u in 𝓝 θ, η.val.2 < u z :=
    (by fun_prop : Continuous (fun η : ExpenditureDomain u => η.val.2)).continuousAt.eventually
      (eventually_lt_nhds hvz)
  filter_upwards [hprices, htarget] with η hη hv
  intro x hx
  have hopt := hx.2 z ⟨hz, hv.le⟩
  have hlo : p ⬝ᵥ x ≤ 2 * (η.val.1 ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hxi : 0 ≤ x i := hx.1.1 i
    nlinarith [(hη i).1]
  have hhi : η.val.1 ⬝ᵥ z ≤ 2 * (p ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hη i).2 (hz i) |>.trans_eq (by ring)
  exact ⟨hx.1.1, by linarith⟩

/-- The value-function continuity sufficient for the closed-graph part of Proposition 10.3. -/
theorem hicksian_sequentialUpper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (he : Continuous (fun θ : ExpenditureDomain u => ExpenditureFunction u θ.val.1 θ.val.2)) :
    ConsumerDemand.SequentialUpper (HicksianCorrespondence u) := by
  intro θ x θ₀ x₀ hθ hx hmem
  have hx0 : x₀ ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hmem n).1.1)
  have hxu : Tendsto (fun n => u (x n)) atTop (𝓝 (u x₀)) :=
    (hu x₀ hx0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall fun n => (hmem n).1.1⟩)
  have htarget := (by fun_prop : Continuous (fun η : ExpenditureDomain u => η.val.2)).tendsto θ₀
  have hcost : Continuous (fun q : ExpenditureDomain u × (Fin k → ℝ) => q.1.val.1 ⬝ᵥ q.2) := by
    unfold dotProduct
    fun_prop
  have heq : θ₀.val.1 ⬝ᵥ x₀ = ExpenditureFunction u θ₀.val.1 θ₀.val.2 :=
    tendsto_nhds_unique (hcost.continuousAt.tendsto.comp (hθ.prodMk_nhds hx))
      ((he.continuousAt.tendsto.comp hθ).congr fun n =>
        expenditure_eq_of_mem (hmem n))
  refine ⟨⟨hx0, le_of_tendsto_of_tendsto (htarget.comp hθ) hxu
    (Eventually.of_forall fun n => (hmem n).1.2)⟩, ?_⟩
  intro y hy
  rw [heq]
  exact supportFn_le (exp_bddBelow θ₀.property.1 θ₀.val.2) hy

/-- **Proposition 10.3(b), correspondence part:** nonemptiness, the book's upper condition,
and local compact boundedness follow from continuous, locally insatiable utility. -/
theorem proposition_10_3b_demand {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    (∀ θ, (HicksianCorrespondence u θ).Nonempty) ∧
      ConsumerDemand.SequentialUpper (HicksianCorrespondence u) ∧
      ConsumerDemand.LocalCompactBound (HicksianCorrespondence u) :=
  ⟨fun θ => proposition_10_2b hu θ.property.1 θ.property.2,
    hicksian_sequentialUpper hu
      (continuousOn_iff_continuous_domRestrict.mp (proposition_10_3b_value hu hl)),
    hicksian_localCompactBound u⟩

/-- The proof on pp. 236–237: strict quasiconcavity and global insatiability imply
local insatiability at every nonnegative bundle, including boundary bundles. -/
theorem strictlyQuasiconcave_locallyNonsatiated {u : (Fin k → ℝ) → ℝ}
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) (hg : GloballyInsatiable u) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref u) := by
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := hg x hx
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have hc : Continuous (fun a : ℝ => euclidDist (a • x + (1 - a) • y) x) := by
    unfold euclidDist
    fun_prop
  have he := hc.continuousAt.eventually (eventually_lt_nhds
    (show euclidDist ((1 : ℝ) • x + (1 - 1) • y) x < ε by simpa [euclidDist] using hε))
  have hI : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ha, hd⟩ := (hI.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hz : a • x + (1 - a) • y ∈ nonnegOrthant k :=
    convex_nonnegOrthant k hx hy ha.1.le (sub_nonneg.mpr ha.2.le) (by ring)
  refine ⟨_, hz, hd.le, ?_⟩
  apply (representsOn_utilityPref _ u).strict_iff hz hx |>.mpr
  exact hq.2 x hx y hy hne a ha.1 ha.2 (u x) le_rfl hxy.le

/-- **Proposition 10.3(c):** under global insatiability and strict quasiconcavity,
the unique Hicksian selection is continuous on its entire economic domain. -/
theorem proposition_10_3c {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : StrictlyQuasiconcaveOn (nonnegOrthant k) u) (hg : GloballyInsatiable u)
    (s : ExpenditureDomain u → (Fin k → ℝ))
    (hs : ∀ θ, HicksianCorrespondence u θ = {s θ}) : Continuous s := by
  obtain ⟨_, hupper, hbound⟩ := proposition_10_3b_demand hu
    (strictlyQuasiconcave_locallyNonsatiated hq hg)
  have heq : HicksianCorrespondence u = fun θ => {s θ} := funext hs
  rw [heq] at hupper hbound
  exact ConsumerDemand.continuous_of_singleton_correspondence hupper hbound

/-- **Proposition 10.3(a), upper condition:** fixed-target Hicksian demand preserves
sequential limits without a local-insatiability assumption. -/
theorem proposition_10_3a_upper {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (v : ℝ) :
    ConsumerDemand.SequentialUpper
      (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) := by
  intro p x p₀ x₀ hp hx hmem
  have hx0 : x₀ ∈ nonnegOrthant k := (exp_isClosed_nonnegOrthant k).mem_of_tendsto hx
    (Eventually.of_forall fun n => (hmem n).1.1)
  have hxu : Tendsto (fun n => u (x n)) atTop (𝓝 (u x₀)) :=
    (hu x₀ hx0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall fun n => (hmem n).1.1⟩)
  have he : Continuous (fun p : {p : Fin k → ℝ // StrictlyPositive p} =>
      ExpenditureFunction u p.val v) :=
    continuousOn_iff_continuous_domRestrict.mp (proposition_10_3a_value u v)
  have hcost : Continuous
      (fun q : {p : Fin k → ℝ // StrictlyPositive p} × (Fin k → ℝ) => q.1.val ⬝ᵥ q.2) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply i).comp continuous_snd)
  have heq : p₀.val ⬝ᵥ x₀ = ExpenditureFunction u p₀.val v :=
    tendsto_nhds_unique (hcost.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
      ((he.continuousAt.tendsto.comp hp).congr fun n => expenditure_eq_of_mem (hmem n))
  refine ⟨⟨hx0, le_of_tendsto_of_tendsto tendsto_const_nhds hxu
    (Eventually.of_forall fun n => (hmem n).1.2)⟩, ?_⟩
  intro y hy
  rw [heq]
  exact supportFn_le (exp_bddBelow p₀.property v) hy

/-- **Proposition 10.3(a):** at an admissible fixed target, demand is nonempty,
sequentially upper semicontinuous and locally contained in a compact set. -/
theorem proposition_10_3a_demand {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {v : ℝ} (hv : AdmissibleTarget u v) :
    (∀ p : {p : Fin k → ℝ // StrictlyPositive p}, (HicksianDemand u p.val v).Nonempty) ∧
      ConsumerDemand.SequentialUpper
        (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) ∧
      ConsumerDemand.LocalCompactBound
        (fun p : {p : Fin k → ℝ // StrictlyPositive p} => HicksianDemand u p.val v) := by
  refine ⟨fun p => proposition_10_2b hu p.property hv, proposition_10_3a_upper hu v, ?_⟩
  let f : {p : Fin k → ℝ // StrictlyPositive p} → ExpenditureDomain u :=
    fun p => ⟨(p.val, v), p.property, hv⟩
  have hf : Continuous f := by fun_prop
  intro p
  obtain ⟨K, hK, hb⟩ := hicksian_localCompactBound u (f p)
  exact ⟨K, hK, hf.continuousAt.tendsto.eventually hb⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/JacksonRecovery.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Jackson's expenditure–utility correspondence

Kreps I, Proposition 10.17 and condition (10.7), pp. 253–254. Jackson's condition is
equivalent to continuity of the utility constructed in equation (10.6). The contraction
argument treats zero coordinates explicitly. Primitive normalized utility assumptions
generate the candidate expenditure system and Jackson's condition; the two constructions
are inverse. Existence, normalization, exact target range, expenditure equivalence and
uniqueness hold for finite and infinite upper utility bounds alike.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Jackson's condition (10.7), writing the higher target as `w = v + ε`. -/
def JacksonCondition (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v ∈ I, 0 < v → ∀ w ∈ I, v < w →
    x ∈ RecoveredContour (fun p => e p w) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a • x ∈ RecoveredContour (fun p => e p v)

/-- **Proposition 10.17, sufficiency:** Jackson's condition gives lower semicontinuity,
including consumption bundles with zero coordinates. -/
theorem candidateUtility_lowerSemicontinuous {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (hJ : JacksonCondition e I) :
    LowerSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) := by
  intro x r hr
  by_cases hr0 : r < 0
  · exact Eventually.of_forall fun y => hr0.trans_le
      ((candidateUtility_greatest h y.property).2 (candidateValues_zero h y.property))
  obtain ⟨v, hrv, hvu⟩ := exists_between hr
  obtain ⟨w, hvw, hwu⟩ := exists_between hvu
  have hv0 : 0 < v := (le_of_not_gt hr0).trans_lt hrv
  have hux := (candidateUtility_greatest h x.property).1
  have hvI := h.downward _ hux.1 ⟨hv0.le, hvu.le⟩
  have hwI := h.downward _ hux.1 ⟨(hv0.trans hvw).le, hwu.le⟩
  have hxw : x.val ∈ RecoveredContour (fun p => e p w) := by
    rw [← candidateUtility_contour h hwI]
    exact ⟨x.property, hwu.le⟩
  obtain ⟨a, ha0, ha1, ha⟩ := hJ x.val x.property v hvI hv0 w hwI hvw hxw
  have hnear : ∀ᶠ y : nonnegOrthant k in 𝓝 x, a • x.val ≤ y.val := by
    change ∀ᶠ y : nonnegOrthant k in 𝓝 x, ∀ i, a * x.val i ≤ y.val i
    rw [eventually_all]
    intro i
    by_cases hz : x.val i = 0
    · exact Eventually.of_forall fun y => by simpa [hz] using y.property i
    · have hxi : 0 < x.val i := lt_of_le_of_ne (x.property i) (Ne.symm hz)
      have hax : a * x.val i < x.val i := by nlinarith
      have hc : Continuous (fun y : nonnegOrthant k => y.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact (hc.continuousAt.eventually (eventually_gt_nhds hax)).mono fun _ hy => hy.le
  filter_upwards [hnear] with y hy
  exact hrv.trans_le ((candidateUtility_greatest h y.property).2
    ⟨hvI, recoveredSet_upward ha hy⟩)

/-- **Proposition 10.17, necessity:** continuity supplies the common contraction required
by all strictly positive prices simultaneously. -/
theorem candidateUtility_jackson {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I)
    (hu : ContinuousOn (CandidateUtility e I) (nonnegOrthant k)) : JacksonCondition e I := by
  intro x hx v hv _ w hw hvw hxw
  have hxu : w ≤ CandidateUtility e I x :=
    (candidateUtility_greatest h hx).2 ⟨hw, hxw⟩
  obtain ⟨a, ha0, ha1, ha⟩ := finite_scale_down hu (fun _ : Unit => x)
    (fun _ => hx) (fun _ => hvw.trans_le hxu)
  refine ⟨a, ha0, ha1, ?_⟩
  rw [← candidateUtility_contour h hv]
  exact ⟨fun i => mul_nonneg ha0.le (hx i), (ha ()).le⟩

/-- **Proposition 10.17:** the additional condition is equivalent to continuity of the
utility recovered from a regular candidate expenditure function. -/
theorem candidateUtility_continuous_iff_jackson {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    ContinuousOn (CandidateUtility e I) (nonnegOrthant k) ↔ JacksonCondition e I := by
  refine ⟨candidateUtility_jackson h, fun hJ => ?_⟩
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_lower_upperSemicontinuous.mpr
      ⟨candidateUtility_lowerSemicontinuous h hJ, candidateUtility_upperSemicontinuous h⟩)

/-- Normalization at zero follows from strict increase in target utility. -/
theorem candidateUtility_zero {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) : CandidateUtility e I 0 = 0 := by
  have hz : (0 : Fin k → ℝ) ∈ nonnegOrthant k := fun _ => le_rfl
  have hu := (candidateUtility_greatest h hz).1
  apply le_antisymm ?_ ((candidateUtility_greatest h hz).2 (candidateValues_zero h hz))
  by_contra hn
  have hs := h.target_strictMono 1 (fun _ => one_pos) h.zero_mem hu.1 (lt_of_not_ge hn)
  have hb := hu.2.2 1 (fun _ => one_pos)
  simp only [h.zero 1 (fun _ => one_pos), dotProduct_zero] at hs hb
  exact (not_le_of_gt hs) hb

/-- Every target is attained by the recovered utility, so its range is exactly the
candidate's interval, including a finite open upper endpoint when applicable. -/
theorem candidateUtility_range {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    (CandidateUtility e I) '' nonnegOrthant k = I := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (candidateUtility_greatest h hx).1.1
  · intro v hv
    obtain ⟨x, hx, heq, _⟩ := proposition_10_15_attainment (h.price v hv)
      (p := 1) (fun _ => one_pos)
    refine ⟨x, hx.1, le_antisymm ?_ ((candidateUtility_greatest h hx.1).2 ⟨hv, hx⟩)⟩
    by_contra hn
    have hu := (candidateUtility_greatest h hx.1).1
    have hs := h.target_strictMono 1 (fun _ => one_pos) hv hu.1 (lt_of_not_ge hn)
    have hb := hu.2.2 1 (fun _ => one_pos)
    rw [heq] at hb
    exact (not_le_of_gt hs) hb

/-- Uniqueness of recovery on the whole target range follows from the exact contour identity. -/
theorem candidateUtility_unique {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {u : (Fin k → ℝ) → ℝ}
    (hrange : ∀ x ∈ nonnegOrthant k, u x ∈ I)
    (hcontour : ∀ v ∈ I, empConstraintSet u v = RecoveredContour (fun p => e p v))
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = CandidateUtility e I x := by
  have hu := (candidateUtility_greatest h hx).1
  apply le_antisymm
  · apply (candidateUtility_greatest h hx).2
    refine ⟨hrange x hx, ?_⟩
    rw [← hcontour _ (hrange x hx)]
    exact ⟨hx, le_rfl⟩
  · have hm := hu.2
    rw [← hcontour _ hu.1] at hm
    exact hm.2

/-- A locally insatiable utility has no globally best consumption bundle. -/
theorem locallyNonsatiated_globallyInsatiable {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) : GloballyInsatiable u := by
  intro x hx
  obtain ⟨y, hy, _, hyu⟩ := hl x hx 1 zero_lt_one
  exact ⟨y, hy, lt_of_not_ge hyu.2⟩

/-- **Proposition 10.17, utility to expenditure:** primitive normalized utility hypotheses
give every candidate-system assumption on the full admissible target interval. -/
theorem expenditure_candidateSystem {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0) :
    CandidateSystem (expenditure u) {v | AdmissibleTarget u v} := by
  have hg := locallyNonsatiated_globallyInsatiable hl
  have hz : (0 : Fin k → ℝ) ∈ nonnegOrthant k := fun _ => le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hu0.le, ?_⟩
    simpa only [hu0] using hg 0 hz
  · intro v hv
    simpa only [hu0] using hv.1
  · intro v hv w hw
    exact ⟨hu0.symm ▸ hw.1, by
      obtain ⟨x, hx, hvx⟩ := hv.2
      exact ⟨x, hx, hw.2.trans_lt hvx⟩⟩
  · intro v hv
    obtain ⟨x, hx, hvx⟩ := hv.2
    obtain ⟨y, hy, hxy⟩ := hg x hx
    exact ⟨u x, ⟨hv.1.trans hvx.le, y, hy, hxy⟩, hvx⟩
  · intro v _
    exact ⟨proposition_10_3a_value u v, proposition_10_4d u v,
      fun p _ a ha => proposition_10_4a u p v ha,
      fun _ _ hp hpq => proposition_10_4c_prices u hp hpq v⟩
  · intro p hp
    have hc := (proposition_10_3b_value hu hl).comp
      (s := {v | AdmissibleTarget u v})
      (f := fun v : ℝ => (p, v))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hp, hv⟩)
    exact hc
  · intro p hp v hv w hw hvw
    exact proposition_10_4c_utility hu hp hv.1 hw hvw
  · intro p hp
    simpa only [hu0] using proposition_10_4b_zero u hp
  · intro p hp K
    exact proposition_10_4e hu hg hp K

/-- At an admissible target, all positive-price inequalities recover the original regular
utility's upper contour using real-valued expenditure. -/
theorem regular_utility_real_contour {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    {v : ℝ} (hv : AdmissibleTarget u v) :
    empConstraintSet u v = RecoveredContour (fun p => expenditure u p v) := by
  obtain ⟨z, hz, hvz⟩ := hv.2
  have hne : (empConstraintSet u v).Nonempty := ⟨z, hz, hvz.le⟩
  have he : ∀ p, StrictlyPositive p → ExtendedExpenditure u p v = (expenditure u p v : EReal) :=
    fun p hp => supportFnE_eq_coe hne
      (bddBelow_of_subset_nonneg (fun _ hx => hx.1) (fun i => (hp i).le))
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, fun p hp => ?_⟩
    have hc := (regular_utility_contour_recovery hu hq hm v x).mp hx p hp
    rw [he p hp] at hc
    exact EReal.coe_le_coe_iff.mp hc
  · intro hx
    apply (regular_utility_contour_recovery hu hq hm v x).mpr
    intro p hp
    rw [he p hp]
    exact EReal.coe_le_coe_iff.mpr (hx.2 p hp)

/-- **Proposition 10.17, inverse identity:** constructing utility from its expenditure
recovers the original normalized regular utility at every consumption bundle. -/
theorem candidateUtility_of_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    CandidateUtility (expenditure u) {v | AdmissibleTarget u v} x = u x := by
  apply Eq.symm
  apply candidateUtility_unique (expenditure_candidateSystem hu hl hu0) ?_
    (fun _ hv => regular_utility_real_contour hu hq hm hv) hx
  intro y hy
  exact ⟨hm (fun _ => le_rfl) hy hy, locallyNonsatiated_globallyInsatiable hl y hy⟩

/-- **Proposition 10.17, necessity:** every normalized continuous regular utility generates
an expenditure function satisfying Jackson's condition. -/
theorem expenditure_jackson {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0) :
    JacksonCondition (expenditure u) {v | AdmissibleTarget u v} := by
  apply candidateUtility_jackson (expenditure_candidateSystem hu hl hu0)
  exact hu.congr fun x hx => candidateUtility_of_expenditure hu hq hm hl hu0 hx

/-- The constructed utility's admissible targets are exactly the original target interval. -/
theorem candidateUtility_admissible {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (v : ℝ) :
    AdmissibleTarget (CandidateUtility e I) v ↔ v ∈ I := by
  constructor
  · intro hv
    obtain ⟨x, hx, hvx⟩ := hv.2
    have hv0 : 0 ≤ v := by simpa only [candidateUtility_zero h] using hv.1
    exact h.downward _ (candidateUtility_greatest h hx).1.1 ⟨hv0, hvx.le⟩
  · intro hv
    refine ⟨?_, ?_⟩
    · rw [candidateUtility_zero h]
      exact h.nonnegative v hv
    · obtain ⟨w, hw, hvw⟩ := h.no_max v hv
      rw [← candidateUtility_range h] at hw
      obtain ⟨x, hx, heq⟩ := hw
      exact ⟨x, hx, heq.symm ▸ hvw⟩

/-- **Proposition 10.16:** all stated properties of equation (10.6), under primitive
candidate-expenditure assumptions and without Jackson's additional condition. -/
theorem proposition_10_16 {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) :
    (∀ x ∈ nonnegOrthant k,
      IsGreatest (CandidateValues e I x) (CandidateUtility e I x)) ∧
      UpperSemicontinuous (fun x : nonnegOrthant k => CandidateUtility e I x.val) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (CandidateUtility e I) ∧
      MonotoneOn (CandidateUtility e I) (nonnegOrthant k) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref (CandidateUtility e I)) :=
  ⟨fun _ hx => candidateUtility_greatest h hx, candidateUtility_upperSemicontinuous h,
    candidateUtility_quasiconcave h, candidateUtility_monotone h,
    candidateUtility_locallyNonsatiated h⟩

/-- **Proposition 10.17, uniqueness:** a continuous monotone quasiconcave utility with
the required range and expenditure must equal the explicit candidate construction. -/
theorem candidateUtility_unique_of_expenditure {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    (hrange : u '' nonnegOrthant k = I)
    (he : ∀ p, StrictlyPositive p → ∀ v ∈ I, expenditure u p v = e p v)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : u x = CandidateUtility e I x := by
  apply candidateUtility_unique h (fun y hy => hrange ▸ ⟨y, hy, rfl⟩) ?_ hx
  intro v hv
  obtain ⟨z, hz, rfl⟩ := hrange.symm ▸ hv
  have hvA : AdmissibleTarget u (u z) :=
    ⟨hm (fun _ => le_rfl) hz hz, locallyNonsatiated_globallyInsatiable hl z hz⟩
  rw [regular_utility_real_contour hu hq hm hvA]
  ext y
  change (y ∈ nonnegOrthant k ∧ ∀ p, StrictlyPositive p → expenditure u p (u z) ≤ p ⬝ᵥ y) ↔ _
  constructor
  · rintro ⟨hy, hcost⟩
    refine ⟨hy, fun p hp => ?_⟩
    change e p (u z) ≤ p ⬝ᵥ y
    rw [← he p hp _ hv]
    exact hcost p hp
  · rintro ⟨hy, hcost⟩
    refine ⟨hy, fun p hp => ?_⟩
    rw [he p hp _ hv]
    exact hcost p hp

/-- **Proposition 10.17, existence:** every candidate satisfying Jackson's condition generates
a normalized continuous regular utility with exactly its target range and expenditure. -/
theorem proposition_10_17_existence {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : CandidateSystem e I) (hJ : JacksonCondition e I) :
    ∃ u : (Fin k → ℝ) → ℝ,
      ContinuousOn u (nonnegOrthant k) ∧ QuasiconcaveOn ℝ (nonnegOrthant k) u ∧
      MonotoneOn u (nonnegOrthant k) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref u) ∧ u 0 = 0 ∧
      u '' nonnegOrthant k = I ∧
      ∀ p, StrictlyPositive p → ∀ v ∈ I, expenditure u p v = e p v :=
  ⟨CandidateUtility e I, (candidateUtility_continuous_iff_jackson h).mpr hJ,
    candidateUtility_quasiconcave h, candidateUtility_monotone h,
    candidateUtility_locallyNonsatiated h, candidateUtility_zero h,
    candidateUtility_range h, fun _ hp _ hv => candidateUtility_expenditure h hv hp⟩

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Recovery from a candidate indirect utility

Kreps I, Propositions 11.8–11.9 and Problems 11.4–11.5, pp. 272–274 and 287.
The literal all-price contours and attained maximum are connected to the Chapter 10
construction through the inverse income, whose properties are already derived.
Jackson's condition gives continuity, and the additional nonsatiation and exact-range
proofs supply the missing parts of the utility/indirect-utility correspondence.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure Filter Topology

variable {k : ℕ}

/-- **Equation (11.5):** every positive price must make the reference bundle reach the target. -/
def IndirectContour (V : (Fin k → ℝ) → ℝ → ℝ) (v : ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ nonnegOrthant k ∧ ∀ p, StrictlyPositive p → v ≤ V p (p ⬝ᵥ x)}

/-- The supremum-based Chapter 10 construction, identified below with equation (11.6). -/
noncomputable def IndirectRecoveredUtility (V : (Fin k → ℝ) → ℝ → ℝ) : (Fin k → ℝ) → ℝ :=
  CandidateUtility (IncomeInverse V) (Set.Ici 0)

/-- The literal all-price contour equals the contour recovered from inverse income. -/
theorem indirectContour_eq_recovered {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) :
    IndirectContour V v = RecoveredContour (fun p => IncomeInverse V p v) := by
  ext x
  constructor
  · rintro ⟨hx, hcost⟩
    exact ⟨hx, fun p hp => (incomeInverse_le_iff h hp hv
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))).mpr (hcost p hp)⟩
  · rintro ⟨hx, hcost⟩
    exact ⟨hx, fun p hp => (incomeInverse_le_iff h hp hv
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))).mp (hcost p hp)⟩

/-- **Proposition 11.8:** the literal recovered contours are closed, convex and comprehensive. -/
theorem indirectContour_geometry {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) :
    IsClosed (IndirectContour V v) ∧ Convex ℝ (IndirectContour V v) ∧
      ∀ x ∈ IndirectContour V v, ∀ z, x ≤ z → z ∈ IndirectContour V v := by
  rw [indirectContour_eq_recovered h hv]
  exact proposition_10_15_geometry _

/-- **Equation (11.6):** the maximum over all real target levels is attained. -/
theorem indirectRecoveredUtility_greatest {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | x ∈ IndirectContour V v} (IndirectRecoveredUtility V x) := by
  have hs := incomeInverse_candidateSystem h
  have hu := (candidateUtility_greatest hs hx).1
  have hu0 : 0 ≤ IndirectRecoveredUtility V x := hu.1
  refine ⟨?_, ?_⟩
  · change x ∈ IndirectContour V (IndirectRecoveredUtility V x)
    rw [indirectContour_eq_recovered h hu0]
    exact hu.2
  · intro v hv
    by_cases hv0 : 0 ≤ v
    · apply (candidateUtility_greatest hs hx).2
      change x ∈ IndirectContour V v at hv
      rw [indirectContour_eq_recovered h hv0] at hv
      exact ⟨hv0, hv⟩
    · exact (le_of_not_ge hv0).trans hu0

/-- The construction is exactly the supremum expression printed in equation (11.6). -/
theorem indirectRecoveredUtility_eq_sSup {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IndirectRecoveredUtility V x = sSup {v | x ∈ IndirectContour V v} :=
  (indirectRecoveredUtility_greatest h hx).csSup_eq.symm

/-- **Proposition 11.8:** recovered utility never exceeds candidate utility on a budget. -/
theorem indirectRecoveredUtility_budget_bound {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ}
    {x : Fin k → ℝ} (hx : x ∈ budgetSet p y) : IndirectRecoveredUtility V x ≤ V p y := by
  have hu := (indirectRecoveredUtility_greatest h hx.1).1.2 p hp
  have hc : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1 i)
  exact hu.trans ((h.income_strictMono p hp).monotoneOn hc (hc.trans hx.2) hx.2)

/-- **Proposition 11.8:** separation gives an affordable bundle attaining candidate utility. -/
theorem indirectRecoveredUtility_attainment {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ walrasianDemand (IndirectRecoveredUtility V) p y,
      IndirectRecoveredUtility V x = V p y := by
  have hv := candidateIndirect_nonnegative h hp hy
  have hs := incomeInverse_candidateSystem h
  obtain ⟨x, hx, hcost, _⟩ := proposition_10_15_attainment (hs.price (V p y) hv) hp
  rw [incomeInverse_value h hp hy] at hcost
  have hb : x ∈ budgetSet p y := ⟨hx.1, hcost.le⟩
  have hval : V p y ≤ IndirectRecoveredUtility V x :=
    (candidateUtility_greatest hs hx.1).2 ⟨hv, hx⟩
  have heq := le_antisymm (indirectRecoveredUtility_budget_bound h hp hb) hval
  exact ⟨x, ⟨hb, fun z hz => (indirectRecoveredUtility_budget_bound h hp hz).trans heq.ge⟩,
    heq⟩

/-- **Proposition 11.8:** the constructed utility generates the original indirect utility. -/
theorem indirectRecoveredUtility_indirect {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : indirectUtility (IndirectRecoveredUtility V) p y = V p y := by
  obtain ⟨x, hx, hval⟩ := indirectRecoveredUtility_attainment h hp hy
  exact (indirectUtility_eq_of_mem hx).trans hval

/-- **Proposition 11.8:** the full regularity, attained maximum and exact value recovery. -/
theorem proposition_11_8 {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    (∀ v, 0 ≤ v → IsClosed (IndirectContour V v) ∧ Convex ℝ (IndirectContour V v) ∧
      ∀ x ∈ IndirectContour V v, ∀ z, x ≤ z → z ∈ IndirectContour V v) ∧
    (∀ x ∈ nonnegOrthant k, IsGreatest {v | x ∈ IndirectContour V v}
      (IndirectRecoveredUtility V x)) ∧
    UpperSemicontinuous (fun x : nonnegOrthant k => IndirectRecoveredUtility V x.val) ∧
    QuasiconcaveOn ℝ (nonnegOrthant k) (IndirectRecoveredUtility V) ∧
    MonotoneOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
      ∃ x ∈ walrasianDemand (IndirectRecoveredUtility V) p y,
        IndirectRecoveredUtility V x = V p y) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
      indirectUtility (IndirectRecoveredUtility V) p y = V p y) :=
  ⟨fun _ hv => indirectContour_geometry h hv, fun _ hx => indirectRecoveredUtility_greatest h hx,
    candidateUtility_upperSemicontinuous (incomeInverse_candidateSystem h),
    candidateUtility_quasiconcave (incomeInverse_candidateSystem h),
    candidateUtility_monotone (incomeInverse_candidateSystem h),
    fun _ hp _ hy => indirectRecoveredUtility_attainment h hp hy,
    fun _ hp _ hy => indirectRecoveredUtility_indirect h hp hy⟩

/-- Intermediate weak form of Jackson's condition, with positive target and weak conclusion. -/
def WeakIndirectJacksonCondition (V : (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v, 0 < v → ∀ ε, 0 < ε →
    (∀ p, StrictlyPositive p → v + ε ≤ V p (p ⬝ᵥ x)) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ p, StrictlyPositive p → v ≤ V p (a * (p ⬝ᵥ x))

/-- **Proposition 11.9, necessity:** continuous primitive utility implies Jackson's condition.
Local nonsatiation is not needed for this implication. -/
theorem indirectJackson_weak_necessary {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : WeakIndirectJacksonCondition (indirectUtility u) := by
  intro x hx v _ ε hε hcost
  have hxu : v + ε ≤ HullUtility u x := by
    have hc := (hull_mem_iff_indirectUtility hu (v + ε) hx).mpr hcost
    rw [hullUtility_upperContour hu] at hc
    exact hc.2
  have hbetter : v < HullUtility u x := by linarith
  obtain ⟨a, ha0, ha1, ha⟩ := finite_scale_down (hullUtility_continuous hu)
    (fun _ : Unit => x) (fun _ => hx) (fun _ => hbetter)
  refine ⟨a, ha0, ha1, fun p hp => ?_⟩
  have hax : a • x ∈ nonnegOrthant k := fun i => mul_nonneg ha0.le (hx i)
  have hc : a • x ∈ ComprehensiveConvexHull (empConstraintSet u v) := by
    rw [hullUtility_upperContour hu]
    exact ⟨hax, (ha ()).le⟩
  simpa only [dotProduct_smul, smul_eq_mul] using
    (hull_mem_iff_indirectUtility hu v hax).mp hc p hp

/-- Jackson's candidate indirect-utility condition is exactly its inverse-expenditure condition. -/
theorem indirectJackson_iff {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    WeakIndirectJacksonCondition V ↔ JacksonCondition (IncomeInverse V) (Set.Ici 0) := by
  constructor
  · intro hJ x hx v _ hv w hw hvw hcontour
    rw [← indirectContour_eq_recovered h hw] at hcontour
    obtain ⟨a, ha0, ha1, ha⟩ := hJ x hx v hv (w - v) (sub_pos.mpr hvw)
      (fun p hp => by simpa only [add_sub_cancel] using hcontour.2 p hp)
    refine ⟨a, ha0, ha1, ?_⟩
    rw [← indirectContour_eq_recovered h hv.le]
    exact ⟨fun i => mul_nonneg ha0.le (hx i), fun p hp => by
      simpa only [dotProduct_smul, smul_eq_mul] using ha p hp⟩
  · intro hJ x hx v hv ε hε hcost
    have hw : 0 ≤ v + ε := by linarith
    have hc : x ∈ RecoveredContour (fun p => IncomeInverse V p (v + ε)) := by
      rw [← indirectContour_eq_recovered h hw]
      exact ⟨hx, hcost⟩
    obtain ⟨a, ha0, ha1, ha⟩ := hJ x hx v hv.le hv (v + ε) hw (by linarith) hc
    rw [← indirectContour_eq_recovered h hv.le] at ha
    exact ⟨a, ha0, ha1, fun p hp => by
      simpa only [dotProduct_smul, smul_eq_mul] using ha.2 p hp⟩

/-- **Proposition 11.9 and Problem 11.4:** Jackson's condition precisely gives continuity
of the utility recovered from a candidate indirect utility. -/
theorem recovered_continuous_iff_weakJackson {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ↔ WeakIndirectJacksonCondition V :=
  (candidateUtility_continuous_iff_jackson (incomeInverse_candidateSystem h)).trans
    (indirectJackson_iff h).symm

/-- **Problem 11.5:** recovery also supplies local nonsatiation, the zero normalization and
the exact unbounded target range, completing the missing regularity and range obligations. -/
theorem problem_11_5_recovered_properties {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (IndirectRecoveredUtility V)) ∧
      IndirectRecoveredUtility V 0 = 0 ∧
      (IndirectRecoveredUtility V) '' nonnegOrthant k = Set.Ici 0 :=
  ⟨candidateUtility_locallyNonsatiated (incomeInverse_candidateSystem h),
    candidateUtility_zero (incomeInverse_candidateSystem h),
    candidateUtility_range (incomeInverse_candidateSystem h)⟩

/-- **Equation (11.7):** every nonnegative target, a strict slack, and a single contraction
that leaves utility strictly above the target at every positive price (Kreps I, p. 274). -/
def IndirectJacksonCondition (V : (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v, 0 ≤ v → ∀ ε, 0 < ε →
    (∀ p, StrictlyPositive p → v + ε ≤ V p (p ⬝ᵥ x)) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ p, StrictlyPositive p → v < V p (a * (p ⬝ᵥ x))

/-- The strict, zero-inclusive printed condition is equivalent to the intermediate weak one. -/
theorem indirectJackson_iff_weak {V : (Fin k → ℝ) → ℝ → ℝ} :
    IndirectJacksonCondition V ↔ WeakIndirectJacksonCondition V := by
  constructor
  · intro h x hx v hv ε hε hcost
    obtain ⟨a, ha0, ha1, ha⟩ := h x hx v hv.le ε hε hcost
    exact ⟨a, ha0, ha1, fun p hp => (ha p hp).le⟩
  · intro h x hx v hv ε hε hcost
    obtain ⟨a, ha0, ha1, ha⟩ := h x hx (v + ε / 2) (by linarith)
      (ε / 2) (by linarith) (fun p hp => by linarith [hcost p hp])
    exact ⟨a, ha0, ha1, fun p hp => by linarith [ha p hp]⟩

/-- **Proposition 11.9, necessity:** continuous primitive utility implies the exact strict
condition (11.7), including target zero. Local nonsatiation is not needed here. -/
theorem proposition_11_9_necessary {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : IndirectJacksonCondition (indirectUtility u) :=
  indirectJackson_iff_weak.mpr (indirectJackson_weak_necessary hu)

/-- **Proposition 11.9 and Problem 11.4:** the exact condition (11.7) is necessary and
sufficient for continuity of recovered utility (Kreps I, pp. 274, 287). -/
theorem proposition_11_9 {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ↔ IndirectJacksonCondition V :=
  (recovered_continuous_iff_weakJackson h).trans indirectJackson_iff_weak.symm

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Completing the indirect-utility correspondence

Kreps I, Problem 11.5, p. 287. The normalized unbounded range used in Proposition
11.8 is made explicit. Primitive continuous locally nonsatiated utility produces a
candidate indirect utility; the recovery satisfies the missing nonsatiation condition.
For monotone quasiconcave utility, the two constructions are inverse on consumption
bundles. The entire nonnegative target range and zero normalization are included.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure

variable {k : ℕ}

/-- Normalized unbounded primitive utility generates the candidate indirect-utility properties. -/
theorem candidateIndirect_of_utility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    (hunbounded : ∀ B : ℝ, ∃ x ∈ nonnegOrthant k, B < u x) :
    CandidateIndirect (indirectUtility u) := by
  refine ⟨indirectUtility_continuousOn_nonnegative hu, ?_, ?_, ?_, ?_,
    indirectUtility_quasiconvex_nonnegative hu, ?_, ?_⟩
  · intro p hp y hy z _ hyz
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hy hyz
  · intro p q hp hq hpq y hy
    exact proposition_3_D_3_ii_prices hu hp hq hpq hy
  · intro p q hp hpq y hy
    exact indirectUtility_strict_prices hu hl hp hpq hy
  · intro p y _ _ a ha
    exact proposition_3_D_3_i u p y ha
  · intro p hp
    exact (exp_indirectUtility_zero_wealth u hp).trans hu0
  · intro p hp B
    obtain ⟨x, hx, hBx⟩ := hunbounded B
    refine ⟨p ⬝ᵥ x, Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (hx i)), ?_⟩
    exact hBx.trans_le (le_indirectUtility hu hp ⟨hx, le_rfl⟩)

/-- **Problem 11.5:** recovery followed by indirect utility is the identity, with all
regularity, normalization, exact range and local nonsatiation proved from the candidate. -/
theorem problem_11_5_forward {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    (hJ : IndirectJacksonCondition V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
      MonotoneOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (IndirectRecoveredUtility V) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref (IndirectRecoveredUtility V)) ∧
      IndirectRecoveredUtility V 0 = 0 ∧
      (IndirectRecoveredUtility V) '' nonnegOrthant k = Set.Ici 0 ∧
      ∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
        indirectUtility (IndirectRecoveredUtility V) p y = V p y := by
  have hr := problem_11_5_recovered_properties h
  exact ⟨(proposition_11_9 h).mpr hJ,
    candidateUtility_monotone (incomeInverse_candidateSystem h),
    candidateUtility_quasiconcave (incomeInverse_candidateSystem h),
    hr.1, hr.2.1, hr.2.2, fun _ hp _ hy => indirectRecoveredUtility_indirect h hp hy⟩

/-- **Problem 11.5:** indirect utility followed by recovery returns the original continuous
monotone quasiconcave utility, with the normalization and unbounded range made explicit. -/
theorem problem_11_5_reverse {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u)
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    (hunbounded : ∀ B : ℝ, ∃ x ∈ nonnegOrthant k, B < u x) :
    CandidateIndirect (indirectUtility u) ∧ IndirectJacksonCondition (indirectUtility u) ∧
      ∀ x ∈ nonnegOrthant k, IndirectRecoveredUtility (indirectUtility u) x = u x := by
  have h := candidateIndirect_of_utility hu hl hu0 hunbounded
  refine ⟨h, proposition_11_9_necessary hu, fun x hx => ?_⟩
  have hrec := indirectRecoveredUtility_greatest h hx
  have horig := proposition_11_7 hu hm hq hx
  exact le_antisymm (horig.2 hrec.1.2) (hrec.2 ⟨hx, horig.1⟩)

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixME.lean
at commit 1d3b13b. Only namespace, imports, documentation and layout are adapted.

# The implicit function theorem

MWG, Mathematical Appendix, Section M.E, pp. 940-943, the part on the implicit function theorem.

The book writes the system (M.E.1) as `f(x; q) = 0` with `N` endogenous variables `x` and `M`
parameters `q`. Here `f : X × Q → F` with `x` first, for Banach spaces `X`, `Q`, `F` (in the book
`X = F = ℝ^N`, `Q = ℝ^M`); the partial derivatives are `D_x f = f' ∘ inl` and
`D_q f = f' ∘ inr`, and the full-rank condition (M.E.2) is invertibility of `D_x f`.

* **Definition M.E.1**: `LocallySolvable` (neighbourhoods `A'`, `B'` and a unique implicit
  function `η : B' → A'`).
* **Theorem M.E.1** and (M.E.3): `theorem_M_E_1` (strictly differentiable `f`; continuous
  differentiability implies this) gives local solvability and
  `Dη(q̄) = -[D_x f]⁻¹ D_q f`; `theorem_M_E_1_contDiff` gives the book's continuously
  differentiable implicit function from a `C¹` system. Both are bridges to Mathlib's
  `HasStrictFDerivAt.implicitFunctionOfProdDomain` and `ContDiffAt.implicitFunction`.
* The one-variable formula `dη/dq = -(∂f/∂q)/(∂f/∂x)` and the inverse function theorem as the
  special case `f(x, q) = φ(x) - q`.
* **Definition M.E.2** (regular systems). **Theorem M.E.2** (transversality) needs Sard's
  theorem and is OPEN.
-/

namespace Kreps.ClassicDemandTheory.ClassicalDemand

open Filter Topology

variable {X Q F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Definition M.E.1** (MWG, p. 941). The system `f(x; q) = 0` can be locally solved at
`(x̄, q̄)` for `x` as a function of `q`: there are open balls `A'` around `x̄` and `B'` around `q̄`
and a function `η` with `η(q̄) = x̄` such that for each `q ∈ B'`, `η(q)` is the unique `x ∈ A'`
with `f(x; q) = 0`. -/
def LocallySolvable (f : X × Q → F) (x : X) (q : Q) (η : Q → X) : Prop :=
  η q = x ∧ ∃ ε > 0, ∃ δ > 0, ∀ q' ∈ Metric.ball q δ,
    η q' ∈ Metric.ball x ε ∧ f (η q', q') = 0 ∧
      ∀ x' ∈ Metric.ball x ε, f (x', q') = 0 → x' = η q'

/-- The swapped system `(q, x) ↦ f(x; q)`. -/
def swapSystem (f : X × Q → F) : Q × X → F := fun z => f (z.2, z.1)

omit [CompleteSpace X] [CompleteSpace Q] [CompleteSpace F] in
/-- The derivative of the swapped system. -/
theorem hasStrictFDerivAt_swapSystem {f : X × Q → F} {f' : X × Q →L[ℝ] F} {x : X} {q : Q}
    (hf : HasStrictFDerivAt f f' (x, q)) :
    HasStrictFDerivAt (swapSystem f)
      (f'.comp ((ContinuousLinearMap.snd ℝ Q X).prod (ContinuousLinearMap.fst ℝ Q X))) (q, x) :=
  HasStrictFDerivAt.comp (f := fun z : Q × X => (z.2, z.1)) (q, x) hf
    (hasStrictFDerivAt_snd.prodMk hasStrictFDerivAt_fst)

omit [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedSpace ℝ F]
  [CompleteSpace F] in
/-- Local solvability from the eventual characterization `f(z) = 0 ⟺ η(z₂) = z₁` near
`(x̄, q̄)` and continuity of `η` at `q̄`. -/
theorem locallySolvable_of_eventually {f : X × Q → F} {x : X} {q : Q} {η : Q → X}
    (hη : η q = x) (hc : ContinuousAt η q)
    (hiff : ∀ᶠ z in 𝓝 (x, q), f z = 0 ↔ η z.2 = z.1) : LocallySolvable f x q η := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hiff
  have hcont : ∀ᶠ q' in 𝓝 q, η q' ∈ Metric.ball x r := by
    rw [← hη]
    exact hc.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨δ0, hδ0, hδb⟩ := Metric.eventually_nhds_iff.mp hcont
  refine ⟨hη, r, hr, min δ0 r, lt_min hδ0 hr, fun q' hq' => ?_⟩
  rw [Metric.mem_ball] at hq'
  have hq1 : dist q' q < δ0 := hq'.trans_le (min_le_left _ _)
  have hq2 : dist q' q < r := hq'.trans_le (min_le_right _ _)
  have hηq := hδb hq1
  refine ⟨hηq, ?_, fun x' hx' hfx => ?_⟩
  · have hz : dist (η q', q') (x, q) < r := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hηq) hq2
    exact (hball hz).mpr rfl
  · have hz : dist (x', q') (x, q) < r := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hx') hq2
    exact ((hball hz).mp hfx).symm

/-- **Theorem M.E.1 (implicit function theorem)** (MWG, p. 941) with (M.E.3) (p. 942). If `f`
is strictly differentiable at `(x̄, q̄)` (e.g. continuously differentiable), `f(x̄; q̄) = 0` and
`D_x f(x̄; q̄)` is invertible (M.E.2), then the system can be locally solved at `(x̄, q̄)` by an
implicit function `η` that is differentiable at `q̄` with
`Dη(q̄) = -[D_x f(x̄; q̄)]⁻¹ D_q f(x̄; q̄)`. -/
theorem theorem_M_E_1 {f : X × Q → F} {f' : X × Q →L[ℝ] F} {x : X} {q : Q}
    (hf : HasStrictFDerivAt f f' (x, q)) (h0 : f (x, q) = 0)
    (hinv : (f'.comp (ContinuousLinearMap.inl ℝ X Q)).IsInvertible) :
    ∃ η : Q → X, LocallySolvable f x q η ∧
      HasStrictFDerivAt η (-(f'.comp (ContinuousLinearMap.inl ℝ X Q)).inverse.comp
        (f'.comp (ContinuousLinearMap.inr ℝ X Q))) q := by
  have hg := hasStrictFDerivAt_swapSystem hf
  set g' := f'.comp ((ContinuousLinearMap.snd ℝ Q X).prod (ContinuousLinearMap.fst ℝ Q X))
  have hinr :
      g'.comp (ContinuousLinearMap.inr ℝ Q X) = f'.comp (ContinuousLinearMap.inl ℝ X Q) := by
    ext v; simp [g']
  have hinl :
      g'.comp (ContinuousLinearMap.inl ℝ Q X) = f'.comp (ContinuousLinearMap.inr ℝ X Q) := by
    ext v; simp [g']
  have hinv' : (g'.comp (ContinuousLinearMap.inr ℝ Q X)).IsInvertible := by rwa [hinr]
  set η := hg.implicitFunctionOfProdDomain hinv'
  have hd := hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv'
  rw [hinr, hinl] at hd
  have hηq : η q = x := eq_of_tendsto_nhds (hg.tendsto_implicitFunctionOfProdDomain hinv')
  refine ⟨η, locallySolvable_of_eventually hηq hd.continuousAt ?_, hd⟩
  have hiff := hg.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv'
  have hswap : Tendsto (fun z : X × Q => (z.2, z.1)) (𝓝 (x, q)) (𝓝 (q, x)) :=
    (continuous_snd.prodMk continuous_fst).tendsto (x, q)
  filter_upwards [hswap.eventually hiff] with z hz
  simpa [swapSystem, h0] using hz

/-- **Theorem M.E.1** (MWG, p. 941), continuously differentiable form: if `f` is `C¹` at
`(x̄, q̄)` (`C^n`, `n ≥ 1`), `f(x̄; q̄) = 0` and `D_x f` is invertible there, the system is locally
solvable by an implicit function that is itself `C^n` at `q̄`. -/
theorem theorem_M_E_1_contDiff {f : X × Q → F} {x : X} {q : Q} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f (x, q)) (hn : n ≠ 0) (h0 : f (x, q) = 0)
    (hinv : ((fderiv ℝ f (x, q)).comp (ContinuousLinearMap.inl ℝ X Q)).IsInvertible) :
    ∃ η : Q → X, LocallySolvable f x q η ∧ ContDiffAt ℝ n η q := by
  have hg : ContDiffAt ℝ n (swapSystem f) (q, x) :=
    hf.comp (q, x) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hstrict := hf.hasStrictFDerivAt hn
  have hgd := hasStrictFDerivAt_swapSystem hstrict
  have hfd : fderiv ℝ (swapSystem f) (q, x) =
      (fderiv ℝ f (x, q)).comp
        ((ContinuousLinearMap.snd ℝ Q X).prod (ContinuousLinearMap.fst ℝ Q X)) :=
    hgd.hasFDerivAt.fderiv
  have hinr : (fderiv ℝ (swapSystem f) (q, x)).comp (ContinuousLinearMap.inr ℝ Q X) =
      (fderiv ℝ f (x, q)).comp (ContinuousLinearMap.inl ℝ X Q) := by
    rw [hfd]; ext v; simp
  have hinv' : ((fderiv ℝ (swapSystem f) (q, x)).comp
      (ContinuousLinearMap.inr ℝ Q X)).IsInvertible := by rwa [hinr]
  set η := hg.implicitFunction hn hinv'
  have hηq : η q = x := hg.implicitFunction_apply_self hn hinv'
  have hcd : ContDiffAt ℝ n η q := hg.contDiffAt_implicitFunction hn hinv'
  refine ⟨η, locallySolvable_of_eventually hηq (hcd.continuousAt) ?_, hcd⟩
  have hiff := hg.eventually_apply_eq_iff_implicitFunction hn hinv'
  have hswap : Tendsto (fun z : X × Q => (z.2, z.1)) (𝓝 (x, q)) (𝓝 (q, x)) :=
    (continuous_snd.prodMk continuous_fst).tendsto (x, q)
  filter_upwards [hswap.eventually hiff] with z hz
  simpa [swapSystem, h0] using hz

/-- **Section M.E** (MWG, p. 942). With one endogenous variable and one parameter, (M.E.3)
reads `dη(q̄)/dq = -(∂f/∂q)/(∂f/∂x)`. -/
theorem implicit_function_one_variable {f : ℝ × ℝ → ℝ} {fx fq x q : ℝ}
    (hf : HasStrictFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight fx +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight fq) (x, q)) (h0 : f (x, q) = 0)
    (hfx : fx ≠ 0) :
    ∃ η : ℝ → ℝ, LocallySolvable f x q η ∧ HasDerivAt η (-(fq / fx)) q := by
  set f' := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight fx +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight fq
  have hx : f'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) fx := by
    ext; simp [f']
  have hq : f'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) fq := by
    ext; simp [f']
  set A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) fx
  have hAeq : A = (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 fx hfx) :
      ℝ →L[ℝ] ℝ) := by
    ext; simp [A]
  have hinv : (f'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)).IsInvertible := by
    rw [hx, hAeq]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨η, hloc, hd⟩ := theorem_M_E_1 hf h0 hinv
  refine ⟨η, hloc, ?_⟩
  have hd' := hd.hasFDerivAt.hasDerivAt
  convert hd' using 1
  rw [hx, hq, hAeq, ContinuousLinearMap.inverse_equiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul]
  field_simp

/-- **Section M.E** (MWG, p. 942): the inverse function theorem as the special case
`f(x, q) = φ(x) - q` with `M = N`. If `φ` is strictly differentiable at `x̄` with invertible
derivative `φ'`, there is a local inverse `η` near `q̄ = φ(x̄)` with `φ(η(q)) = q`, unique near
`x̄`, and `Dη(q̄) = φ'⁻¹`. -/
theorem inverse_function_theorem_M_E {φ : X → X} {φ' : X →L[ℝ] X} {x : X}
    (hφ : HasStrictFDerivAt φ φ' x) (hinv : φ'.IsInvertible) :
    ∃ η : X → X, LocallySolvable (fun z : X × X => φ z.1 - z.2) x (φ x) η ∧
      HasStrictFDerivAt η φ'.inverse (φ x) := by
  have hf : HasStrictFDerivAt (fun z : X × X => φ z.1 - z.2)
      (φ'.comp (ContinuousLinearMap.fst ℝ X X) - ContinuousLinearMap.snd ℝ X X) (x, φ x) :=
    (hφ.comp (x, φ x) hasStrictFDerivAt_fst).sub hasStrictFDerivAt_snd
  have hx : (φ'.comp (ContinuousLinearMap.fst ℝ X X) - ContinuousLinearMap.snd ℝ X X).comp
      (ContinuousLinearMap.inl ℝ X X) = φ' := by
    ext v; simp
  have hq : (φ'.comp (ContinuousLinearMap.fst ℝ X X) - ContinuousLinearMap.snd ℝ X X).comp
      (ContinuousLinearMap.inr ℝ X X) = -ContinuousLinearMap.id ℝ X := by
    ext v; simp
  obtain ⟨η, hloc, hd⟩ := theorem_M_E_1 hf (by simp) (by rwa [hx])
  refine ⟨η, hloc, ?_⟩
  rw [hx, hq] at hd
  convert hd using 1
  ext v
  simp

/-- **Definition M.E.2** (MWG, p. 943). The system `f(·; q̄) = 0` is regular at `q̄` if
(M.E.2) holds at every solution: `f(x; q̄) = 0` implies that `D_x f(x; q̄)` is invertible. -/
def RegularSystemAt (f : X × Q → F) (q : Q) : Prop :=
  ∀ x, f (x, q) = 0 → ((fderiv ℝ f (x, q)).comp (ContinuousLinearMap.inl ℝ X Q)).IsInvertible

end Kreps.ClassicDemandTheory.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The implicit-function theorem on the book's open domains

Kreps I, Proposition A7.1, p. 534. The partial derivative in the second variable is
represented as a continuous linear map. Its invertibility is the coordinate-free
form of nonsingularity of the displayed square matrix. The resulting open sets lie
inside the original domains and the implicit function is continuously differentiable
throughout its smaller open domain.
-/

namespace Kreps.ClassicDemandTheory

open Filter Topology

/-- **Proposition A7.1:** a nonsingular partial derivative gives a locally unique `C¹`
implicit function on open subsets of the original parameter and unknown domains. -/
theorem proposition_A7_1 {m n : ℕ} {A : Set (Fin m → ℝ)} {B : Set (Fin n → ℝ)}
    (hA : IsOpen A) (hB : IsOpen B) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : a ∈ A) (hb : b ∈ B) {F : ((Fin m → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ)}
    (hF : ContDiffOn ℝ 1 F (A ×ˢ B))
    (hinv : ((fderiv ℝ F (a, b)).comp
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin n → ℝ))).IsInvertible) :
    ∃ (A' : Set (Fin m → ℝ)) (B' : Set (Fin n → ℝ)) (φ : (Fin m → ℝ) → (Fin n → ℝ)),
      IsOpen A' ∧ IsOpen B' ∧ A' ⊆ A ∧ B' ⊆ B ∧ a ∈ A' ∧ b ∈ B' ∧
      φ a = b ∧ ContDiffOn ℝ 1 φ A' ∧
      ∀ a' ∈ A', φ a' ∈ B' ∧ F (a', φ a') = F (a, b) ∧
        ∀ b' ∈ B', F (a', b') = F (a, b) → b' = φ a' := by
  have hf : ContDiffAt ℝ 1 F (a, b) :=
    hF.contDiffAt ((hA.prod hB).mem_nhds ⟨ha, hb⟩)
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let φ := hf.implicitFunction hone hinv
  have hφ : φ a = b := hf.implicitFunction_apply_self hone hinv
  have hcd : ContDiffAt ℝ 1 φ a := hf.contDiffAt_implicitFunction hone hinv
  have heq : ∀ᶠ z in 𝓝 (a, b), F z = F (a, b) ↔ φ z.1 = z.2 :=
    hf.eventually_apply_eq_iff_implicitFunction hone hinv
  have hdom : A ×ˢ B ∈ 𝓝 (a, b) := (hA.prod hB).mem_nhds ⟨ha, hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (heq.and hdom)
  let B' := Metric.ball b r
  have hb' : b ∈ B' := Metric.mem_ball_self hr
  have hBsub : B' ⊆ B := by
    intro b' hb'
    have hdist : dist (a, b') (a, b) < r := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist b' b)]
      exact hb'
    exact (hball hdist).2.2
  obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (le_refl 1) (by norm_num)
  have hφB : φ ⁻¹' B' ∈ 𝓝 a := by
    apply hcd.continuousAt.preimage_mem_nhds
    rw [hφ]
    exact Metric.ball_mem_nhds b hr
  have hsmall : U ∩ A ∩ Metric.ball a r ∩ φ ⁻¹' B' ∈ 𝓝 a :=
    inter_mem (inter_mem (inter_mem hU (hA.mem_nhds ha)) (Metric.ball_mem_nhds a hr)) hφB
  obtain ⟨A', hAsub, hAo, ha'⟩ := mem_nhds_iff.mp hsmall
  refine ⟨A', B', φ, hAo, Metric.isOpen_ball, fun a' ha' => (hAsub ha').1.1.2,
    hBsub, ha', hb', hφ, hcdU.mono (fun a' ha' => (hAsub ha').1.1.1), ?_⟩
  intro a' ha'
  have hsmall' := hAsub ha'
  have haq : dist a' a < r := hsmall'.1.2
  have hφq : φ a' ∈ B' := hsmall'.2
  refine ⟨hφq, ?_, ?_⟩
  · have hdist : dist (a', φ a') (a, b) < r := by
      rw [Prod.dist_eq]
      exact max_lt haq hφq
    exact (hball hdist).1.mpr rfl
  · intro b' hbq hFq
    have hdist : dist (a', b') (a, b) < r := by
      rw [Prod.dist_eq]
      exact max_lt haq hbq
    exact ((hball hdist).1.mp hFq).symm

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Compact linear minimization without convexity

Selected proofs copied from MWGProduction/Cost.lean at repository commit 1d3b13b.
Only imports, namespace and documentation are adapted. These prove the general
optimization facts needed in Kreps I, Sections 11.1 and 11.5.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {n : ℕ}

/-- Adapted supporting result from MWG Production, dot_nonneg_of_nonneg. -/
theorem dot_nonneg_of_nonneg {w z : Fin n → ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ w ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)

/-- Adapted supporting result from MWG Production, bddBelow_of_subset_nonneg. -/
theorem bddBelow_of_subset_nonneg {V : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z})
    {w : Fin n → ℝ} (hw : 0 ≤ w) : BddBelow ((fun z => w ⬝ᵥ z) '' V) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact dot_nonneg_of_nonneg hw (hV hz)⟩

/-- Adapted supporting result from MWG Production, vcost_mono. -/
theorem vcost_mono {V V' : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z}) (hsub : V' ⊆ V)
    (hne : V'.Nonempty) {w : Fin n → ℝ} (hw : 0 ≤ w) : supportFn V w ≤ supportFn V' w :=
  csInf_le_csInf (bddBelow_of_subset_nonneg hV hw) (hne.image _) (Set.image_mono hsub)

/-- Adapted supporting result from MWG Production, supportFn_hasFDerivAt_of_compact. -/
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

/-- Adapted supporting result from MWG Production, vcost_shephard. -/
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

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Local demand identities without a global convexity assumption

Kreps I, Section 11.1 and Proposition 11.12, pp. 258–261 and 280–281.
Local single-valuedness is stated as equality of the complete demand correspondence
with the singleton containing the selected bundle. These statements require neither
global uniqueness nor convexity of preferences. The derivative of expenditure follows
from the nonconvex compact-envelope theorem.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- A unique Hicksian bundle gives the derivative of expenditure, without convexity. -/
theorem expenditure_derivative_of_singleton {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ} (hx : hicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => expenditure u q v) (dualityDotCLM x) p :=
  vcost_shephard (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) hp hx

/-- **Section 11.1:** Roy's identity in a form valid even at zero marginal utility of income.
The ratio form follows when that marginal utility is nonzero (p. 263). -/
theorem roys_identity_local {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y) {x : Fin k → ℝ}
    (hx : walrasianDemand u p y = {x})
    {Dv : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ}
    (hDv : HasFDerivAt (fun z : (Fin k → ℝ) × ℝ => indirectUtility u z.1 z.2) Dv (p, y)) :
    (∀ i, Dv (Pi.single i 1, 0) + Dv (0, 1) * x i = 0) ∧
      (Dv (0, 1) ≠ 0 → ∀ i, x i = -(Dv (Pi.single i 1, 0) / Dv (0, 1))) := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  have hxm : x ∈ walrasianDemand u p y := by rw [hx]; rfl
  set v := indirectUtility u p y with hv
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hpy.1 hpy.2
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨x, hxm.1.1, (indirectUtility_eq_of_mem hxm).le⟩
  have hhs : hicksianDemand u p v = {x} := by
    rw [← equation_3_E_4_right hr hu hl hpy.1 hpy.2.le]
    exact hx
  have he := expenditure_derivative_of_singleton hu hpy.1 hhs
  have heq : expenditure u p v = y := equation_3_E_1_left hr hu hl hpy.1 hpy.2.le
  have hpair := (hasFDerivAt_id p).prodMk he
  have hd' : HasFDerivAt (fun z : (Fin k → ℝ) × ℝ => indirectUtility u z.1 z.2)
      Dv (p, expenditure u p v) := by rw [heq]; exact hDv
  have hchain := hd'.comp p hpair
  have hconst : (fun q => indirectUtility u q (expenditure u q v)) =ᶠ[𝓝 p] fun _ => v := by
    filter_upwards [relations_eventually_strictlyPositive hpy.1] with q hq
    exact equation_3_E_1_right hu hq hv0 hne
  have hz : HasFDerivAt (fun q => indirectUtility u q (expenditure u q v)) 0 p :=
    (hasFDerivAt_const (𝕜 := ℝ) v p).congr_of_eventuallyEq hconst
  have hzero := hchain.unique hz
  have hcross : ∀ i, Dv (Pi.single i 1, 0) + Dv (0, 1) * x i = 0 := by
    intro i
    have h := congrArg (fun f : (Fin k → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, dualityDotCLM_apply, dotProduct_single, mul_one,
      zero_apply] at h
    have hsplit : ((Pi.single i 1 : Fin k → ℝ), x i) =
        (Pi.single i 1, 0) + x i • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at h
    linarith
  refine ⟨hcross, fun hn i => ?_⟩
  have h := hcross i
  field_simp
  linarith

/-- **Section 11.1:** the Slutsky equation under local uniqueness of both demand functions. -/
theorem slutsky_equation_local {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ z : (Fin k → ℝ) × ℝ in 𝓝 (p, y), walrasianDemand u z.1 z.2 = {d z.1 z.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    HasFDerivAt h
      (D.comp ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod (dualityDotCLM (d p y)))) p := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  set v := indirectUtility u p y with hv
  have hd0 := hd.self_of_nhds
  have hdp : d p y ∈ walrasianDemand u p y := by rw [hd0]; rfl
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hpy.1 hpy.2
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨d p y, hdp.1.1, (indirectUtility_eq_of_mem hdp).le⟩
  have hhs : hicksianDemand u p v = {d p y} := by
    rw [← equation_3_E_4_right hr hu hl hpy.1 hpy.2.le]
    exact hd0
  have he := expenditure_derivative_of_singleton hu hpy.1 hhs
  have heq : expenditure u p v = y := equation_3_E_1_left hr hu hl hpy.1 hpy.2.le
  have hpair := (hasFDerivAt_id p).prodMk he
  have hd' : HasFDerivAt (Function.uncurry d) D (p, expenditure u p v) := by
    rw [heq]
    exact hD
  have hchain := hd'.comp p hpair
  apply hchain.congr_of_eventuallyEq
  have ht : Tendsto (fun q => (q, expenditure u q v)) (𝓝 p) (𝓝 (p, y)) := by
    rw [← heq]
    exact hpair.continuousAt.tendsto
  filter_upwards [ht.eventually hd, hh, relations_eventually_strictlyPositive hpy.1]
    with q hdq hhq hq
  have hid := equation_3_E_4_left hr hu hl hq hv0 hne
  rw [hdq, hhq] at hid
  exact Set.singleton_injective hid

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity of locally unique Marshallian demand

Kreps I, Proposition 3.3 as used in Proposition 11.1, pp. 262–265. The proof pulls
back the established Chapter 3 upper-hemicontinuity theorem through a continuous
price-income map. Clipping is only an auxiliary device outside the local economic
domain; near the positive base point it is exactly the identity.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- Ambient and subtype formulations of the consumer optimum have exactly the same members. -/
theorem walrasianDemand_mem_iff_native (u : (Fin k → ℝ) → ℝ)
    (p : ConsumerDemand.PositivePrices k) (y : ℝ≥0)
    (x : ConsumerDemand.NonnegativeOrthant k) :
    x.val ∈ walrasianDemand u p.val y ↔
      x ∈ ConsumerDemand.MarshallianDemand (fun z => u z.val) p y := by
  constructor
  · intro hx
    exact ⟨hx.1.2, fun z hz => hx.2 z.val ⟨z.property, hz⟩⟩
  · intro hx
    exact ⟨⟨x.property, hx.1⟩, fun z hz => hx.2 ⟨z, hz.1⟩ hz.2⟩

/-- Continuity of primitive utility and local singleton demand imply continuity of the selection. -/
theorem local_demand_continuousAt {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q}) : ContinuousAt s a := by
  let φ : ((Fin k → ℝ) × ℝ) → ConsumerDemand.PriceIncome k := fun q =>
    (⟨fun i => max (q.1 i) (a.1 i / 2), fun i =>
      lt_of_lt_of_le (half_pos (ha.1 i)) (le_max_right _ _)⟩, Real.toNNReal q.2)
  have hφ : Continuous φ := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (((continuous_apply i).comp continuous_fst).max continuous_const)
    · exact continuous_real_toNNReal.comp continuous_snd
  have hφeq : ∀ᶠ q in 𝓝 a, (φ q).1.val = q.1 ∧ ((φ q).2 : ℝ) = q.2 := by
    have hprices : ∀ᶠ q in 𝓝 a, ∀ i, a.1 i / 2 < q.1 i := by
      rw [eventually_all]
      intro i
      exact (((continuous_apply i).comp continuous_fst).continuousAt.eventually
        (eventually_gt_nhds (half_lt_self (ha.1 i))))
    have hincome : ∀ᶠ q in 𝓝 a, 0 < q.2 :=
      continuous_snd.continuousAt.eventually (eventually_gt_nhds ha.2)
    filter_upwards [hprices, hincome] with q hq hqy
    refine ⟨funext (fun i => max_eq_left (hq i).le), ?_⟩
    simp only [φ, Real.toNNReal_of_nonneg hqy.le, NNReal.coe_mk]
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.property)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U : Set (ConsumerDemand.NonnegativeOrthant k) :=
    {x | x.val ∈ Metric.ball (s a) ε}
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hbase : ConsumerDemand.MarshallianDemand (fun x => u x.val) (φ a).1 (φ a).2 ⊆ U := by
    intro x hx
    have hx' := (walrasianDemand_mem_iff_native u (φ a).1 (φ a).2 x).mpr hx
    rw [hφeq.self_of_nhds.1, hφeq.self_of_nhds.2, hs.self_of_nhds] at hx'
    change dist x.val (s a) < ε
    rw [Set.mem_singleton_iff.mp hx', dist_self]
    exact hε
  have hnear := (ConsumerDemand.marshallianDemand_upperHemicontinuous hu').forall_isOpen
    (φ a) U hU hbase
  have hpull := hφ.continuousAt.eventually hnear
  filter_upwards [hpull, hφeq, hs] with q hq heq hsq
  have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hsq]; rfl
  have hnative : (⟨s q, hx.1.1⟩ : ConsumerDemand.NonnegativeOrthant k) ∈
      ConsumerDemand.MarshallianDemand (fun x => u x.val) (φ q).1 (φ q).2 := by
    apply (walrasianDemand_mem_iff_native u (φ q).1 (φ q).2 _).mp
    rw [heq.1, heq.2]
    exact hx
  exact hq hnative

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Differentiating optimized values by feasible repairs

Support for Kreps I, Proposition 11.1, pp. 262–266. Equal first-order lower and upper
bounds determine the derivative. Strict differentiability controls objective differences
at two moving endpoints, although neither endpoint need itself be differentiable.
A vanishing differentiable factor times a continuous factor has the expected derivative.
The final theorem packages the two feasible budget repairs used in the economic proof.
These are generic support lemmas; the primitive consumer assumptions are separate.
-/

open Filter Topology Asymptotics
namespace Kreps.ClassicDemandTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two local bounds with the same value and derivative determine the middle derivative. -/
theorem hasFDerivAt_of_eventually_between {f lo hi : E → ℝ} {a : E} {L : E →L[ℝ] ℝ}
    (hl : HasFDerivAt lo L a) (hh : HasFDerivAt hi L a)
    (hl0 : lo a = f a) (hh0 : hi a = f a)
    (hlo : ∀ᶠ t in 𝓝 a, lo t ≤ f t) (hhi : ∀ᶠ t in 𝓝 a, f t ≤ hi t) :
    HasFDerivAt f L a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hl' := hl.isLittleO.bound hε
  have hh' := hh.isLittleO.bound hε
  filter_upwards [hl', hh', hlo, hhi] with t hlt hht hlot hhit
  rw [Real.norm_eq_abs, abs_le] at hlt hht ⊢
  rw [hl0] at hlt
  rw [hh0] at hht
  constructor <;> linarith

/-- Strict differentiability differentiates a difference along two moving endpoints,
provided their difference is differentiable. Neither endpoint must be differentiable. -/
theorem strictFDerivAt_moving_difference {u : F → ℝ} {D : F →L[ℝ] ℝ}
    {x : F} (hu : HasStrictFDerivAt u D x) {y z : E → F} {a : E}
    (hy : Tendsto y (𝓝 a) (𝓝 x)) (hz : Tendsto z (𝓝 a) (𝓝 x))
    (hy0 : y a = x) (hz0 : z a = x) {A : E →L[ℝ] F}
    (hd : HasFDerivAt (fun t => y t - z t) A a) :
    HasFDerivAt (fun t => u (y t) - u (z t)) (D.comp A) a := by
  have hb : (fun t => y t - z t) =O[𝓝 a] (fun t => t - a) := by
    simpa [hy0, hz0] using hd.isBigO_sub
  have hr := (hu.isLittleO.comp_tendsto (hy.prodMk_nhds hz)).trans_isBigO hb
  have hl := (D.hasFDerivAt.comp a hd).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert hr.add hl using 1
  ext t
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hy0, hz0, sub_self,
    map_zero, sub_zero]
  ring

/-- Only continuity of the second factor is needed when the differentiable first factor vanishes. -/
theorem hasFDerivAt_mul_continuous_zero {g h : E → ℝ} {a : E} {L : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g L a) (hg0 : g a = 0) (hh : ContinuousAt h a) :
    HasFDerivAt (fun t => g t * h t) ((h a) • L) a := by
  have hb : (fun t => g t) =O[𝓝 a] (fun t => ‖t - a‖) := by
    simpa [hg0] using hg.isBigO_sub.norm_right
  have hh' : (fun t => h t - h a) =o[𝓝 a] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hh.tendsto.sub_const (h a))
  have he : (fun t => g t * (h t - h a)) =o[𝓝 a] (fun t => t - a) := by
    apply IsLittleO.of_norm_right
    simpa only [mul_one] using hb.mul_isLittleO hh'
  have hl := (hg.const_mul (h a)).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert he.add hl using 1
  ext t
  simp only [hg0, zero_mul, mul_zero, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- Matching first-order feasible repairs prove an optimized value derivative, without
assuming differentiability of the optimizing selection. -/
theorem optimalValue_hasFDerivAt_of_repairs {u : F → ℝ} {D : F →L[ℝ] ℝ}
    {x : F} (hu : HasStrictFDerivAt u D x) {v : E → ℝ} {a : E}
    {lo y hi : E → F} {A : E →L[ℝ] F} (hv0 : v a = u x)
    (hlo0 : lo a = x) (hlo : HasFDerivAt lo A a)
    (hy : Tendsto y (𝓝 a) (𝓝 x)) (hhi : Tendsto hi (𝓝 a) (𝓝 x))
    (hy0 : y a = x) (hhi0 : hi a = x)
    (hd : HasFDerivAt (fun t => y t - hi t) A a)
    (hlower : ∀ᶠ t in 𝓝 a, u (lo t) ≤ v t)
    (hupper : ∀ᶠ t in 𝓝 a, v t ≤ u (y t) - u (hi t) + v a) :
    HasFDerivAt v (D.comp A) a := by
  apply hasFDerivAt_of_eventually_between
    (lo := fun t => u (lo t)) (hi := fun t => u (y t) - u (hi t) + v a)
  · exact (hlo0 ▸ hu.hasFDerivAt).comp a hlo
  · exact (strictFDerivAt_moving_difference hu hy hhi hy0 hhi0 hd).add_const (v a)
  · rw [hlo0, hv0]
  · simp [hy0, hhi0]
  · exact hlower
  · exact hupper

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Envelope estimates on a closed consumption domain

Kreps I, Proposition 11.1, pp. 262–266. Continuously differentiable utility on a convex
consumption domain has a strict first-order estimate along pairs within that domain.
The proof uses Mathlib's local mean-value estimate for a continuous derivative field.
Consequently the two feasible budget repairs establish the optimized-value derivative
even at boundary bundles, without assuming an ambient differentiable extension.
-/

namespace Kreps.ClassicDemandTheory
open Filter Topology Asymptotics
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous derivative field on a convex domain gives a strict within-domain estimate. -/
theorem convex_continuousDerivative_strictWithin {s : Set E} (hs : Convex ℝ s)
    {f : E → F} {D : E → E →L[ℝ] F} {x : E}
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (D y) s y) (hc : ContinuousWithinAt D s x) :
    (fun p : E × E => f p.1 - f p.2 - D x (p.1 - p.2)) =o[𝓝[s ×ˢ s] (x,x)]
      (fun p : E × E => p.1 - p.2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  have he : ‖D x - D x‖₊ < e := by
    simpa only [sub_self, nnnorm_zero] using (show (0 : ℝ≥0) < e from hε)
  have hder : ∀ᶠ y in 𝓝[s] x,
      HasFDerivWithinAt (fun z => f z - D x z) (D y - D x) s y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).sub (D x).hasFDerivWithinAt
  obtain ⟨t, ht, hl⟩ :=
    hs.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
      hder (hc.sub continuousWithinAt_const) e he
  apply mem_nhdsWithin_prod_iff.mpr
  refine ⟨t, ht, t, ht, fun p hp => ?_⟩
  have h := (lipschitzOnWith_iff_norm_sub_le.mp hl) hp.1 hp.2
  have heq : f p.1 - D x p.1 - (f p.2 - D x p.2) =
      f p.1 - f p.2 - D x (p.1 - p.2) := by rw [map_sub]; abel
  change ‖f p.1 - f p.2 - D x (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖
  rw [show (e : ℝ) = ε from rfl] at h
  simpa only [heq] using h

/-- C¹ on a convex unique-differentiability domain gives the strict two-point remainder. -/
theorem contDiffOn_strictWithin {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {f : E → F} (hf : ContDiffOn ℝ 1 f s) {x : E} (hx : x ∈ s) :
    (fun p : E × E => f p.1 - f p.2 - fderivWithin ℝ f s x (p.1 - p.2))
      =o[𝓝[s ×ˢ s] (x,x)] (fun p : E × E => p.1 - p.2) :=
  convex_continuousDerivative_strictWithin hs
    (fun y hy => (hf.differentiableOn (by norm_num) y hy).hasFDerivWithinAt)
    (hf.continuousOn_fderivWithin hsu le_rfl x hx)


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Differentiate objective differences along domain-constrained moving endpoints. -/
theorem contDiffOn_moving_difference {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u s) {x : E} (hx : x ∈ s)
    {y z : P → E} {a : P} (hy : Tendsto y (𝓝 a) (𝓝[s] x))
    (hz : Tendsto z (𝓝 a) (𝓝[s] x)) (hy0 : y a = x) (hz0 : z a = x)
    {A : P →L[ℝ] E} (hd : HasFDerivAt (fun t => y t - z t) A a) :
    HasFDerivAt (fun t => u (y t) - u (z t)) ((fderivWithin ℝ u s x).comp A) a := by
  have hb : (fun t => y t - z t) =O[𝓝 a] (fun t => t - a) := by
    simpa [hy0, hz0] using hd.isBigO_sub
  have ht : Tendsto (fun t => (y t, z t)) (𝓝 a) (𝓝[s ×ˢ s] (x,x)) := by
    rw [nhdsWithin_prod_eq]
    exact hy.prodMk hz
  have hr := ((contDiffOn_strictWithin hs hsu hu hx).comp_tendsto ht).trans_isBigO hb
  have hl := ((fderivWithin ℝ u s x).hasFDerivAt.comp a hd).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert hr.add hl using 1
  ext t
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hy0, hz0, sub_self,
    map_zero, sub_zero]
  ring

/-- The closed-domain envelope theorem from two feasible repairs with matching
first-order effects. -/
theorem optimalValue_hasFDerivAt_of_withinRepairs {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u s) {x : E} (hx : x ∈ s)
    {v : P → ℝ} {a : P} {lo y hi : P → E} {A : P →L[ℝ] E} (hv0 : v a = u x)
    (hlo0 : lo a = x) (hlo : HasFDerivAt lo A a) (hlos : Tendsto lo (𝓝 a) (𝓝[s] x))
    (hy : Tendsto y (𝓝 a) (𝓝[s] x)) (hhi : Tendsto hi (𝓝 a) (𝓝[s] x))
    (hy0 : y a = x) (hhi0 : hi a = x)
    (hd : HasFDerivAt (fun t => y t - hi t) A a)
    (hlower : ∀ᶠ t in 𝓝 a, u (lo t) ≤ v t)
    (hupper : ∀ᶠ t in 𝓝 a, v t ≤ u (y t) - u (hi t) + v a) :
    HasFDerivAt v ((fderivWithin ℝ u s x).comp A) a := by
  have hconst : Tendsto (fun _ : P => x) (𝓝 a) (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hx⟩
  have hlow := contDiffOn_moving_difference hs hsu hu hx hlos hconst hlo0 rfl
    (hlo.sub_const x)
  have hlow' : HasFDerivAt (fun t => u (lo t)) ((fderivWithin ℝ u s x).comp A) a := by
    simpa only [sub_add_cancel] using hlow.add_const (u x)
  apply hasFDerivAt_of_eventually_between hlow'
    ((contDiffOn_moving_difference hs hsu hu hx hy hhi hy0 hhi0 hd).add_const (v a))
  · rw [hlo0, hv0]
  · simp [hy0, hhi0]
  · exact hlower
  · exact hupper

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two budget repairs in the indirect-utility envelope proof

Kreps I, Proposition 11.1, pp. 262–269, especially equation (11.1). The old bundle
is repaired to the new budget, and the new optimum is repaired to the old budget,
by changing one initially consumed good. The optimizer need only be continuous.
The derivative of primitive utility is taken within the nonnegative orthant, including
boundary optima; no smooth extension outside the consumption set is assumed.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Adjust one coordinate so that the resulting bundle spends exactly the given income. -/
noncomputable def CoordinateBudgetRepair (p : Fin k → ℝ) (y : ℝ) (x : Fin k → ℝ)
    (j : Fin k) : Fin k → ℝ := x + ((y - p ⬝ᵥ x) / p j) • (Pi.single j 1 : Fin k → ℝ)

/-- An already exhausted budget needs no repair. -/
theorem coordinateBudgetRepair_self {p x : Fin k → ℝ} {y : ℝ} (h : p ⬝ᵥ x = y)
    (j : Fin k) : CoordinateBudgetRepair p y x j = x := by
  simp [CoordinateBudgetRepair, h]

/-- A nonzero price makes the repaired budget bind exactly. -/
theorem coordinateBudgetRepair_expenditure {p : Fin k → ℝ} (y : ℝ) (x : Fin k → ℝ)
    (j : Fin k) (hp : p j ≠ 0) : p ⬝ᵥ CoordinateBudgetRepair p y x j = y := by
  simp only [CoordinateBudgetRepair, dotProduct_add, dotProduct_smul, dotProduct_single,
    mul_one, smul_eq_mul]
  rw [div_mul_cancel₀ _ hp]
  ring

/-- Only the repaired coordinate needs a new nonnegativity check. -/
theorem coordinateBudgetRepair_nonnegative {p x : Fin k → ℝ} {y : ℝ} {j : Fin k}
    (hx : x ∈ nonnegOrthant k) (hj : 0 ≤ CoordinateBudgetRepair p y x j j) :
    CoordinateBudgetRepair p y x j ∈ nonnegOrthant k := by
  intro i
  by_cases hi : i = j
  · subst i
    exact hj
  · simpa [CoordinateBudgetRepair, Pi.single_apply, hi] using hx i

/-- The first-order budget discrepancy: additional income less the old bundle's price effect. -/
noncomputable def BudgetDiscrepancy (x : Fin k → ℝ) : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ _ _ - (dualityDotCLM x).comp (ContinuousLinearMap.fst ℝ _ _)

/-- A price displacement times a continuous optimizing bundle has its expected derivative. -/
theorem price_change_dot_hasFDerivAt {a : (Fin k → ℝ) × ℝ}
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ} (hs : ContinuousAt s a) :
    HasFDerivAt (fun q => (q.1 - a.1) ⬝ᵥ s q)
      ((dualityDotCLM (s a)).comp (ContinuousLinearMap.fst ℝ _ _)) a := by
  have hi (i : Fin k) : HasFDerivAt (fun q => (q.1 i - a.1 i) * s q i)
      ((s a i) • ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ))) a := by
    apply hasFDerivAt_mul_continuous_zero
    · exact (((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp a
        (hasFDerivAt_fst (𝕜 := ℝ) (p := a))).sub_const _)
    · exact sub_self _
    · exact (continuous_apply i).continuousAt.comp hs
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  convert hsum using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro q
    simp [ContinuousLinearMap.comp_apply, dualityDotCLM_apply, dotProduct]

/-- The nonnegative orthant has unique within-domain derivatives, including its boundary. -/
theorem uniqueDiffOn_nonnegOrthant (k : ℕ) : UniqueDiffOn ℝ (nonnegOrthant k) := by
  simpa [nonnegOrthant, Set.pi] using
    (UniqueDiffOn.univ_pi (fun _ : Fin k => uniqueDiffOn_Ici (0 : ℝ)))

set_option maxHeartbeats 600000 in
-- The two repair derivatives elaborate several nested continuous-linear-map compositions.
/-- **Proposition 11.1:** local singleton demand and C¹ primitive utility give the full
indirect-utility derivative without differentiating demand (Kreps I, pp. 262–269). -/
theorem proposition_11_1 {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (j : Fin k) (hj : 0 < s a j) :
    HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((fderivWithin ℝ u (nonnegOrthant k) (s a)).comp
        (((a.1 j)⁻¹ • BudgetDiscrepancy (s a)).smulRight
          (Pi.single j 1 : Fin k → ℝ))) a := by
  have hsa : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  have hbudget := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hsa
  have hsc := local_demand_continuousAt hu.continuousOn ha hs
  let lo := fun q : (Fin k → ℝ) × ℝ => CoordinateBudgetRepair q.1 q.2 (s a) j
  let hi := fun q : (Fin k → ℝ) × ℝ => CoordinateBudgetRepair a.1 a.2 (s q) j
  let A : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ) :=
    ((a.1 j)⁻¹ • BudgetDiscrepancy (s a)).smulRight ((Pi.single j 1 : Fin k → ℝ))
  have hlo0 : lo a = s a := coordinateBudgetRepair_self hbudget j
  have hhi0 : hi a = s a := coordinateBudgetRepair_self hbudget j
  have hn : HasFDerivAt (fun q : (Fin k → ℝ) × ℝ => q.2 - q.1 ⬝ᵥ s a)
      (BudgetDiscrepancy (s a)) a :=
    hasFDerivAt_snd.sub ((duality_hasFDerivAt_dot_left (s a) a.1).comp a hasFDerivAt_fst)
  have hn0 : a.2 - a.1 ⬝ᵥ s a = 0 := by rw [hbudget]; ring
  have hinv : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => (q.1 j)⁻¹) a :=
    (((continuous_apply j).comp continuous_fst).continuousAt.inv₀ (ha.1 j).ne')
  have hdlo := (hasFDerivAt_mul_continuous_zero hn hn0 hinv).smul_const
    (Pi.single j 1 : Fin k → ℝ)
  have hlo : HasFDerivAt lo A a := by
    simpa only [lo, CoordinateBudgetRepair, div_eq_mul_inv] using hdlo.const_add (s a)
  have hhi : ContinuousAt hi a := by
    have hc : ContinuousAt (fun q => (a.2 - a.1 ⬝ᵥ s q) / a.1 j) a := by
      simpa only [Function.comp_def, dualityDotCLM_apply, Pi.sub_apply] using
        ((continuousAt_const (y := a.2)).sub
          ((dualityDotCLM a.1).continuous.continuousAt.comp hsc)).div_const (a.1 j)
    exact hsc.add (hc.smul (continuousAt_const (y := (Pi.single j 1 : Fin k → ℝ))))
  have hdom : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 a, PWDomain q.1 q.2 := by
    have hp := continuous_fst.continuousAt.eventually (relations_eventually_strictlyPositive ha.1)
    have hy := continuous_snd.continuousAt.eventually (eventually_gt_nhds ha.2)
    exact hp.and hy
  have hbs : ∀ᶠ q in 𝓝 a, q.1 ⬝ᵥ s q = q.2 := by
    filter_upwards [hs] with q hq
    have hmem : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    exact proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hmem
  have hdiff : HasFDerivAt (fun q => s q - hi q) A a := by
    have hg := ((hasFDerivAt_snd.sub_const a.2).sub (price_change_dot_hasFDerivAt hsc))
    have hd := (hg.const_mul (a.1 j)⁻¹).smul_const ((Pi.single j 1 : Fin k → ℝ))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hbs] with q hq
    ext i
    simp only [hi, CoordinateBudgetRepair, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sub_dotProduct, hq, div_eq_mul_inv]
    ring
  have hloPos : ∀ᶠ q in 𝓝 a, 0 < lo q j :=
    ((continuous_apply j).continuousAt.comp hlo.continuousAt).eventually
      (eventually_gt_nhds (by simpa only [Function.comp_apply, hlo0] using hj))
  have hhiPos : ∀ᶠ q in 𝓝 a, 0 < hi q j :=
    ((continuous_apply j).continuousAt.comp hhi).eventually
      (eventually_gt_nhds (by simpa only [Function.comp_apply, hhi0] using hj))
  have hlos : ∀ᶠ q in 𝓝 a, lo q ∈ nonnegOrthant k := by
    filter_upwards [hloPos] with q hq
    exact coordinateBudgetRepair_nonnegative hsa.1.1 hq.le
  have hys : ∀ᶠ q in 𝓝 a, s q ∈ nonnegOrthant k := by
    filter_upwards [hs] with q hq
    have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    exact hx.1.1
  have hhis : ∀ᶠ q in 𝓝 a, hi q ∈ nonnegOrthant k := by
    filter_upwards [hys, hhiPos] with q hq hpos
    exact coordinateBudgetRepair_nonnegative hq hpos.le
  apply optimalValue_hasFDerivAt_of_withinRepairs
    (convex_nonnegOrthant k) (uniqueDiffOn_nonnegOrthant k) hu hsa.1.1
    (v := fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
    (lo := lo) (y := s) (hi := hi) (indirectUtility_eq_of_mem hsa) hlo0 hlo
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hlo0] using hlo.continuousAt.tendsto, hlos⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨hsc.tendsto, hys⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hhi0] using hhi.tendsto, hhis⟩)
    rfl hhi0 hdiff
  · filter_upwards [hdom, hloPos] with q hq hlq
    apply le_indirectUtility hu.continuousOn hq.1
    exact ⟨coordinateBudgetRepair_nonnegative hsa.1.1 hlq.le,
      (coordinateBudgetRepair_expenditure q.2 (s a) j (hq.1 j).ne').le⟩
  · filter_upwards [hs, hhiPos] with q hq hhq
    have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hq]; rfl
    have hfeas : hi q ∈ budgetSet a.1 a.2 :=
      ⟨coordinateBudgetRepair_nonnegative hx.1.1 hhq.le,
        (coordinateBudgetRepair_expenditure a.2 (s q) j (ha.1 j).ne').le⟩
    have hupper := hsa.2 (hi q) hfeas
    rw [indirectUtility_eq_of_mem hx, indirectUtility_eq_of_mem hsa]
    linarith

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Marginal income value, budget multipliers, and Roy's identity

Kreps I, Proposition 11.1 and Corollaries 11.2–11.3, pp. 262–269. These wrappers
derive differentiability from C¹ utility on the orthant, local nonsatiation and local
uniqueness. Demand differentiability and convex preferences are not assumed. The
cross-multiplied Roy identity includes zero marginal utility of income; its ratio form
requires a nonzero denominator, as the discussion on p. 263 explicitly recognizes.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Positive income and budget exhaustion imply that at least one good is consumed. -/
theorem exists_positive_consumption {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2) {x : Fin k → ℝ}
    (hx : x ∈ walrasianDemand u a.1 a.2) : ∃ j, 0 < x j := by
  by_contra hn
  push Not at hn
  have hz : x = 0 := funext fun j => le_antisymm (hn j) (hx.1.1 j)
  have hb := proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  rw [hz, dotProduct_zero] at hb
  linarith [ha.2]

/-- A locally unique complete correspondence admits a local single-valued selection. -/
theorem singleton_selection_of_locally_unique {a : (Fin k → ℝ) × ℝ}
    {u : (Fin k → ℝ) → ℝ}
    (h : ∀ᶠ q in 𝓝 a, ∃! x, x ∈ walrasianDemand u q.1 q.2) :
    ∃ s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q} := by
  classical
  let s := fun q : (Fin k → ℝ) × ℝ =>
    if hq : ∃! x, x ∈ walrasianDemand u q.1 q.2 then hq.choose else 0
  refine ⟨s, ?_⟩
  filter_upwards [h] with q hq
  rw [Set.eq_singleton_iff_unique_mem]
  simpa only [s, dite_eq_left hq] using hq.choose_spec

/-- **Proposition 11.1, primitive existence form:** local unique solutions imply an actual
joint derivative of indirect utility, including boundary optima. -/
theorem indirectUtility_differentiableAt_of_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (h : ∀ᶠ q in 𝓝 a, ∃! x, x ∈ walrasianDemand u q.1 q.2) :
    DifferentiableAt ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  obtain ⟨s, hs⟩ := singleton_selection_of_locally_unique h
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  exact (proposition_11_1 hu hl ha hs j hj).differentiableAt

variable {u : (Fin k → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
  (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
  {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
  {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
  (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})

include hu hl ha hs

/-- **Proposition 11.1:** marginal income value is marginal utility per unit price of any
positively consumed good; each price derivative is minus demand times that value. -/
theorem proposition_11_1_partials (j : Fin k) (hj : 0 < s a j) :
    let D := fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a
    let U := fderivWithin ℝ u (nonnegOrthant k) (s a)
    D (0, 1) = U (Pi.single j 1) / a.1 j ∧
      ∀ i, D (Pi.single i 1, 0) = -(U (Pi.single j 1) / a.1 j) * s a i := by
  dsimp only
  rw [(proposition_11_1 hu hl ha hs j hj).fderiv]
  constructor
  · simp [ContinuousLinearMap.comp_apply, BudgetDiscrepancy,
      ContinuousLinearMap.smulRight_apply, dualityDotCLM_apply, div_eq_mul_inv]
    ring
  · intro i
    simp [ContinuousLinearMap.comp_apply, BudgetDiscrepancy,
      ContinuousLinearMap.smulRight_apply, dualityDotCLM_apply, div_eq_mul_inv]
    ring

/-- **Corollary 11.2:** every budget multiplier satisfying complementary slackness on
consumed goods equals the marginal indirect utility of income (Kreps I, p. 262). -/
theorem corollary_11_2 (lam : ℝ)
    (hlam : ∀ j, 0 < s a j →
      fderivWithin ℝ u (nonnegOrthant k) (s a) (Pi.single j 1) = lam * a.1 j) :
    lam = fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  rw [(proposition_11_1_partials hu hl ha hs j hj).1, hlam j hj,
    mul_div_cancel_right₀ _ (ha.1 j).ne']

/-- **Corollary 11.3:** Roy's identity derived from primitive assumptions. The
cross-multiplied equation holds even when marginal utility of income is zero. -/
theorem corollary_11_3 :
    let D := fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a
    (∀ i, D (Pi.single i 1, 0) + D (0, 1) * s a i = 0) ∧
      (D (0, 1) ≠ 0 → ∀ i, s a i = -(D (Pi.single i 1, 0) / D (0, 1))) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  have hf := proposition_11_1_partials hu hl ha hs j hj
  dsimp only at hf ⊢
  refine ⟨fun i => ?_, fun hn i => ?_⟩
  · rw [hf.1, hf.2 i]
    ring
  · rw [hf.1] at hn
    rw [hf.1, hf.2 i, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hn]

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal two-good demand in Problem 11.7

Kreps I, p. 288. The demand `(y/(p₁+2p₂), 2y/(p₁+2p₂))` is generated by
Leontief utility. A second continuous utility generates the same demand while
giving different preferences away from the demand ray. Thus observed demand does
not determine all preferences on the nonnegative orthant.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice

/-- **Problem 11.7:** the exact demand displayed in the book. -/
noncomputable def problem117Demand (p : Fin 2 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  ![y / (p 0 + 2 * p 1), 2 * (y / (p 0 + 2 * p 1))]

/-- A Leontief utility generating the literal demand in Problem 11.7. -/
noncomputable def problem117Utility (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1 / 2)

/-- A different utility with the same maximizing bundles at every positive price. -/
noncomputable def problem117Alternative (x : Fin 2 → ℝ) : ℝ :=
  problem117Utility x - |x 1 - 2 * x 0|

/-- The literal demand spends exactly the available income. -/
theorem problem117_budget {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : problem117Demand p y ∈ budgetSet p y := by
  have hd : 0 < p 0 + 2 * p 1 := by linarith [hp 0, hp 1]
  have hr : 0 ≤ y / (p 0 + 2 * p 1) := div_nonneg hy hd.le
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact hr
    · exact mul_nonneg (by norm_num) hr
  · simp only [dotProduct, Fin.sum_univ_two, problem117Demand, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have he := div_mul_cancel₀ y (ne_of_gt hd)
    nlinarith

/-- Every feasible bundle attaining the ray's utility must be that ray bundle. -/
theorem problem117_unique {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ budgetSet p y)
    (hu : problem117Utility (problem117Demand p y) ≤ problem117Utility x) :
    x = problem117Demand p y := by
  have hd : 0 < p 0 + 2 * p 1 := by linarith [hp 0, hp 1]
  have he := div_mul_cancel₀ y (ne_of_gt hd)
  have hv : problem117Utility (problem117Demand p y) = y / (p 0 + 2 * p 1) := by
    simp [problem117Utility, problem117Demand]
  rw [hv, problem117Utility, le_min_iff] at hu
  have hbudget := hx.2
  simp only [dotProduct, Fin.sum_univ_two] at hbudget
  have h0 : x 0 = y / (p 0 + 2 * p 1) := by nlinarith [hp 0, hp 1]
  have h1 : x 1 = 2 * (y / (p 0 + 2 * p 1)) := by nlinarith [hp 0, hp 1]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Leontief utility is bounded above by its value at the literal demand. -/
theorem problem117_max {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ budgetSet p y) :
    problem117Utility x ≤ problem117Utility (problem117Demand p y) := by
  by_contra h
  have he := problem117_unique hp hx (le_of_lt (lt_of_not_ge h))
  subst x
  exact h le_rfl

/-- **Problem 11.7:** the Leontief utility generates exactly the printed demand. -/
theorem problem_11_7 {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand problem117Utility p y = {problem117Demand p y} := by
  ext x
  change (x ∈ budgetSet p y ∧ ∀ z ∈ budgetSet p y,
    problem117Utility z ≤ problem117Utility x) ↔ x = problem117Demand p y
  constructor
  · intro hx
    exact problem117_unique hp hx.1 (hx.2 _ (problem117_budget hp hy))
  · rintro rfl
    exact ⟨problem117_budget hp hy, fun _ hz => problem117_max hp hz⟩

/-- The alternative utility coincides with Leontief utility on the entire demand ray. -/
theorem problem117_alternative_at_demand (p : Fin 2 → ℝ) (y : ℝ) :
    problem117Alternative (problem117Demand p y) =
      problem117Utility (problem117Demand p y) := by
  simp [problem117Alternative, problem117Demand]

/-- **Problem 11.7:** the second utility generates exactly the same demand. -/
theorem problem117_alternative_demand {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand problem117Alternative p y = {problem117Demand p y} := by
  ext x
  change (x ∈ budgetSet p y ∧ ∀ z ∈ budgetSet p y,
    problem117Alternative z ≤ problem117Alternative x) ↔ x = problem117Demand p y
  have hle (z : Fin 2 → ℝ) : problem117Alternative z ≤ problem117Utility z :=
    sub_le_self _ (abs_nonneg _)
  constructor
  · intro hx
    apply problem117_unique hp hx.1
    rw [← problem117_alternative_at_demand]
    exact (hx.2 _ (problem117_budget hp hy)).trans (hle x)
  · rintro rfl
    refine ⟨problem117_budget hp hy, fun z hz => ?_⟩
    rw [problem117_alternative_at_demand]
    exact (hle z).trans (problem117_max hp hz)

/-- Both utilities in the nonidentification example are continuous on all bundles. -/
theorem problem117_continuous :
    Continuous problem117Utility ∧ Continuous problem117Alternative := by
  have hu : Continuous problem117Utility := by
    unfold problem117Utility
    fun_prop
  refine ⟨hu, ?_⟩
  exact hu.sub (((continuous_apply 1).sub ((continuous_apply 0).const_mul 2)).abs)

/-- Moving slightly along the demand ray proves local nonsatiation for shift-linear utility. -/
theorem locallyNonsatiated_of_ray_shift {u : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ (x : Fin 2 → ℝ) (t : ℝ), u ![x 0 + t, x 1 + 2 * t] = u x + t) :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref u) := by
  intro x hx ε hε
  let t := ε / 4
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨![x 0 + t, x 1 + 2 * t], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact add_nonneg (hx 0) ht.le
    · exact add_nonneg (hx 1) (mul_nonneg (by norm_num) ht.le)
  · unfold euclidDist
    rw [Real.sqrt_le_iff]
    constructor
    · exact hε.le
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [t]
      nlinarith [sq_nonneg ε]
  · change u x ≤ u ![x 0 + t, x 1 + 2 * t] ∧
      ¬ u ![x 0 + t, x 1 + 2 * t] ≤ u x
    rw [hu]
    constructor <;> linarith

/-- Both utilities in Problem 11.7 satisfy local nonsatiation, including at the boundary. -/
theorem problem117_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref problem117Utility) ∧
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref problem117Alternative) := by
  have hu : ∀ (x : Fin 2 → ℝ) (t : ℝ),
      problem117Utility ![x 0 + t, x 1 + 2 * t] = problem117Utility x + t := by
    intro x t
    unfold problem117Utility
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (x 1 + 2 * t) / 2 = x 1 / 2 + t by ring, min_add_add_right]
  refine ⟨locallyNonsatiated_of_ray_shift hu, locallyNonsatiated_of_ray_shift ?_⟩
  intro x t
  unfold problem117Alternative
  rw [hu]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show x 1 + 2 * t - 2 * (x 0 + t) = x 1 - 2 * x 0 by ring]
  ring

/-- The two utilities disagree about preferences at actual nonnegative bundles. -/
theorem problem117_different_preferences :
    (![2, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 ∧
    (![0, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 ∧
    utilityPref problem117Utility ![2, 0] ![0, 0] ∧
    ¬ utilityPref problem117Alternative ![2, 0] ![0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [utilityPref, problem117Utility]
  · norm_num [utilityPref, problem117Alternative, problem117Utility]

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Slutsky matrix under local demand uniqueness

Kreps I, Proposition 11.12, pp. 280–281. The negative-semidefiniteness proof is adapted
from MWGClassicalDemand/RelationsBasic.lean, proposition_3_G_2_ii, commit 1d3b13b,
with its globally defined optimizing selection relaxed to local optimality.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {L : ℕ}

/-- Local Hicksian optimality implies a negative semidefinite derivative matrix. -/
theorem hicksian_derivative_negSemidef (u : (Fin L → ℝ) → ℝ) {ub : ℝ}
    {p : Fin L → ℝ} {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ᶠ q in 𝓝 p, hf q ∈ hicksianDemand u q ub)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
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
  filter_upwards [hcont.eventually hhf, self_mem_nhdsWithin]
    with t ht htpos
  have hlaw := proposition_3_E_4 u hhf.self_of_nhds ht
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


/-- A locally unique Hicksian function is locally the expenditure gradient. Its derivative
is symmetric, without global convexity or global uniqueness of preferences. -/
theorem hicksian_derivative_symmetric {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {v : ℝ} {p : Fin L → ℝ}
    (hp : StrictlyPositive p) {h : (Fin L → ℝ) → (Fin L → ℝ)}
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q v = {h q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt h D p) :
    ∀ i j, jacobian D i j = jacobian D j i := by
  have he : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q v)
      (dualityDotLin (h q)) q := by
    filter_upwards [hh, relations_eventually_strictlyPositive hp] with q hhq hq
    rw [dualityDotLin_apply]
    exact expenditure_derivative_of_singleton hu hq hhq
  have hd : HasFDerivAt (fun q => dualityDotLin (h q)) (dualityDotLin.comp D) p :=
    dualityDotLin.hasFDerivAt.comp p hD
  intro i j
  have hs := second_derivative_symmetric_of_eventually he hd (Pi.single j 1) (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one] at hs
  simpa [jacobian] using hs

/-- **Proposition 11.12:** the Slutsky matrix is negative semidefinite and symmetric.
Only local uniqueness of the demand correspondences is required. Differentiability
of Marshallian demand at the point suffices for the stated matrix conclusions. -/
theorem proposition_11_12 {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L))
    (hl : LocallyNonsatiated (nonnegOrthant L) (utilityPref u))
    {p : Fin L → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction L} {h : (Fin L → ℝ) → (Fin L → ℝ)}
    (hd : ∀ᶠ z : (Fin L → ℝ) × ℝ in 𝓝 (p, y), walrasianDemand u z.1 z.2 = {d z.1 z.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    NegSemidef (slutskyMatrix D (d p y)) ∧
      ∀ i j, slutskyMatrix D (d p y) i j = slutskyMatrix D (d p y) j i := by
  have hs := slutsky_equation_local hu hl hpy hd hh hD
  have hm : ∀ᶠ q in 𝓝 p, h q ∈ hicksianDemand u q (indirectUtility u p y) := by
    filter_upwards [hh] with q hq
    rw [hq]
    rfl
  rw [← jacobian_slutsky_comp D (d p y)]
  exact ⟨hicksian_derivative_negSemidef u hm hs, hicksian_derivative_symmetric hu hpy.1 hh hs⟩

/-- **Section 11.6:** the sign defining compensated substitution is symmetric. -/
theorem compensated_substitutes_symmetric {M : Matrix (Fin L) (Fin L) ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin L) : 0 < M i j ↔ 0 < M j i := by
  rw [hM i j]

/-- **Section 11.6:** the sign defining compensated complementarity is symmetric. -/
theorem compensated_complements_symmetric {M : Matrix (Fin L) (Fin L) ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin L) : M i j < 0 ↔ M j i < 0 := by
  rw [hM i j]

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/04_RevealedPreference/RevealedPreference/Basic.lean
at commit 1d3b13b; namespace, imports and module attribution are adapted.

# Preference prerequisites for finite demand data

Selected prerequisite definitions and proofs from `PreferenceProperties.Basic`,
`StrictPreference`, `Rationalization` and `CountableUtility`, originating at commit
`7d496c5`. The namespace and imports are local to this independent chapter.
Kreps I, pp. 3-11, supplies the rationality and numerical-representation conventions
used throughout Chapter 4, pp. 67-78.
-/

namespace Kreps.ClassicDemandTheory.RevealedPreference

variable {X : Type*} {r : X → X → Prop}

/-- Every pair of alternatives can be compared. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- Weak preference is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- The standing complete-and-transitive preference assumption. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Strict preference is weak preference without its converse. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference is weak preference in both directions. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- All feasible alternatives weakly preferred to every member of the menu. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Numerical utility induces the book's orientation of weak preference. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- A numerical utility represents all and only the weak comparisons. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Completeness includes reflexivity. -/
theorem complete_refl (hc : Complete r) (x : X) : r x x := (hc x x).elim id id

/-- A strict comparison followed by a weak comparison remains strict. -/
theorem strict_weak_trans (ht : TransitivePref r) {x y z : X}
    (hxy : Strict r x y) (hyz : r y z) : Strict r x z :=
  ⟨ht x y z hxy.1 hyz, fun hzx => hxy.2 (ht y z x hyz hzx)⟩

/-- A weak comparison followed by a strict comparison remains strict. -/
theorem weak_strict_trans (ht : TransitivePref r) {x y z : X}
    (hxy : r x y) (hyz : Strict r y z) : Strict r x z :=
  ⟨ht x y z hxy hyz.1, fun hzx => hyz.2 (ht z x y hzx hxy)⟩

/-- Numerical preference is always complete and transitive. -/
theorem utilityPref_rational (u : X → ℝ) : Rational (UtilityPref u) := by
  constructor
  · exact fun x y => le_total (u y) (u x)
  · exact fun _ _ _ hxy hyz => le_trans hyz hxy

/-- A represented preference is rational. -/
theorem represents_rational {u : X → ℝ} (hu : Represents u r) : Rational r := by
  constructor
  · intro x y
    exact (le_total (u y) (u x)).imp ((hu x y).mpr) ((hu y x).mpr)
  · intro x y z hxy hyz
    exact (hu x z).mpr (((hu y z).mp hyz).trans ((hu x y).mp hxy))

/-- Strict preference corresponds exactly to strict inequality of represented utilities. -/
theorem strict_iff_utility_lt {u : X → ℝ} (hu : Represents u r) (x y : X) :
    Strict r x y ↔ u y < u x := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hle => h.2 ((hu y x).mpr hle))
  · intro h
    exact ⟨(hu x y).mpr h.le, fun hyx => (not_le_of_gt h) ((hu y x).mp hyx)⟩

end Kreps.ClassicDemandTheory.RevealedPreference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Volume1/04_RevealedPreference/RevealedPreference/RevealedChains.lean
at commit 1d3b13b; namespace, imports and module attribution are adapted.

# Revealed comparison chains and GARP

Kreps I, Definition 4.2, p. 70. A cost matrix entry is expenditure on one observed
bundle at another observation's prices minus that observation's income. Weak
edges have nonpositive cost; strict edges have negative cost. A strict revealed
chain has at least one strict edge and any finite number of weak edges on either
side. The empty weak chain is harmless on feasible data, whose diagonal is already
a direct weak comparison. No budget-exhaustion condition is built into GARP.
-/

namespace Kreps.ClassicDemandTheory.RevealedPreference

variable {I : Type*}

/-- Direct weak revealed preference in a cost-minus-income matrix. -/
def DirectWeak (C : I → I → ℝ) (i j : I) : Prop := C i j ≤ 0

/-- Direct strict revealed preference uses a strict budget slack. -/
def DirectStrict (C : I → I → ℝ) (i j : I) : Prop := C i j < 0

/-- A finite chain of weak direct comparisons, including the reflexive chain. -/
def RevealedWeak (C : I → I → ℝ) : I → I → Prop :=
  Relation.ReflTransGen (DirectWeak C)

/-- A weak chain with at least one direct strict step. -/
def RevealedStrict (C : I → I → ℝ) (i j : I) : Prop :=
  ∃ a b, RevealedWeak C i a ∧ DirectStrict C a b ∧ RevealedWeak C b j

/-- **Definition 4.2c:** no revealed strict cycle occurs. -/
def MatrixGARP (C : I → I → ℝ) : Prop := ∀ i, ¬RevealedStrict C i i

/-- A direct weak comparison is a one-step revealed weak chain. -/
theorem directWeak_revealedWeak {C : I → I → ℝ} {i j : I}
    (h : DirectWeak C i j) : RevealedWeak C i j := Relation.ReflTransGen.single h

/-- A direct strict comparison is a revealed strict chain with no intervening edges. -/
theorem directStrict_revealedStrict {C : I → I → ℝ} {i j : I}
    (h : DirectStrict C i j) : RevealedStrict C i j :=
  ⟨i, j, .refl, h, .refl⟩

/-- Every strict revealed chain is also a weak revealed chain. -/
theorem revealedStrict_weak {C : I → I → ℝ} {i j : I}
    (h : RevealedStrict C i j) : RevealedWeak C i j := by
  obtain ⟨a, b, hia, hab, hbj⟩ := h
  exact hia.trans ((directWeak_revealedWeak hab.le).trans hbj)

/-- Prefixing a weak chain preserves the strict edge later in the chain. -/
theorem revealedWeak_strict_trans {C : I → I → ℝ} {i j l : I}
    (hij : RevealedWeak C i j) (hjl : RevealedStrict C j l) : RevealedStrict C i l := by
  obtain ⟨a, b, hja, hab, hbl⟩ := hjl
  exact ⟨a, b, hij.trans hja, hab, hbl⟩

/-- Appending a weak chain preserves an earlier strict edge. -/
theorem revealedStrict_weak_trans {C : I → I → ℝ} {i j l : I}
    (hij : RevealedStrict C i j) (hjl : RevealedWeak C j l) : RevealedStrict C i l := by
  obtain ⟨a, b, hia, hab, hbj⟩ := hij
  exact ⟨a, b, hia, hab, hbj.trans hjl⟩

/-- Two strict revealed chains concatenate to a strict chain. -/
theorem revealedStrict_trans {C : I → I → ℝ} {i j l : I}
    (hij : RevealedStrict C i j) (hjl : RevealedStrict C j l) : RevealedStrict C i l :=
  revealedStrict_weak_trans hij (revealedStrict_weak hjl)

/-- GARP forbids a weak chain returning against a strict revealed chain. -/
theorem matrixGARP_no_reverse {C : I → I → ℝ} (hG : MatrixGARP C) {i j : I}
    (hij : RevealedWeak C i j) : ¬RevealedStrict C j i :=
  fun hji => hG i (revealedWeak_strict_trans hij hji)

/-- The usual GARP criterion compares a weak chain with the cost of its closing edge. -/
theorem matrixGARP_iff_return_cost (C : I → I → ℝ) :
    MatrixGARP C ↔ ∀ i j, RevealedWeak C i j → 0 ≤ C j i := by
  constructor
  · intro hG i j hij
    exact le_of_not_gt (fun hji => matrixGARP_no_reverse hG hij
      (directStrict_revealedStrict hji))
  · intro h i hi
    obtain ⟨a, b, hia, hab, hbi⟩ := hi
    exact (not_lt_of_ge (h b a (hbi.trans hia))) hab

/-- GARP and feasibility force budget exhaustion, rather than assuming it. -/
theorem matrixGARP_diagonal_zero {C : I → I → ℝ} (hG : MatrixGARP C)
    (hf : ∀ i, C i i ≤ 0) (i : I) : C i i = 0 := by
  exact le_antisymm (hf i) ((matrixGARP_iff_return_cost C).mp hG i i .refl)

/-- A choice with positive budget slack violates GARP by a one-edge self-cycle. -/
theorem negative_diagonal_not_matrixGARP {C : I → I → ℝ} {i : I} (hi : C i i < 0) :
    ¬MatrixGARP C := fun hG => hG i (directStrict_revealedStrict hi)

/-- A numeric certificate increasing weakly along revealed comparisons excludes all cycles. -/
theorem matrixGARP_of_scores {C : I → I → ℝ} (v : I → ℝ)
    (hw : ∀ i j, DirectWeak C i j → v j ≤ v i)
    (hs : ∀ i j, DirectStrict C i j → v j < v i) : MatrixGARP C := by
  have hchain {i j : I} (h : RevealedWeak C i j) : v j ≤ v i := by
    induction h with
    | refl => exact le_rfl
    | @tail j l _ hjl ih => exact (hw j l hjl).trans ih
  intro i hi
  obtain ⟨a, b, hia, hab, hbi⟩ := hi
  have hlt : v i < v i := (hchain hbi).trans_lt ((hs a b hab).trans_le (hchain hia))
  exact lt_irrefl _ hlt

end Kreps.ClassicDemandTheory.RevealedPreference

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revealed preference for a demand function

Kreps I, Corollary 11.13 and Section 11.7, pp. 284–286. GARP uses exactly the
Chapter 4 cost-matrix and finite-chain definitions. Demand-system WARP and SARP
include zero income; their positive-income restrictions connect to the existing
compensated law of demand and negative-semidefinite Slutsky theorem.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Section 11.7:** a chosen bundle reveals strict preference over a distinct affordable one. -/
def DemandRevealed (d : DemandFunction k) (x z : Fin k → ℝ) : Prop :=
  ∃ p y, StrictlyPositive p ∧ 0 ≤ y ∧ d p y = x ∧ z ∈ budgetSet p y ∧ z ≠ x

/-- **Section 11.7:** no two distinct bundles are directly revealed preferred to each other. -/
def DemandWARP (d : DemandFunction k) : Prop :=
  ∀ x z, DemandRevealed d x z → ¬DemandRevealed d z x

/-- **Section 11.7:** no nonempty finite chain of strict revealed comparisons is cyclic. -/
def DemandSARP (d : DemandFunction k) : Prop :=
  ∀ x, ¬Relation.TransGen (DemandRevealed d) x x

/-- Feasibility of a proposed demand function on the full nonnegative-income domain. -/
def DemandFeasible (d : DemandFunction k) : Prop :=
  ∀ p y, StrictlyPositive p → 0 ≤ y → d p y ∈ budgetSet p y

/-- A locally nonsatiated optimum strictly dominates every strictly affordable bundle. -/
theorem utility_strict_of_strict_budget {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p x z : Fin k → ℝ} {y : ℝ} (hx : x ∈ walrasianDemand u p y)
    (hz : z ∈ nonnegOrthant k) (hcost : p ⬝ᵥ z < y) : u z < u x := by
  obtain ⟨w, hw, hbw, huw⟩ := exists_better_affordable hl p hz hcost
  exact (lt_of_not_ge huw.2).trans_le (hx.2 w ⟨hw, hbw.le⟩)

/-- **Corollary 11.13:** every selection of utility-maximizing observations satisfies GARP.
The arbitrary index type includes every finite sample; nonsatiation is the only utility
regularity needed for this necessity direction. -/
theorem corollary_11_13 {I : Type*} {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    (p : I → Fin k → ℝ) (y : I → ℝ) (x : I → Fin k → ℝ)
    (hx : ∀ i, x i ∈ walrasianDemand u (p i) (y i)) :
    RevealedPreference.MatrixGARP (fun i j => p i ⬝ᵥ x j - y i) := by
  let C := fun i j => p i ⬝ᵥ x j - y i
  have hweak : ∀ {i j}, RevealedPreference.RevealedWeak C i j → u (x j) ≤ u (x i) := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @tail j l _ hjl ih =>
      exact ((hx j).2 (x l) ⟨(hx l).1.1, sub_nonpos.mp hjl⟩).trans ih
  intro i hi
  obtain ⟨a, b, hia, hab, hbi⟩ := hi
  have hstrict : u (x b) < u (x a) :=
    utility_strict_of_strict_budget hl (hx a) (hx b).1.1 (sub_lt_zero.mp hab)
  exact (lt_irrefl (u (x i))) ((hweak hbi).trans_lt (hstrict.trans_le (hweak hia)))

/-- Unique utility maximization turns a directly revealed comparison into strict utility. -/
theorem demandRevealed_utility_lt {u : (Fin k → ℝ) → ℝ} {d : DemandFunction k}
    (hd : ∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand u p y = {d p y})
    {x z : Fin k → ℝ} (hxz : DemandRevealed d x z) : u z < u x := by
  obtain ⟨p, y, hp, hy, rfl, hz, hne⟩ := hxz
  have hchosen : d p y ∈ walrasianDemand u p y := by rw [hd p y hp hy]; rfl
  apply lt_of_le_of_ne (hchosen.2 z hz)
  intro heq
  have hzopt : z ∈ walrasianDemand u p y := ⟨hz, fun w hw => (hchosen.2 w hw).trans heq.ge⟩
  rw [hd p y hp hy] at hzopt
  exact hne hzopt

/-- **Section 11.7:** uniquely utility-maximizing demand satisfies SARP. -/
theorem demandSARP_of_unique_utility {u : (Fin k → ℝ) → ℝ} {d : DemandFunction k}
    (hd : ∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand u p y = {d p y}) :
    DemandSARP d := by
  have hchain : ∀ {x z}, Relation.TransGen (DemandRevealed d) x z → u z < u x := by
    intro x z hxz
    induction hxz with
    | single h => exact demandRevealed_utility_lt hd h
    | tail _ h ih => exact (demandRevealed_utility_lt hd h).trans ih
  intro x hx
  exact (lt_irrefl (u x)) (hchain hx)

/-- **Section 11.7:** WARP is the two-step special case of SARP. -/
theorem demandWARP_of_demandSARP {d : DemandFunction k} (h : DemandSARP d) : DemandWARP d :=
  fun x _ hxz hzx => h x ((Relation.TransGen.single hxz).tail hzx)

/-- **Section 11.7:** feasible SARP demand is homogeneous of degree zero, including zero income. -/
theorem demandSARP_homogeneous {d : DemandFunction k} (hf : DemandFeasible d)
    (hs : DemandSARP d) {p : Fin k → ℝ} {y a : ℝ}
    (hp : StrictlyPositive p) (hy : 0 ≤ y) (ha : 0 < a) : d (a • p) (a * y) = d p y := by
  by_contra hn
  have hap : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
  have hay := mul_nonneg ha.le hy
  have hb := hf (a • p) (a * y) hap hay
  rw [budgetSet_smul p y ha] at hb
  have h1 : DemandRevealed d (d p y) (d (a • p) (a * y)) :=
    ⟨p, y, hp, hy, rfl, hb, hn⟩
  have h2 : DemandRevealed d (d (a • p) (a * y)) (d p y) := by
    refine ⟨a • p, a * y, hap, hay, rfl, ?_, Ne.symm hn⟩
    rw [budgetSet_smul p y ha]
    exact hf p y hp hy
  exact demandWARP_of_demandSARP hs _ _ h1 h2

/-- The demand-system weak axiom implies its existing positive-income budget formulation. -/
theorem weakAxiom_of_demandWARP {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) : WeakAxiom d := by
  intro p y q z hpy hqz haff hne
  by_contra hn
  have h1 : DemandRevealed d (d p y) (d q z) :=
    ⟨p, y, hpy.1, hpy.2.le, rfl, ⟨(hf q z hqz.1 hqz.2.le).1, haff⟩, hne⟩
  have h2 : DemandRevealed d (d q z) (d p y) :=
    ⟨q, z, hqz.1, hqz.2.le, rfl,
      ⟨(hf p y hpy.1 hpy.2.le).1, le_of_not_gt hn⟩, Ne.symm hne⟩
  exact hw _ _ h1 h2

/-- **Section 11.7, p. 286:** WARP and Walras' law imply the finite compensated law of demand. -/
theorem demandWARP_compensated {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) : CompensatedLawOfDemand d :=
  proposition_2_F_1_i hW (weakAxiom_of_demandWARP hf hw)

/-- **Section 11.7, p. 286:** the compensated income is positive for every positive new
price, so the finite weak and strict inequalities need no extra income premise. -/
theorem demandWARP_compensated_prices {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {q : Fin k → ℝ} (hq : StrictlyPositive q) :
    (q - p) ⬝ᵥ (d q (q ⬝ᵥ d p y) - d p y) ≤ 0 ∧
      (d p y ≠ d q (q ⬝ᵥ d p y) →
        (q - p) ⬝ᵥ (d q (q ⬝ᵥ d p y) - d p y) < 0) := by
  have hX : ValuesInOrthant d := fun p y h => (hf p y h.1 h.2.le).1
  exact demandWARP_compensated hf hw hW p y q hpy hq
    (compensatedWealth_pos hW hX hpy hq)

/-- **Section 11.7, p. 285:** the proposed repair also reveals strict preference when a
bundle is strictly affordable, even if it equals the chosen bundle. -/
def BudgetStrictRevealed (d : DemandFunction k) (x z : Fin k → ℝ) : Prop :=
  ∃ p y, StrictlyPositive p ∧ 0 ≤ y ∧ d p y = x ∧ z ∈ budgetSet p y ∧
    (z ≠ x ∨ p ⬝ᵥ z < y)

/-- The book's enlarged revealed relation prevents slack expenditure through its self-loops. -/
theorem budgetStrictRevealed_walras {d : DemandFunction k} (hf : DemandFeasible d)
    (ha : ∀ x, ¬Relation.TransGen (BudgetStrictRevealed d) x x)
    {p : Fin k → ℝ} {y : ℝ} (hp : StrictlyPositive p) (hy : 0 ≤ y) :
    p ⬝ᵥ d p y = y := by
  apply le_antisymm (hf p y hp hy).2
  by_contra hn
  have hlt : p ⬝ᵥ d p y < y := lt_of_not_ge hn
  exact ha (d p y) (Relation.TransGen.single
    ⟨p, y, hp, hy, rfl, hf p y hp hy, Or.inr hlt⟩)

/-- **Section 11.7, p. 286:** WARP and Walras' law imply a negative-semidefinite Slutsky matrix.
Homogeneity is not needed for this implication; no utility rationalization is assumed. -/
theorem demandWARP_slutsky_negSemidef {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    NegSemidef (slutskyMatrix D (d p y)) :=
  proposition_2_F_2 hW (weakAxiom_of_demandWARP hf hw) hpy hD

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# SARP does not imply Walras' law

Kreps I, Section 11.7, p. 285. A one-good instance of the stated globally satiated,
strictly convex preference has utility `u(x) = -x`. Its satiation point is zero,
which is the unique optimum at every nonnegative income. SARP holds, but Walras'
law fails at every positive income.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice

/-- A continuous one-good utility globally satiated at the origin. -/
def satiatedUtility (x : Fin 1 → ℝ) : ℝ := -x 0

/-- The satiation example is continuous. -/
theorem satiatedUtility_continuous : Continuous satiatedUtility := by
  unfold satiatedUtility
  fun_prop

/-- The origin is the unique global satiation point on the consumption domain. -/
theorem satiatedUtility_unique_maximum {x : Fin 1 → ℝ} (hx : x ∈ nonnegOrthant 1) :
    satiatedUtility x ≤ satiatedUtility 0 ∧
      (satiatedUtility x = satiatedUtility 0 ↔ x = 0) := by
  refine ⟨by simpa [satiatedUtility] using neg_nonpos.mpr (hx 0), ?_⟩
  constructor
  · intro he
    have h0 : x 0 = 0 := by simpa [satiatedUtility] using he
    ext i
    fin_cases i
    exact h0
  · rintro rfl
    rfl

/-- The satiated preference is strictly convex, as required by the book's counterexample. -/
theorem satiatedUtility_strictlyConvex :
    PrefStrictlyConvex (nonnegOrthant 1) (utilityPref satiatedUtility) := by
  intro x _ y _ z _ hy hz hyz a ha ha1
  have hy0 : y 0 ≤ x 0 := neg_le_neg_iff.mp hy
  have hz0 : z 0 ≤ x 0 := neg_le_neg_iff.mp hz
  have hne : y 0 ≠ z 0 := by
    intro he
    apply hyz
    ext i
    fin_cases i
    exact he
  have hlt : a * y 0 + (1 - a) * z 0 < x 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hxy : 0 < x 0 - y 0 := sub_pos.mpr (h.trans_le hz0)
      have hgood := mul_pos ha hxy
      have hother := mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hz0)
      nlinarith
    · have hxz : 0 < x 0 - z 0 := sub_pos.mpr (h.trans_le hy0)
      have hgood := mul_pos (sub_pos.mpr ha1) hxz
      have hother := mul_nonneg ha.le (sub_nonneg.mpr hy0)
      nlinarith
  change -x 0 ≤ -(a * y 0 + (1 - a) * z 0) ∧
    ¬ -(a * y 0 + (1 - a) * z 0) ≤ -x 0
  constructor <;> linarith

/-- Zero is the unique utility-maximizing bundle at every feasible income. -/
theorem satiatedUtility_demand {p : Fin 1 → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand satiatedUtility p y = {0} := by
  ext x
  change (x ∈ budgetSet p y ∧ ∀ z ∈ budgetSet p y, satiatedUtility z ≤ satiatedUtility x) ↔
    x = 0
  constructor
  · intro hx
    exact (satiatedUtility_unique_maximum hx.1.1).2.mp
      (le_antisymm (satiatedUtility_unique_maximum hx.1.1).1
        (hx.2 0 (zero_mem_budgetSet p hy)))
  · rintro rfl
    exact ⟨zero_mem_budgetSet p hy, fun z hz => (satiatedUtility_unique_maximum hz.1).1⟩

/-- **Section 11.7:** continuous strictly convex preferences can satisfy SARP and violate
Walras' law because they have a global satiation point. -/
theorem sarp_does_not_imply_walrasLaw :
    Continuous satiatedUtility ∧
      PrefStrictlyConvex (nonnegOrthant 1) (utilityPref satiatedUtility) ∧
      (∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand satiatedUtility p y = {0}) ∧
      DemandSARP (fun _ _ => (0 : Fin 1 → ℝ)) ∧
      ¬WalrasLaw (fun _ _ => (0 : Fin 1 → ℝ)) := by
  refine ⟨satiatedUtility_continuous, satiatedUtility_strictlyConvex,
    fun _ _ _ hy => satiatedUtility_demand hy,
    demandSARP_of_unique_utility (fun _ _ _ hy => satiatedUtility_demand hy), ?_⟩
  intro hW
  have he := hW (fun _ => 1) 1 ⟨fun _ => one_pos, one_pos⟩
  norm_num at he

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Smooth expenditure from the income inverse

Kreps I, Problem 11.3, p. 287. Apply the implicit-function theorem directly to
`v(p,y) - target = 0`. Its partial derivative in income is an invertible scalar
map. The resulting local income branch stays positive; exact consumer duality
identifies that branch with actual expenditure. No continuity or differentiability
of expenditure is assumed. The proof gives joint C¹ expenditure in price and target,
and specializes to the price-only statement requested in the exercise.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A nonzero real multiple of the identity is invertible, with explicit reciprocal inverse. -/
theorem scalarMap_invertible {d : ℝ} (hd : d ≠ 0) :
    (d • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    simp [← mul_assoc, inv_mul_cancel₀ hd]
  · apply ContinuousLinearMap.ext
    intro x
    simp [← mul_assoc, mul_inv_cancel₀ hd]

/-- A C¹ indirect-value map with nonzero income derivative has a C¹ local income inverse. -/
theorem smooth_income_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {v : P × ℝ → ℝ} {a : P × ℝ}
    (hv : ContDiffAt ℝ 1 v a) (hd : fderiv ℝ v a (0, 1) ≠ 0) :
    ∃ e : P × ℝ → ℝ, e (a.1, v a) = a.2 ∧
      ContDiffAt ℝ 1 e (a.1, v a) ∧
      ∀ᶠ q in 𝓝 (a.1, v a), v (q.1, e q) = q.2 := by
  let F : (P × ℝ) × ℝ → ℝ := fun q => v (q.1.1, q.2) - q.1.2
  let b : (P × ℝ) × ℝ := ((a.1, v a), a.2)
  have hF : ContDiffAt ℝ 1 F b :=
    (hv.comp b (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hmap : HasFDerivAt (fun t : ℝ => (a.1, t))
      (ContinuousLinearMap.inr ℝ P ℝ) a.2 := by
    convert! (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2) using 1
  have hpart : HasFDerivAt (fun t => F ((a.1, v a), t))
      ((fderiv ℝ v a).comp (ContinuousLinearMap.inr ℝ P ℝ)) a.2 := by
    exact ((hv.differentiableAt (by norm_num)).hasFDerivAt.comp a.2 hmap).sub_const (v a)
  have harg : HasFDerivAt (fun t : ℝ => ((a.1, v a), t))
      (ContinuousLinearMap.inr ℝ (P × ℝ) ℝ) a.2 := by
    convert! (hasFDerivAt_const (a.1, v a) a.2).prodMk (hasFDerivAt_id a.2) using 1
  have he := hpart.unique ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp a.2 harg)
  have hscalar : (fderiv ℝ v a).comp (ContinuousLinearMap.inr ℝ P ℝ) =
      (fderiv ℝ v a (0, 1)) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    have ht : ((0 : P), t) = t • ((0 : P), (1 : ℝ)) := by simp
    change (fderiv ℝ v a) (0, t) = (fderiv ℝ v a (0, 1)) * t
    rw [ht, map_smul, smul_eq_mul, mul_comm]
  have hinv : ((fderiv ℝ F b).comp
      (ContinuousLinearMap.inr ℝ (P × ℝ) ℝ)).IsInvertible := by
    rw [← he, hscalar]
    exact scalarMap_invertible hd
  let e := hF.implicitFunction (by norm_num) hinv
  refine ⟨e, hF.implicitFunction_apply_self (by norm_num) hinv,
    hF.contDiffAt_implicitFunction (by norm_num) hinv, ?_⟩
  have h := hF.eventually_apply_implicitFunction (by norm_num) hinv
  filter_upwards [h] with q hq
  change v (q.1, e q) - q.2 = v (a.1, a.2) - v a at hq
  have ha : (a.1, a.2) = a := rfl
  rw [ha, sub_self] at hq
  exact sub_eq_zero.mp hq

/-- Problem 11.3, strengthened: exact duality identifies the implicit branch with jointly C¹
expenditure. -/
theorem problem_11_3_joint {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2)
      (a.1, indirectUtility u a.1 a.2) := by
  obtain ⟨e, he0, hec, heq⟩ := smooth_income_inverse hv hd
  have hepos : ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), 0 < e q := by
    have h := hec.continuousAt.eventually (eventually_gt_nhds (he0 ▸ ha.2))
    exact h
  have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1)
    (a := (a.1, indirectUtility u a.1 a.2)) continuousAt_fst ha.1
  apply hec.congr_of_eventuallyEq
  filter_upwards [heq, hepos, hp] with q hq hqy hqp
  have h := equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hqp hqy.le
  rw [hq] at h
  exact h

/-- Problem 11.3: C¹ indirect utility and a positive income derivative imply C¹ expenditure in
prices. -/
theorem problem_11_3 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : 0 < fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1)) :
    ContDiffAt ℝ 1 (fun p => expenditure u p (indirectUtility u a.1 a.2)) a.1 := by
  have h := problem_11_3_joint hu hl ha hv hd.ne'
  have hg : ContDiffAt ℝ 1
      (fun p : Fin k → ℝ => (p, indirectUtility u a.1 a.2)) a.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  change ContDiffAt ℝ 1 ((fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2) ∘
    (fun p : Fin k → ℝ => (p, indirectUtility u a.1 a.2))) a.1
  exact h.comp a.1 hg

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expenditure calculus and smooth Hicksian demand

Kreps I, Problem 11.6, p. 288. Necessary expenditure Kuhn–Tucker conditions include
the constraint qualification that some consumed good has a nonzero marginal utility.
The multiplier is positive; feasibility, the supporting-gradient inequality and
complementary slackness suffice globally, in particular for differentiable concave utility.

The smoothness theorem starts with C² utility on the orthant, local insatiability,
local unique Marshallian optima, an interior current optimum and a nonsingular
bordered Hessian. It derives C¹ Marshallian demand, C¹ indirect utility and a strictly
positive income derivative. An implicit income inverse and exact duality then produce
a jointly C¹ Hicksian selection equal to the full EMP correspondence near the base
price and target. No demand derivative or expenditure continuity is assumed.
This is an interior theorem; it does not assert smoothness across changes of active goods.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- Problem 11.6: the binding EMP and its positive multiplier follow from a consumed-good
constraint qualification. -/
theorem emp_kuhn_tucker_necessary {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : u 0 < v) {x : Fin k → ℝ} (hx : x ∈ hicksianDemand u p v)
    {D : (Fin k → ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt u D x)
    (hqual : ∃ j, 0 < x j ∧ D (Pi.single j 1) ≠ 0) :
    u x = v ∧ ∃ mu : ℝ, 0 < mu ∧
      (∀ j, mu * gradientVec D j ≤ p j) ∧ x ⬝ᵥ (p - mu • gradientVec D) = 0 := by
  obtain ⟨lam, hlam, hkt, hemp⟩ := exercise_3_E_1 hu hp hv hx hD
  obtain ⟨j, hxj, hDj⟩ := hqual
  have hlpos : 0 < lam := exercise_3_E_1_lam_pos hlam (fun i hi => (hkt i).2 hi) hxj hDj
  exact ⟨proposition_3_E_3_ii hu hp hv.le hx, 1 / lam, one_div_pos.mpr hlpos,
    (hemp hlpos).1, (hemp hlpos).2⟩

/-- A supporting gradient and expenditure complementary slackness certify a global EMP minimum. -/
theorem emp_kuhn_tucker_sufficient {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {p x : Fin k → ℝ} {v mu : ℝ} (hx : x ∈ nonnegOrthant k) (hv : u x = v)
    {D : (Fin k → ℝ) →L[ℝ] ℝ} (hmu : 0 < mu)
    (hsupport : ∀ y ∈ nonnegOrthant k, u y ≤ u x + D (y - x))
    (hfoc : ∀ j, mu * gradientVec D j ≤ p j)
    (hcomp : x ⬝ᵥ (p - mu • gradientVec D) = 0) :
    x ∈ hicksianDemand u p v := by
  refine ⟨⟨hx, hv.ge⟩, fun y hy => ?_⟩
  have hgrad : 0 ≤ gradientVec D ⬝ᵥ (y - x) := by
    have h := hsupport y hy.1
    rw [fderiv_apply_eq_gradient_dot] at h
    linarith [hy.2]
  have hprice : mu * (gradientVec D ⬝ᵥ y) ≤ p ⬝ᵥ y := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hfoc j, hy.1 j]
  have hbind : p ⬝ᵥ x = mu * (gradientVec D ⬝ᵥ x) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x p,
      dotProduct_comm x (gradientVec D)] at hcomp
    linarith
  rw [dotProduct_sub] at hgrad
  rw [hbind]
  exact (mul_le_mul_of_nonneg_left (by linarith : gradientVec D ⬝ᵥ x ≤
    gradientVec D ⬝ᵥ y) hmu.le).trans hprice

/-- For differentiable concave utility, the EMP Kuhn–Tucker conditions are globally sufficient. -/
theorem emp_kuhn_tucker_sufficient_concave {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {D : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ}
    (hu : ConcaveOn ℝ (nonnegOrthant k) u)
    (hd : ∀ y ∈ nonnegOrthant k, HasFDerivAt u (D y) y)
    {p x : Fin k → ℝ} {v mu : ℝ} (hx : x ∈ nonnegOrthant k) (hv : u x = v)
    (hmu : 0 < mu) (hfoc : ∀ j, mu * gradientVec (D x) j ≤ p j)
    (hcomp : x ⬝ᵥ (p - mu • gradientVec (D x)) = 0) :
    x ∈ hicksianDemand u p v := by
  apply emp_kuhn_tucker_sufficient hx hv hmu ?_ hfoc hcomp
  intro y hy
  simpa only [add_sub_cancel] using theorem_M_C_1_necessity
    (z := y - x) hd hu hx (by simpa only [add_sub_cancel] using hy)

/-- Primitive utility, local unique interior optima and bordered nonsingularity give C¹
Marshallian demand. -/
theorem interior_demand_contDiffAt {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) : ContDiffAt ℝ 1 s a := by
  apply interior_optimum_contDiffAt hu contDiffAt_fst contDiffAt_snd
    (local_demand_continuousAt hu.continuousOn ha hs) ha.1 hpos ?_ ?_ hb
  · filter_upwards [hs] with q hq
    rw [hq]
    rfl
  · filter_upwards [hs] with q hq
    exact proposition_3_D_2_ii (representsOn_utilityPref _ u) hl
      (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl)

/-- Composition with actual smooth interior demand makes the indirect utility C¹. -/
theorem smooth_indirect_of_interior_demand {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    {a : (Fin k → ℝ) × ℝ} {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a)) (hsc : ContDiffAt ℝ 1 s a) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  have huc := (hu.contDiffAt (positive_orthant_mem_nhds hpos)).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  apply (huc.comp a hsc).congr_of_eventuallyEq
  filter_upwards [hs] with q hq
  exact indirectUtility_eq_of_mem (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl)

/-- Bordered nonsingularity forces a positive multiplier and hence a positive marginal value of
income. -/
theorem bordered_income_derivative_pos {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) :
    0 < fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  have hdu := (hu.contDiffAt (positive_orthant_mem_nhds hpos)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨lam, hlam, he⟩ := equation_3_D_4 ha.1 hx hdu.hasFDerivAt hpos
  have hg : marginalGradient u (s a) = lam • a.1 := he
  have hn : lam ≠ 0 := by
    intro hz
    apply borderedOperator_gradient_ne_zero hb
    rw [hg, hz, zero_smul]
  have heq : lam = fderiv ℝ
      (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
    have hu1 : ContDiffOn ℝ 1 u (nonnegOrthant k) := hu.of_le (by norm_num)
    apply corollary_11_2 hu1 hl ha hs lam
    intro j _
    rw [fderivWithin_of_mem_nhds (positive_orthant_mem_nhds hpos)]
    exact congrFun hg j
  rw [← heq]
  exact lt_of_le_of_ne hlam (Ne.symm hn)

/-- The implicit income inverse and exact duality identify a jointly C¹ Hicksian selection. -/
theorem hicksian_smooth_of_smooth_demand {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hsc : ContDiffAt ℝ 1 s a)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) ≠ 0) :
    ∃ h : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ContDiffAt ℝ 1 h (a.1, indirectUtility u a.1 a.2) ∧
      ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), hicksianDemand u q.1 q.2 = {h q} := by
  obtain ⟨e, he0, hec, heq⟩ := smooth_income_inverse hv hd
  let g := fun q : (Fin k → ℝ) × ℝ => (q.1, e q)
  have hg : ContDiffAt ℝ 1 g (a.1, indirectUtility u a.1 a.2) := contDiffAt_fst.prodMk hec
  have hg0 : g (a.1, indirectUtility u a.1 a.2) = a := by simp [g, he0]
  refine ⟨s ∘ g, ?_, ?_⟩
  · exact (hg0 ▸ hsc).comp _ hg
  · have hnear : ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2),
        walrasianDemand u (g q).1 (g q).2 = {s (g q)} := by
      have ht := hg.continuousAt.tendsto
      rw [hg0] at ht
      exact ht.eventually hs
    have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1)
      (a := (a.1, indirectUtility u a.1 a.2)) continuousAt_fst ha.1
    have hy := hec.continuousAt.eventually (eventually_gt_nhds (he0 ▸ ha.2))
    filter_upwards [hnear, hp, hy, heq] with q hq hqp hqy heqq
    have hid := equation_3_E_4_right (representsOn_utilityPref _ u) hu hl hqp hqy.le
    rw [heqq] at hid
    exact hid.symm.trans hq

/-- Problem 11.6: primitive C² utility and a nonsingular interior bordered Hessian yield locally
unique, jointly C¹ Hicksian demand. -/
theorem problem_11_6 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) :
    ∃ h : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ContDiffAt ℝ 1 h (a.1, indirectUtility u a.1 a.2) ∧
      ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), hicksianDemand u q.1 q.2 = {h q} := by
  have hsc := interior_demand_contDiffAt hu hl ha hs hpos hb
  exact hicksian_smooth_of_smooth_demand hu.continuousOn hl ha hs hsc
    (smooth_indirect_of_interior_demand hu hs hpos hsc)
    (bordered_income_derivative_pos hu hl ha hs hpos hb).ne'

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal logarithmic demand and active-good switches

Kreps I, p. 275. The utility is exactly `log(x₁+1)+log(x₂+10)` and is Cⁿ for
every n on the nonnegative orthant and strictly concave there. The complete singleton
demand at unit prices has the printed switch at income 9, including zero income and
the switching point. Holding income 9 and the first price 1, the complete demand
also switches at second price 1. Both failures of differentiability are proved.

The two scalar tangent proofs are selected copies of `log_sub_log_le_tangent` and
`log_sub_log_lt_tangent` from Chapter 3 `ConsumerDemand/LogarithmicSupport.lean`,
revision `e7354d5fea2ab59de2b0aab0e2970354c0d1f1e5`; only names are adapted.
The ambient-domain weighted support, complete optimality criterion and literal
applications are new. Ordinary logarithms are used only at positive arguments.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The scalar logarithm lies below its tangent at any positive point. -/
theorem literal_log_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    Real.log z - Real.log x ≤ (z - x) / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at h
  convert h using 1
  field_simp

/-- The scalar logarithmic supporting inequality is strict away from its contact point. -/
theorem literal_log_tangent_strict {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hne : z ≠ x) :
    Real.log z - Real.log x < (z - x) / x := by
  have hne' : z / x ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq (ne_of_gt hx)).mp h)
  have h := Real.log_lt_sub_one_of_pos (div_pos hz hx) hne'
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at h
  convert h using 1
  field_simp

/-- A weighted shifted logarithmic utility, interpreted on its positive-argument domain. -/
noncomputable def literalLogUtility {k : ℕ} (a g x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * Real.log (x i + g i)

/-- Nonnegative bundles at which every shifted logarithm has a positive argument. -/
def literalLogDomain {k : ℕ} (g : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ nonnegOrthant k ∧ ∀ i, 0 < x i + g i}

/-- The complete consumer optimum on the logarithm domain and the original linear budget. -/
def literalLogDemand {k : ℕ} (a g p : Fin k → ℝ) (y : ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ literalLogDomain g ∧ p ⬝ᵥ x ≤ y ∧
    ∀ z ∈ literalLogDomain g, p ⬝ᵥ z ≤ y → literalLogUtility a g z ≤ literalLogUtility a g x}

/-- Positive weights give a strict supporting inequality between distinct admissible bundles. -/
theorem literalLog_support_strict {k : ℕ} {a g x z : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hx : x ∈ literalLogDomain g) (hz : z ∈ literalLogDomain g)
    (hne : z ≠ x) : literalLogUtility a g z - literalLogUtility a g x <
      ∑ i, (a i / (x i + g i)) * (z i - x i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [literalLogUtility, literalLogUtility, ← Finset.sum_sub_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    have h := mul_le_mul_of_nonneg_left (literal_log_tangent (hx.2 i) (hz.2 i)) (ha i).le
    convert h using 1 <;> ring
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have h := mul_lt_mul_of_pos_left
      (literal_log_tangent_strict (hx.2 j) (hz.2 j) (fun h => hj (add_right_cancel h))) (ha j)
    convert h using 1 <;> ring

/-- Global logarithmic support turns budget exhaustion and complementary slackness into unique
demand. -/
theorem literalLogDemand_singleton {k : ℕ} {a g p x : Fin k → ℝ} {y lam : ℝ}
    (ha : ∀ i, 0 < a i) (hx : x ∈ literalLogDomain g) (hlam : 0 ≤ lam)
    (hb : p ⬝ᵥ x = y) (hfoc : ∀ i, a i / (x i + g i) ≤ lam * p i)
    (hc : ∀ i, 0 < x i → a i / (x i + g i) = lam * p i) :
    literalLogDemand a g p y = {x} := by
  have hstrict : ∀ z ∈ literalLogDomain g, p ⬝ᵥ z ≤ y → z ≠ x →
      literalLogUtility a g z < literalLogUtility a g x := by
    intro z hz hzb hne
    have h := literalLog_support_strict ha hx hz hne
    have hsum : (∑ i, a i / (x i + g i) * (z i - x i)) ≤
        lam * (p ⬝ᵥ z - p ⬝ᵥ x) := by
      simp only [dotProduct, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have he : a i / (x i + g i) * x i = lam * p i * x i := by
        rcases (hx.1 i).lt_or_eq with hi | hi
        · rw [hc i hi]
        · rw [← hi]; ring
      have hz0 := mul_le_mul_of_nonneg_right (hfoc i) (hz.1 i)
      nlinarith
    rw [hb] at hsum
    have hn := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hzb)
    linarith
  apply Set.Subset.antisymm
  · intro z hz
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    exact (not_lt_of_ge (hz.2.2 x hx hb.le)) (hstrict z hz.1 hz.2.1 hn)
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    refine ⟨hx, hb.le, fun z hz hzb => ?_⟩
    by_cases hn : z = x
    · rw [hn]
    · exact (hstrict z hz hzb hn).le

/-- With positive shifts, the logarithmic domain is the full consumer orthant. -/
theorem literalLogDemand_eq_walrasian {k : ℕ} (a g p : Fin k → ℝ) (y : ℝ)
    (hg : ∀ i, 0 < g i) :
    literalLogDemand a g p y = walrasianDemand (literalLogUtility a g) p y := by
  have he : literalLogDomain g = nonnegOrthant k := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => add_pos_of_nonneg_of_pos (h i) (hg i)⟩⟩
  ext x
  simp only [literalLogDemand, Set.mem_ofPred_eq, he, mem_walrasianDemand_iff]
  constructor
  · rintro ⟨hx, hb, ho⟩
    exact ⟨⟨hx, hb⟩, fun z hz => ho z hz.1 hz.2⟩
  · rintro ⟨⟨hx, hb⟩, ho⟩
    exact ⟨hx, hb, fun z hz hzb => ho z ⟨hz, hzb⟩⟩

/-- The literal two-good utility on p. 275. -/
noncomputable def switchingLogUtility (x : Fin 2 → ℝ) : ℝ :=
  Real.log (x 0 + 1) + Real.log (x 1 + 10)

/-- The printed unit-price demand formula, with the corner branch including income 9. -/
noncomputable def switchingLogBundle (y : ℝ) : Fin 2 → ℝ :=
  if y ≤ 9 then ![y, 0] else ![(y + 9) / 2, (y - 9) / 2]

/-- The utility has continuous derivatives of every order on the whole nonnegative orthant. -/
theorem switchingLog_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n switchingLogUtility (nonnegOrthant 2) := by
  intro x hx
  have h0 : x 0 + 1 ≠ 0 := by have := hx 0; linarith
  have h1 : x 1 + 10 ≠ 0 := by have := hx 1; linarith
  exact (((contDiffAt_apply ℝ ℝ 0 x).add contDiffAt_const).log h0).add
    (((contDiffAt_apply ℝ ℝ 1 x).add contDiffAt_const).log h1) |>.contDiffWithinAt

/-- The literal shifted-log utility is strictly concave on the nonnegative orthant. -/
theorem switchingLog_strictConcave :
    StrictConcaveOn ℝ (nonnegOrthant 2) switchingLogUtility := by
  refine ⟨convex_nonnegOrthant 2, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0 < x 0 + 1 := by have := hx 0; linarith
  have hx1 : 0 < x 1 + 10 := by have := hx 1; linarith
  have hy0 : 0 < y 0 + 1 := by have := hy 0; linarith
  have hy1 : 0 < y 1 + 10 := by have := hy 1; linarith
  have hm (i : Fin 2) (c : ℝ) : (a • x + b • y) i + c =
      a * (x i + c) + b * (y i + c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * c) hab]
  have h0 := strictConcaveOn_log_Ioi.concaveOn.2 hx0 hy0 ha.le hb.le hab
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha.le hb.le hab
  simp only [smul_eq_mul] at h0 h1
  simp only [switchingLogUtility, hm, smul_eq_mul]
  by_cases he : x 0 = y 0
  · have hn : x 1 + 10 ≠ y 1 + 10 := by
      intro he1
      apply hxy
      funext i
      fin_cases i
      · exact he
      · exact add_right_cancel he1
    have h := strictConcaveOn_log_Ioi.2 hx1 hy1 hn ha hb hab
    simp only [smul_eq_mul] at h
    linarith
  · have h := strictConcaveOn_log_Ioi.2 hx0 hy0 (fun h => he (add_right_cancel h)) ha hb hab
    simp only [smul_eq_mul] at h
    linarith

/-- At income from zero through 9, only the first good is consumed. -/
theorem switchingLog_demand_low {y : ℝ} (hy : 0 ≤ y) (hy9 : y ≤ 9) :
    walrasianDemand switchingLogUtility ![1, 1] y = {![y, 0]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 1 / (y + 1))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num; exact hy
    · intro i; fin_cases i <;> norm_num; linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num
    · rw [← one_div]
      apply (le_div_iff₀ (by linarith : 0 < y + 1)).mpr
      linarith
  · intro i hi; fin_cases i
    · simp
    · norm_num at hi

/-- At income at least 9, the two shifted consumptions coincide. -/
theorem switchingLog_demand_high {y : ℝ} (hy : 9 ≤ y) :
    walrasianDemand switchingLogUtility ![1, 1] y = { ![(y + 9) / 2, (y - 9) / 2]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 2 / (y + 11))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro i; fin_cases i <;> norm_num <;> linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]; ring
  · intro i; fin_cases i <;> norm_num
    all_goals have h : y + 11 ≠ 0 := by linarith
    all_goals have h' : 11 + y ≠ 0 := by linarith
    all_goals apply le_of_eq
    all_goals field_simp
    all_goals ring_nf
    all_goals field_simp
    all_goals ring
  · intro i _; fin_cases i <;> norm_num
    all_goals have h : y + 11 ≠ 0 := by linarith
    all_goals have h' : 11 + y ≠ 0 := by linarith
    all_goals field_simp
    all_goals ring_nf
    all_goals field_simp
    all_goals ring

/-- The complete singleton demand is exactly the printed piecewise formula at every nonnegative
income. -/
theorem switchingLog_demand {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand switchingLogUtility ![1, 1] y = {switchingLogBundle y} := by
  by_cases h : y ≤ 9
  · simpa only [switchingLogBundle, ite_eq_left h] using switchingLog_demand_low hy h
  · simpa only [switchingLogBundle, ite_eq_right h] using
      switchingLog_demand_high (le_of_not_ge h)

/-- The second consumption coordinate is an explicit translated absolute-value kink. -/
theorem switchingLog_second_abs (y : ℝ) :
    switchingLogBundle y 1 = (|y - 9| + (y - 9)) / 4 := by
  by_cases h : y ≤ 9
  · simp [switchingLogBundle, h, abs_of_nonpos (sub_nonpos.mpr h)]
  · rw [switchingLogBundle, ite_eq_right h, abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
    dsimp
    ring

/-- Actual demand fails to be differentiable in income at 9. -/
theorem switchingLog_not_differentiable : ¬ DifferentiableAt ℝ switchingLogBundle 9 := by
  intro h
  have hcoord : DifferentiableAt ℝ (fun y => switchingLogBundle y 1) 9 :=
    (differentiableAt_pi.mp h) 1
  have he : (fun y => 4 * switchingLogBundle y 1 - (y - 9)) = fun y : ℝ => |y - 9| := by
    funext y
    rw [switchingLog_second_abs]
    ring
  have h' := (hcoord.const_mul 4).sub (differentiableAt_id.sub_const 9)
  change DifferentiableAt ℝ (fun y => 4 * switchingLogBundle y 1 - (y - 9)) 9 at h'
  rw [he] at h'
  have hg : DifferentiableAt ℝ (fun t : ℝ => t + 9) 0 := differentiableAt_id.add_const 9
  have hb : DifferentiableAt ℝ (fun y : ℝ => |y - 9|) (0 + 9) := by simpa using h'
  have h'' := hb.comp 0 hg
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using h''

/-- At income 9 and first price 1, demand switches when the second price passes 1. -/
noncomputable def switchingPriceBundle (p : ℝ) : Fin 2 → ℝ :=
  if 1 ≤ p then ![9, 0] else ![4 + 5 * p, 5 / p - 5]

/-- A second price at least 1 leaves the entire income spent on the first good. -/
theorem switchingLog_price_high {p : ℝ} (hp : 1 ≤ p) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {![9, 0]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  apply literalLogDemand_singleton (lam := 1 / 10)
  · intro i; fin_cases i <;> norm_num
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  · norm_num
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num; exact hp
  · intro i hi; fin_cases i <;> norm_num at *

/-- A second price below 1 makes both goods consumed, with these exact quantities. -/
theorem switchingLog_price_low {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {![4 + 5 * p, 5 / p - 5]} := by
  have he : switchingLogUtility = literalLogUtility ![1, 1] ![1, 10] := by
    funext x
    simp [switchingLogUtility, literalLogUtility, Fin.sum_univ_succ]
  rw [he, ← literalLogDemand_eq_walrasian _ _ _ _ (by intro i; fin_cases i <;> norm_num)]
  have hd : 0 < 5 + 5 * p := by positivity
  have hx1 : 0 ≤ 5 / p - 5 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hp).mpr
    linarith
  have hg0 : 1 / (4 + 5 * p + 1) = 1 / (5 + 5 * p) := by congr 1; ring
  have hg1 : 1 / (5 / p - 5 + 10) = 1 / (5 + 5 * p) * p := by
    have heq : 5 / p - 5 + 10 = (5 + 5 * p) / p := by field_simp; ring
    rw [heq]
    field_simp
  apply literalLogDemand_singleton (lam := 1 / (5 + 5 * p))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i
      · change 0 ≤ 4 + 5 * p
        positivity
      · exact hx1
    · intro i; fin_cases i
      · change 0 < 4 + 5 * p + 1
        positivity
      · change 0 < 5 / p - 5 + 10
        linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    field_simp
    ring
  · intro i; fin_cases i
    · change 1 / (4 + 5 * p + 1) ≤ 1 / (5 + 5 * p) * 1
      simpa only [mul_one] using hg0.le
    · exact hg1.le
  · intro i _; fin_cases i
    · change 1 / (4 + 5 * p + 1) = 1 / (5 + 5 * p) * 1
      simpa only [mul_one] using hg0
    · exact hg1

/-- The literal price experiment on p. 275 gives this complete demand for every positive second
price. -/
theorem switchingLog_price_demand {p : ℝ} (hp : 0 < p) :
    walrasianDemand switchingLogUtility ![1, p] 9 = {switchingPriceBundle p} := by
  by_cases h : 1 ≤ p
  · simpa only [switchingPriceBundle, ite_eq_left h] using switchingLog_price_high h
  · simpa only [switchingPriceBundle, ite_eq_right h] using
      switchingLog_price_low hp (le_of_not_ge h)

/-- The first quantity in the price experiment has an explicit absolute-value representation. -/
theorem switchingPrice_first_abs (p : ℝ) :
    switchingPriceBundle p 0 = (13 + 5 * p - 5 * |p - 1|) / 2 := by
  by_cases h : 1 ≤ p
  · rw [switchingPriceBundle, ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    dsimp
    ring
  · rw [switchingPriceBundle, ite_eq_right h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    dsimp
    ring

/-- At income 9 and first price 1, actual demand is not differentiable at second price 1. -/
theorem switchingLog_price_not_differentiable :
    ¬ DifferentiableAt ℝ switchingPriceBundle 1 := by
  intro h
  have hcoord : DifferentiableAt ℝ (fun p => switchingPriceBundle p 0) 1 :=
    (differentiableAt_pi.mp h) 0
  have he : (fun p => (13 + 5 * p - 2 * switchingPriceBundle p 0) / 5) =
      fun p : ℝ => |p - 1| := by
    funext p
    rw [switchingPrice_first_abs]
    ring
  have h' : DifferentiableAt ℝ
      (fun p => (13 + 5 * p - 2 * switchingPriceBundle p 0) / 5) 1 :=
    (((differentiableAt_const (c := (13 : ℝ))).add (differentiableAt_id.const_mul 5)).sub
      (hcoord.const_mul 2)).div_const 5
  rw [he] at h'
  have hg : DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 := differentiableAt_id.add_const 1
  have hb : DifferentiableAt ℝ (fun p : ℝ => |p - 1|) (0 + 1) := by simpa using h'
  have h'' := hb.comp 0 hg
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using h''


end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal three-good income experiment

Kreps I, Problem 11.1, p. 287: `log(x₁)+3 log(x₂)+log(x₃+10)` and prices
`(1,2,3)`. Ordinary logarithms require positive first and second quantities;
the third may be zero. At zero income that menu is empty. The demand, positive
budget multiplier and attained indirect value are computed for every positive
income. The third good enters at income 120. Direct differentiation verifies
Corollary 11.2, including the switching point, using matching one-sided derivatives.
The utility derivative and all consumed-good/complementarity conditions are proved.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The exact utility in Problem 11.1, with ordinary logarithms on its stated domain. -/
noncomputable def problem111Utility (x : Fin 3 → ℝ) : ℝ :=
  Real.log (x 0) + 3 * Real.log (x 1) + Real.log (x 2 + 10)

/-- The first two consumptions are positive; the third is nonnegative. -/
def problem111Domain : Set (Fin 3 → ℝ) :=
  {x | x ∈ nonnegOrthant 3 ∧ 0 < x 0 ∧ 0 < x 1}

/-- Actual consumer maximizers at the printed prices `(1,2,3)`. -/
def problem111Demand (y : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ problem111Domain ∧ ![1, 2, 3] ⬝ᵥ x ≤ y ∧
    ∀ z ∈ problem111Domain, ![1, 2, 3] ⬝ᵥ z ≤ y → problem111Utility z ≤ problem111Utility x}

/-- The exact income-dependent optimum, with third-good entry at income 120. -/
noncomputable def problem111Bundle (y : ℝ) : Fin 3 → ℝ :=
  if y ≤ 120 then ![y / 4, 3 * y / 8, 0]
  else ![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15]

/-- The positive budget multiplier, equal to marginal indirect utility of income. -/
noncomputable def problem111Multiplier (y : ℝ) : ℝ :=
  if y ≤ 120 then 4 / y else 5 / (y + 30)

/-- The attained indirect utility in the two income regimes. -/
noncomputable def problem111Indirect (y : ℝ) : ℝ :=
  if y ≤ 120 then Real.log (y / 4) + 3 * Real.log (3 * y / 8) + Real.log 10
  else Real.log ((y + 30) / 5) + 3 * Real.log (3 * (y + 30) / 10) +
    Real.log ((y + 30) / 15)

/-- The printed utility is the weighted shifted-log specialization. -/
theorem problem111Utility_eq : problem111Utility = literalLogUtility ![1, 3, 1] ![0, 0, 10] := by
  funext x
  simp [problem111Utility, literalLogUtility, Fin.sum_univ_succ, add_assoc]

/-- The ordinary-log domain equals the generic positive-argument domain. -/
theorem problem111Domain_eq : problem111Domain = literalLogDomain ![0, 0, 10] := by
  ext x
  constructor
  · rintro ⟨hx, hx0, hx1⟩
    refine ⟨hx, ?_⟩
    intro i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
    · change 0 < x 2 + 10
      have := hx 2
      linarith
  · rintro ⟨hx, hp⟩
    exact ⟨hx, by simpa using hp 0, by simpa using hp 1⟩

/-- The literal optimum uses the complete generic logarithmic demand correspondence. -/
theorem problem111Demand_eq (y : ℝ) :
    problem111Demand y = literalLogDemand ![1, 3, 1] ![0, 0, 10] ![1, 2, 3] y := by
  simp only [problem111Demand, literalLogDemand, problem111Domain_eq, problem111Utility_eq]

/-- Through income 120, only the first two goods are consumed in the exact stated proportions. -/
theorem problem111_low {y : ℝ} (hy : 0 < y) (hy120 : y ≤ 120) :
    problem111Demand y = {![y / 4, 3 * y / 8, 0]} := by
  rw [problem111Demand_eq]
  apply literalLogDemand_singleton (lam := 4 / y)
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> positivity
    · intro i; fin_cases i <;> norm_num <;> positivity
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    ring
  · intro i
    fin_cases i
    · change 1 / (y / 4 + 0) ≤ 4 / y * 1
      field_simp
      ring_nf
      exact le_rfl
    · change 3 / (3 * y / 8 + 0) ≤ 4 / y * 2
      field_simp
      ring_nf
      exact le_rfl
    · change 1 / (0 + 10) ≤ 4 / y * 3
      field_simp
      ring_nf
      linarith
  · intro i hi
    fin_cases i
    · change 1 / (y / 4 + 0) = 4 / y * 1
      field_simp
      ring_nf
    · change 3 / (3 * y / 8 + 0) = 4 / y * 2
      field_simp
      ring_nf
    · norm_num at hi

/-- From income 120 upward, all shifted marginal utilities match the budget multiplier. -/
theorem problem111_high {y : ℝ} (hy : 120 ≤ y) :
    problem111Demand y = { ![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15]} := by
  rw [problem111Demand_eq]
  have hden : 0 < y + 30 := by linarith
  have hshift : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
  have hg (i : Fin 3) : ![1, 3, 1] i /
      (![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15] i + ![0, 0, 10] i) =
      5 / (y + 30) * ![1, 2, 3] i := by
    fin_cases i
    · change 1 / ((y + 30) / 5 + 0) = 5 / (y + 30) * 1
      field_simp
      ring_nf
    · change 3 / (3 * (y + 30) / 10 + 0) = 5 / (y + 30) * 2
      field_simp
      ring_nf
    · change 1 / ((y - 120) / 15 + 10) = 5 / (y + 30) * 3
      rw [hshift]
      field_simp
      ring_nf
  apply literalLogDemand_singleton (lam := 5 / (y + 30))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro i; fin_cases i <;> norm_num <;> linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    ring
  · exact fun i => (hg i).le
  · exact fun i _ => hg i

/-- Problem 11.1: complete singleton demand for every positive income. -/
theorem problem_11_1_demand {y : ℝ} (hy : 0 < y) :
    problem111Demand y = {problem111Bundle y} := by
  by_cases h : y ≤ 120
  · simpa only [problem111Bundle, ite_eq_left h] using problem111_low hy h
  · simpa only [problem111Bundle, ite_eq_right h] using problem111_high (le_of_not_ge h)

/-- At zero income the ordinary-log menu is empty, with no artificial use of log zero. -/
theorem problem111_zero_income : problem111Demand 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h0 := hx.1.2.1
  have h1 := hx.1.1 1
  have h2 := hx.1.1 2
  have hb := hx.2.1
  norm_num [dotProduct, Fin.sum_univ_succ] at hb
  linarith

/-- Evaluation of utility at the exact demand yields the stated indirect-utility formula. -/
theorem problem111_indirect_formula (y : ℝ) :
    problem111Utility (problem111Bundle y) = problem111Indirect y := by
  by_cases h : y ≤ 120
  · simp [problem111Bundle, problem111Indirect, problem111Utility, h]
  · have he : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
    simp [problem111Bundle, problem111Indirect, problem111Utility, h, he]

/-- The indirect-utility formula is the attained maximum over all admissible affordable bundles. -/
theorem problem111_indirect_max {y : ℝ} (hy : 0 < y) :
    IsGreatest (problem111Utility ''
      {x | x ∈ problem111Domain ∧ ![1, 2, 3] ⬝ᵥ x ≤ y}) (problem111Indirect y) := by
  have hx : problem111Bundle y ∈ problem111Demand y := by rw [problem_11_1_demand hy]; rfl
  refine ⟨⟨problem111Bundle y, ⟨hx.1, hx.2.1⟩, problem111_indirect_formula y⟩, ?_⟩
  rintro v ⟨z, hz, rfl⟩
  rw [← problem111_indirect_formula]
  exact hx.2.2 z hz.1 hz.2

/-- Direct differentiation of the lower-income utility formula gives `4/y`. -/
theorem problem111_low_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Real.log (t / 4) + 3 * Real.log (3 * t / 8) + Real.log 10)
      (4 / y) y := by
  have h0 := ((hasDerivAt_id y).div_const 4).log (ne_of_gt (by positivity : 0 < y / 4))
  have h1 := (((hasDerivAt_id y).const_mul 3).div_const 8).log
    (ne_of_gt (by positivity : 0 < 3 * y / 8))
  convert (h0.add (h1.const_mul 3)).add_const (Real.log 10) using 1
  · funext t
    rfl
  · dsimp
    field_simp
    ring

/-- Direct differentiation of the higher-income utility formula gives `5/(y+30)`. -/
theorem problem111_high_derivative {y : ℝ} (hy : 0 < y + 30) :
    HasDerivAt (fun t : ℝ => Real.log ((t + 30) / 5) +
      3 * Real.log (3 * (t + 30) / 10) + Real.log ((t + 30) / 15))
      (5 / (y + 30)) y := by
  have h0 := (((hasDerivAt_id y).add_const 30).div_const 5).log
    (ne_of_gt (by positivity : 0 < (y + 30) / 5))
  have h1 := ((((hasDerivAt_id y).add_const 30).const_mul 3).div_const 10).log
    (ne_of_gt (by positivity : 0 < 3 * (y + 30) / 10))
  have h2 := (((hasDerivAt_id y).add_const 30).div_const 15).log
    (ne_of_gt (by positivity : 0 < (y + 30) / 15))
  convert (h0.add (h1.const_mul 3)).add h2 using 1
  · funext t
    rfl
  · dsimp
    field_simp
    ring

/-- The two utility branches have the same derivative `1/30` at the income threshold. -/
theorem problem111_indirect_threshold :
    HasDerivAt problem111Indirect (1 / 30) 120 := by
  have hl : HasDerivWithinAt problem111Indirect (1 / 30) (Set.Iic 120) 120 := by
    have h := (problem111_low_derivative (y := 120) (by norm_num)).hasDerivWithinAt
      (s := Set.Iic 120)
    have h' : (4 : ℝ) / 120 = 1 / 30 := by norm_num
    rw [h'] at h
    apply h.congr_of_mem ?_ (Set.self_mem_Iic)
    intro y hy
    exact ite_eq_left hy
  have hr : HasDerivWithinAt problem111Indirect (1 / 30) (Set.Ici 120) 120 := by
    have h := (problem111_high_derivative (y := 120) (by norm_num)).hasDerivWithinAt
      (s := Set.Ici 120)
    have h' : (5 : ℝ) / (120 + 30) = 1 / 30 := by norm_num
    rw [h'] at h
    apply h.congr_of_mem ?_ (Set.self_mem_Ici)
    intro y hy
    change 120 ≤ y at hy
    rcases hy.eq_or_lt with he | he
    · subst y
      norm_num [problem111Indirect]
    · exact ite_eq_right (not_le_of_gt he)
  have h := hl.union hr
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact h

/-- Problem 11.1: mechanical verification of Corollary 11.2 at every positive income, including
120. -/
theorem problem_11_1_envelope {y : ℝ} (hy : 0 < y) :
    HasDerivAt problem111Indirect (problem111Multiplier y) y := by
  rcases lt_trichotomy y 120 with h | rfl | h
  · have hn : ∀ᶠ t in 𝓝 y, t ≤ 120 :=
      (eventually_lt_nhds h).mono fun _ ht => ht.le
    rw [problem111Multiplier, ite_eq_left h.le]
    apply (problem111_low_derivative hy).congr_of_eventuallyEq
    exact hn.mono fun t ht => ite_eq_left ht
  · convert problem111_indirect_threshold using 1
    norm_num [problem111Multiplier]
  · have hn : ∀ᶠ t in 𝓝 y, ¬t ≤ 120 :=
      (eventually_gt_nhds h).mono fun _ ht => not_le_of_gt ht
    rw [problem111Multiplier, ite_eq_right (not_le_of_gt h)]
    apply (problem111_high_derivative (by linarith)).congr_of_eventuallyEq
    exact hn.mono fun t ht => ite_eq_right ht

/-- The actual Fréchet derivative has exactly the three printed marginal-utility coefficients. -/
theorem problem111_utility_derivative {x : Fin 3 → ℝ} (hx : x ∈ problem111Domain) :
    HasFDerivAt problem111Utility
      (dualityDotCLM ![1 / x 0, 3 / x 1, 1 / (x 2 + 10)]) x := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).log hx.2.1.ne'
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).log hx.2.2.ne'
  have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) 2 x).add_const 10).log
    (ne_of_gt (by have := hx.1 2; linarith : 0 < x 2 + 10))
  convert (h0.add (h1.const_mul 3)).add h2 using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dualityDotCLM_apply, dotProduct, Fin.sum_univ_succ]
    ring

/-- The proposed multiplier is positive and satisfies all marginal inequalities and consumed-
good equalities. -/
theorem problem111_multiplier_conditions {y : ℝ} (hy : 0 < y) :
    let x := problem111Bundle y
    let l := problem111Multiplier y
    0 < l ∧ 1 / x 0 = l ∧ 3 / x 1 = 2 * l ∧
      1 / (x 2 + 10) ≤ 3 * l ∧ (0 < x 2 → 1 / (x 2 + 10) = 3 * l) := by
  by_cases h : y ≤ 120
  · simp only [problem111Bundle, problem111Multiplier, ite_eq_left h]
    dsimp
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · field_simp
      linarith
    · norm_num
  · have hy' : 0 < y + 30 := by linarith
    have hshift : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
    simp only [problem111Bundle, problem111Multiplier, ite_eq_right h]
    dsimp
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · rw [hshift]
      apply le_of_eq
      field_simp
      ring
    · intro _
      rw [hshift]
      field_simp
      ring

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The zero-income envelope on the economic parameter domain

Kreps I, Problem 11.2, p. 287 and the zero-income observation on p. 264.
Utility is continuous on the orthant and has a within-domain derivative at the
origin. The optimized value has a joint derivative within positive prices and
nonnegative income. Local nonsatiation and uniqueness are unnecessary here.

The income coefficient is the value of the linearized utility at income one;
`origin_slope_isLUB` identifies it with the maximum of zero and the marginal
utility/price ratios. All price components are zero. Every affordable bundle
is bounded by a constant times income near the base prices. This transfers the
utility remainder to optimizing selections without assuming they are differentiable;
the actual and linearized optima then bound the value remainder on both sides.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology Asymptotics

/-- Any selection of nearby affordable bundles is bounded in norm by the price-income
displacement. -/
theorem budget_selection_isBigO {k : ℕ} {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {x : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hx : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2) :
    x =O[𝓝[NonnegativeIncomeDomain k] (p, 0)]
      (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) := by
  let C : ℝ := 1 + ∑ i, 2 / p i
  have hC : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => (div_pos (by norm_num) (hp i)).le)
  have hci (i : Fin k) : 2 / p i ≤ C := by
    have h := Finset.single_le_sum (f := fun i : Fin k => 2 / p i)
      (fun i _ => (div_pos (by norm_num) (hp i)).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have hnear : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, 0), ∀ i, p i / 2 < q.1 i := by
    rw [eventually_all]
    intro i
    exact (((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (eventually_gt_nhds (half_lt_self (hp i))))
  apply IsBigO.of_bound C
  filter_upwards [hx, self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hdom hqp
  have hy : 0 ≤ q.2 := hdom.2
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  have hterm : q.1 i * x q i ≤ q.2 :=
    (Finset.single_le_sum (f := fun j => q.1 j * x q j)
      (fun j _ => mul_nonneg (hdom.1 j).le (hq.1 j)) (Finset.mem_univ i)).trans hq.2
  have hxi : x q i ≤ (2 / p i) * q.2 := by
    have hmul := mul_le_mul_of_nonneg_right (hqp i).le (hq.1 i)
    have hdiv : x q i ≤ (2 * q.2) / p i := (le_div_iff₀ (hp i)).mpr (by nlinarith)
    exact hdiv.trans_eq (by ring)
  have hn : q.2 ≤ ‖q - (p, 0)‖ := by
    have h := norm_snd_le (q - (p, (0 : ℝ)))
    simpa [Real.norm_eq_abs, abs_of_nonneg hy] using h
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.1 i)]
  exact hxi.trans ((mul_le_mul_of_nonneg_right (hci i) hy).trans
    (mul_le_mul_of_nonneg_left hn hC))

/-- The optimized value of a continuous linear utility scales linearly with nonnegative income. -/
theorem linear_indirect_scale {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility D p y = y * indirectUtility D p 1 := by
  rcases hy.eq_or_lt with he | hy
  · subst y
    simp [exp_indirectUtility_zero_wealth D hp]
  · obtain ⟨x, hx⟩ := proposition_3_D_1 D.continuous.continuousOn hp (by norm_num : (0 : ℝ) ≤ 1)
    have hscaled : y • x ∈ walrasianDemand D p y := by
      refine ⟨⟨fun i => mul_nonneg hy.le (hx.1.1 i), ?_⟩, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul]
        nlinarith [hx.1.2]
      · intro z hz
        have hzb : y⁻¹ • z ∈ budgetSet p 1 := by
          refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hy.le) (hz.1 i), ?_⟩
          rw [dotProduct_smul, smul_eq_mul]
          exact (inv_mul_le_iff₀ hy).mpr (by simpa using hz.2)
        have he := hx.2 (y⁻¹ • z) hzb
        simp only [map_smul, smul_eq_mul] at he ⊢
        exact (inv_mul_le_iff₀ hy).mp he
    rw [indirectUtility_eq_of_mem hscaled, indirectUtility_eq_of_mem hx,
      map_smul, smul_eq_mul]

/-- The linear utility value has only an income derivative at zero wealth. -/
theorem linear_indirect_origin_derivative {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility D q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  have hc : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility D q.1 1) (p, 0) :=
    by
      have hφ : ContinuousAt (fun q : Fin k → ℝ => indirectUtility D q 1) p :=
        exp_continuousAt_indirectUtility_prices D.continuous.continuousOn hp (by norm_num)
      change ContinuousAt ((fun q : Fin k → ℝ => indirectUtility D q 1) ∘ Prod.fst) (p, 0)
      exact hφ.comp continuousAt_fst
  have h := hasFDerivAt_mul_continuous_zero
    (hasFDerivAt_snd (p := (p, (0 : ℝ)))) rfl hc
  apply h.hasFDerivWithinAt.congr ?_ ?_
  · intro q hq
    exact linear_indirect_scale D hq.1 hq.2
  · exact linear_indirect_scale D hp le_rfl

/-- The utility linearization remains little-o along every budget-feasible moving selection. -/
theorem origin_moving_remainder {k : ℕ} {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {u : (Fin k → ℝ) → ℝ} {D : (Fin k → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivWithinAt u D (nonnegOrthant k) 0)
    {x : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hx : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2) :
    (fun q => u (x q) - u 0 - D (x q)) =o[𝓝[NonnegativeIncomeDomain k] (p, 0)]
      (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) := by
  have hb := budget_selection_isBigO hp hx
  have ht0 : Tendsto (fun q : (Fin k → ℝ) × ℝ => q - (p, 0))
      (𝓝[NonnegativeIncomeDomain k] (p, 0)) (𝓝 0) := by
    have h : Continuous (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) :=
      continuous_id.sub continuous_const
    simpa only [sub_self] using (h.tendsto (p, 0)).mono_left nhdsWithin_le_nhds
  have ht : Tendsto x (𝓝[NonnegativeIncomeDomain k] (p, 0)) (𝓝[nonnegOrthant k] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb.trans_tendsto ht0, hx.mono fun _ h => h.1⟩
  have h := hu.isLittleO.comp_tendsto ht
  simp only [Function.comp_def, sub_zero] at h
  exact h.trans_isBigO hb

/-- Choose an actual consumer optimum when one exists, with zero as a harmless default
elsewhere. -/
noncomputable def selectedDemand {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (q : (Fin k → ℝ) × ℝ) : Fin k → ℝ := by
  classical
  exact if h : ∃ x, x ∈ walrasianDemand u q.1 q.2 then h.choose else 0

/-- Continuity and the economic price-income domain guarantee the selected bundle is an actual
optimum. -/
theorem selectedDemand_mem {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {q : (Fin k → ℝ) × ℝ}
    (hq : q ∈ NonnegativeIncomeDomain k) : selectedDemand u q ∈ walrasianDemand u q.1 q.2 := by
  have h : ∃ x, x ∈ walrasianDemand u q.1 q.2 := proposition_3_D_1 hu hq.1 hq.2
  simpa only [selectedDemand, dite_eq_left h] using h.choose_spec

/-- Continuity and a primitive utility derivative at the origin imply a joint within-domain
value derivative. -/
theorem indirect_zeroIncome_derivative {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {D : (Fin k → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt u D (nonnegOrthant k) 0)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  let x := selectedDemand u
  let z := selectedDemand D
  have hx : ∀ q ∈ NonnegativeIncomeDomain k, x q ∈ walrasianDemand u q.1 q.2 :=
    fun _ hq => selectedDemand_mem hu hq
  have hz : ∀ q ∈ NonnegativeIncomeDomain k, z q ∈ walrasianDemand D q.1 q.2 :=
    fun _ hq => selectedDemand_mem D.continuous.continuousOn hq
  have hxB : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hx q hq).1
  have hzB : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), z q ∈ budgetSet q.1 q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hz q hq).1
  have hrx := origin_moving_remainder hp hD hxB
  have hrz := origin_moving_remainder hp hD hzB
  have hl := linear_indirect_origin_derivative D hp
  have hu0 := exp_indirectUtility_zero_wealth u hp
  have hD0 : indirectUtility D p 0 = 0 := by
    rw [exp_indirectUtility_zero_wealth D hp, map_zero]
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hrx.bound hhalf, hrz.bound hhalf, hl.isLittleO.bound hhalf,
    self_mem_nhdsWithin] with q hxr hzr hlr hq
  have hxq := hx q hq
  have hzq := hz q hq
  have hxu : indirectUtility u q.1 q.2 = u (x q) := indirectUtility_eq_of_mem hxq
  have hzd : indirectUtility D q.1 q.2 = D (z q) := indirectUtility_eq_of_mem hzq
  have hule : u (z q) ≤ u (x q) := hxq.2 _ hzq.1
  have hDle : D (x q) ≤ D (z q) := hzq.2 _ hxq.1
  rw [Real.norm_eq_abs, abs_le] at hxr hzr hlr ⊢
  rw [hD0, hzd] at hlr
  rw [hu0, hxu]
  constructor <;> linarith

/-- Problem 11.2: C¹ utility gives the zero-income derivative, even without unique demand or
local insatiability. -/
theorem problem_11_2_zeroIncome {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    let D := fderivWithin ℝ u (nonnegOrthant k) 0
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  apply indirect_zeroIncome_derivative hu.continuousOn ?_ hp
  exact (hu.differentiableOn (by norm_num) 0 (fun _ => le_rfl)).hasFDerivWithinAt

/-- The income derivative is the greatest marginal utility per price, including the zero-
spending option. -/
theorem origin_slope_isLUB {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    IsLUB (insert 0 (Set.range fun i : Fin k => D (Pi.single i 1) / p i))
      (indirectUtility D p 1) := by
  have hzero : 0 ≤ indirectUtility D p 1 := by
    have h := le_indirectUtility D.continuous.continuousOn hp
      (zero_mem_budgetSet p (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [map_zero] using h
  have hi (i : Fin k) : D (Pi.single i 1) / p i ≤ indirectUtility D p 1 := by
    have hfeas : (p i)⁻¹ • (Pi.single i 1 : Fin k → ℝ) ∈ budgetSet p 1 := by
      refine ⟨fun j => mul_nonneg (inv_nonneg.mpr (hp i).le) ?_, ?_⟩
      · by_cases h : j = i <;> simp [h]
      · simp [dotProduct_smul, dotProduct_single, (hp i).ne']
    have h := le_indirectUtility D.continuous.continuousOn hp hfeas
    simpa only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases ht with rfl | ⟨i, rfl⟩
    · exact hzero
    · exact hi i
  · intro t ht
    have ht0 : 0 ≤ t := ht (Set.mem_insert _ _)
    have hti (i : Fin k) : D (Pi.single i 1) ≤ t * p i :=
      (div_le_iff₀ (hp i)).mp (ht (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    obtain ⟨x, hx⟩ := proposition_3_D_1 D.continuous.continuousOn hp
      (by norm_num : (0 : ℝ) ≤ 1)
    rw [indirectUtility_eq_of_mem hx, fderiv_apply_eq_gradient_dot]
    have hb : gradientVec D ⬝ᵥ x ≤ t * (p ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have h := mul_le_mul_of_nonneg_right (hti i) (hx.1.1 i)
        simpa only [gradientVec_apply, mul_assoc] using h
    exact hb.trans (by nlinarith [hx.1.2])

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuous envelope derivatives and joint expenditure smoothness

Kreps I, Proposition 11.1 and Problem 11.2, pp. 262 and 287.
C¹ primitive utility and locally unique demand imply C¹ indirect utility.
Berge continuity, continuity of the within-orthant gradient, and a locally
positive consumed good make the envelope derivative continuous. No derivative
of demand is needed. A nonzero marginal utility on that consumed good then
gives C¹ expenditure jointly in prices and utility through the implicit income
inverse and the exact duality identities.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The envelope derivative selected using a fixed positively consumed good. -/
noncomputable def indirectDerivativeField {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ) (j : Fin k)
    (q : (Fin k → ℝ) × ℝ) : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ :=
  (fderivWithin ℝ u (nonnegOrthant k) (s q)).comp
    (((q.1 j)⁻¹ • BudgetDiscrepancy (s q)).smulRight (Pi.single j 1 : Fin k → ℝ))

/-- The envelope derivative equals marginal utility per price times the budget discrepancy. -/
theorem indirectDerivativeField_eq {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ) (j : Fin k) (q : (Fin k → ℝ) × ℝ) :
    indirectDerivativeField u s j q =
      (fderivWithin ℝ u (nonnegOrthant k) (s q) (Pi.single j 1) / q.1 j) •
        BudgetDiscrepancy (s q) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [indirectDerivativeField, ContinuousLinearMap.comp_apply, map_smul,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- C¹ primitive utility and a continuous feasible selection give a continuous envelope
derivative field. -/
theorem indirectDerivativeField_continuousAt {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ} {a : (Fin k → ℝ) × ℝ}
    (hsc : ContinuousAt s a) (hs : ∀ᶠ q in 𝓝 a, s q ∈ nonnegOrthant k)
    (j : Fin k) (hp : a.1 j ≠ 0) : ContinuousAt (indirectDerivativeField u s j) a := by
  have hg : ContinuousAt (fun q => fderivWithin ℝ u (nonnegOrthant k) (s q)) a := by
    exact (hu.continuousOn_fderivWithin (uniqueDiffOn_nonnegOrthant k) le_rfl
      (s a) hs.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hsc, hs⟩)
  have hd : ContinuousAt (fun q => dualityDotCLM (s q)) a := by
    simpa only [Function.comp_def, dualityDotLin_apply] using
      dualityDotLin.continuous.continuousAt.comp hsc
  have hb : ContinuousAt (fun q => BudgetDiscrepancy (s q)) a := by
    unfold BudgetDiscrepancy
    fun_prop
  have hcoef : ContinuousAt
      (fun q => fderivWithin ℝ u (nonnegOrthant k) (s q) (Pi.single j 1)) a := by fun_prop
  have hp' : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => q.1 j) a := by fun_prop
  change ContinuousAt (fun q => indirectDerivativeField u s j q) a
  simp_rw [indirectDerivativeField_eq]
  exact (hcoef.div hp' hp).smul hb

/-- C¹ utility, local nonsatiation and locally unique demand imply C¹ indirect utility at
positive prices and income. -/
theorem indirectUtility_contDiffAt_of_unique {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q}) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  obtain ⟨j, hj⟩ := exists_positive_consumption hl ha hx
  have hsc := local_demand_continuousAt hu.continuousOn ha hs
  have hpos : ∀ᶠ q in 𝓝 a, 0 < s q j :=
    ((continuous_apply j).continuousAt.comp hsc).eventually (eventually_gt_nhds hj)
  have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1) continuousAt_fst ha.1
  have hy : ∀ᶠ q in 𝓝 a, 0 < q.2 := continuousAt_snd.eventually (eventually_gt_nhds ha.2)
  have hnear : ∀ᶠ q in 𝓝 a,
      PWDomain q.1 q.2 ∧ walrasianDemand u q.1 q.2 = {s q} ∧ 0 < s q j := by
    filter_upwards [hp, hy, hs, hpos] with q hqp hqy hqs hqpos
    exact ⟨⟨hqp, hqy⟩, hqs, hqpos⟩
  obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hnear
  have hloc (q) (hq : q ∈ U) : ∀ᶠ r in 𝓝 q, walrasianDemand u r.1 r.2 = {s r} := by
    filter_upwards [hUopen.mem_nhds hq] with r hr
    exact (hUsub hr).2.1
  rw [contDiffAt_one_iff]
  refine ⟨indirectDerivativeField u s j, U, hUopen.mem_nhds haU, ?_, ?_⟩
  · intro q hq
    apply ContinuousAt.continuousWithinAt
    apply indirectDerivativeField_continuousAt hu
      (local_demand_continuousAt hu.continuousOn (hUsub hq).1 (hloc q hq)) ?_ j
      ((hUsub hq).1.1 j).ne'
    filter_upwards [hloc q hq] with r hr
    exact (show s r ∈ walrasianDemand u r.1 r.2 by rw [hr]; rfl).1.1
  · intro q hq
    exact proposition_11_1 hu hl (hUsub hq).1 (hloc q hq) j (hUsub hq).2.2

/-- Problem 11.2: primitive C¹ utility gives jointly C¹ expenditure when a consumed good has
nonzero marginal utility. -/
theorem problem_11_2_jointExpenditure {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (j : Fin k) (hj : 0 < s a j)
    (hgrad : fderivWithin ℝ u (nonnegOrthant k) (s a) (Pi.single j 1) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2)
      (a.1, indirectUtility u a.1 a.2) := by
  apply problem_11_3_joint hu.continuousOn hl ha
    (indirectUtility_contDiffAt_of_unique hu hl ha hs)
  rw [(proposition_11_1_partials hu hl ha hs j hj).1]
  exact div_ne_zero hgrad (ha.1 j).ne'

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A one-good nonsmooth-utility counterexample

Kreps I, Problem 11.2, p. 287 asks for an example, with the hint to use one good.
The utility constructed here is `t + max 0 (t - 1)`. It is continuous and
strictly increasing, hence locally nonsatiated, and has unique actual demand
`y/p` at every positive price and nonnegative income. Despite this simple
demand, actual indirect utility is nondifferentiable both in income and in
price at unit price and income. An absolute-value identity proves the kink;
the price result uses the reciprocal change of variable. This is a constructed
solution to the exercise, not a utility formula printed in the book.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- Every strictly increasing one-good utility has the unique affordable maximum y/p. -/
theorem oneGood_demand {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin 1 → ℝ} {y : ℝ} (hp : 0 < p 0) (hy : 0 ≤ y) :
    walrasianDemand (fun x => f (x 0)) p y = {fun _ => y / p 0} := by
  have hx : (fun _ : Fin 1 => y / p 0) ∈ budgetSet p y := by
    constructor
    · intro i; exact div_nonneg hy hp.le
    · simp [dotProduct, mul_div_cancel₀ _ hp.ne']
  have hz (z : Fin 1 → ℝ) (hz : z ∈ budgetSet p y) : z 0 ≤ y / p 0 := by
    apply (le_div_iff₀ hp).mpr
    simpa [dotProduct, mul_comm] using hz.2
  ext z
  constructor
  · intro hm
    have he : z 0 = y / p 0 := le_antisymm (hz z hm.1) (hf.le_iff_le.mp (hm.2 _ hx))
    apply Set.mem_singleton_iff.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using he
  · rintro rfl
    exact ⟨hx, fun z hz' => hf.monotone (hz z hz')⟩

/-- The actual optimized value of a strictly increasing one-good utility is f(y/p). -/
theorem oneGood_indirect {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin 1 → ℝ} {y : ℝ} (hp : 0 < p 0) (hy : 0 ≤ y) :
    indirectUtility (fun x => f (x 0)) p y = f (y / p 0) := by
  apply indirectUtility_eq_of_mem (x := fun _ => y / p 0)
  rw [oneGood_demand hf hp hy]
  rfl

/-- Strictly increasing one-good utility is locally nonsatiated, including at the origin. -/
theorem oneGood_locallyNonsatiated {f : ℝ → ℝ} (hf : StrictMono f) :
    LocallyNonsatiated (nonnegOrthant 1) (utilityPref (fun x => f (x 0))) := by
  intro x hx ε hε
  refine ⟨fun _ => x 0 + ε, ?_, ?_, ?_⟩
  · intro i; exact add_nonneg (hx 0) hε.le
  · unfold euclidDist
    rw [Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    simp
  · have h := hf (show x 0 < x 0 + ε by linarith)
    exact ⟨h.le, not_le.mpr h⟩

/-- A continuous increasing utility with a kink at one, constructed for Problem 11.2. -/
noncomputable def kinkValue (t : ℝ) : ℝ := t + max 0 (t - 1)

/-- The constructed kinked utility is strictly increasing on the real line. -/
theorem kinkValue_strictMono : StrictMono kinkValue := by
  intro a b hab
  have hm : max 0 (a - 1) ≤ max 0 (b - 1) := max_le_max le_rfl (by linarith)
  unfold kinkValue
  linarith

/-- The constructed kinked utility is continuous. -/
theorem kinkValue_continuous : Continuous kinkValue := by unfold kinkValue; fun_prop

/-- An absolute-value identity isolates the kink at one. -/
theorem kinkValue_abs (t : ℝ) : 2 * kinkValue t - 3 * t + 1 = |t - 1| := by
  unfold kinkValue
  by_cases h : t ≤ 1
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right (by linarith), abs_of_pos (by linarith)]; ring

/-- The constructed utility is not differentiable at its positive kink. -/
theorem kinkValue_not_differentiable : ¬ DifferentiableAt ℝ kinkValue 1 := by
  intro h
  have hh : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) 1 := by
    simpa only [Pi.sub_apply, id_eq, kinkValue_abs] using
      ((h.const_mul 2).sub (differentiableAt_id.const_mul 3)).add_const 1
  have hh' : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) (0 + 1) := by simpa using hh
  have ha := hh'.comp 0 (differentiableAt_id.add_const 1)
  simp only [Function.comp_def, add_sub_cancel_right] at ha
  exact not_differentiableAt_abs_zero ha

/-- Actual indirect utility is not differentiable in income at unit price and income. -/
theorem kink_indirect_income :
    ¬ DifferentiableAt ℝ (fun y => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => 1) y) 1 := by
  intro h
  apply kinkValue_not_differentiable
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
  symm
  simpa using oneGood_indirect kinkValue_strictMono (p := fun _ => 1)
    (by norm_num : (0 : ℝ) < 1) hy.le

/-- Actual indirect utility is not differentiable in price at unit price and income. -/
theorem kink_indirect_price :
    ¬ DifferentiableAt ℝ (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => p) 1) 1 := by
  intro h
  have hi : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) 1 :=
    differentiableAt_id.inv (by norm_num)
  have h' : DifferentiableAt ℝ
      (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
        (fun _ => p) 1) ((1 : ℝ)⁻¹) := by simpa using h
  have hc := h'.comp 1 hi
  apply kinkValue_not_differentiable
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  symm
  simpa using oneGood_indirect kinkValue_strictMono (p := fun _ => t⁻¹)
    (inv_pos.mpr ht) (by norm_num : (0 : ℝ) ≤ 1)

/-- Problem 11.2: continuous locally nonsatiated utility and unique demand coexist with both
value-function kinks. -/
theorem problem_11_2_counterexample :
    Continuous (fun x : Fin 1 → ℝ => kinkValue (x 0)) ∧
    LocallyNonsatiated (nonnegOrthant 1) (utilityPref (fun x => kinkValue (x 0))) ∧
    (∀ (p : Fin 1 → ℝ) (y : ℝ), 0 < p 0 → 0 ≤ y →
      walrasianDemand (fun x => kinkValue (x 0)) p y = {fun _ => y / p 0}) ∧
    ¬ DifferentiableAt ℝ (fun y => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => 1) y) 1 ∧
    ¬ DifferentiableAt ℝ (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => p) 1) 1 :=
  ⟨kinkValue_continuous.comp (continuous_apply 0),
    oneGood_locallyNonsatiated kinkValue_strictMono,
    fun _ _ hp hy => oneGood_demand kinkValue_strictMono hp hy,
    kink_indirect_income, kink_indirect_price⟩

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hicksian and Marshallian substitutes and complements

Kreps I, §11.6, pp. 283–284. Definitions use the derivatives of the actual
demand functions. Locally unique Hicksian demand has symmetric cross effects,
including their magnitudes. The primitive-demand Slutsky equation then identifies
the income effect responsible for differences between the uncompensated cross
effects, and gives exact sign thresholds.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A positive cross-price derivative of Hicksian demand defines compensated substitutes. -/
def HicksianSubstitutes {k : ℕ} (h : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) (i j : Fin k) : Prop := 0 < jacobian (fderiv ℝ h p) i j

/-- A negative cross-price derivative of Hicksian demand defines compensated complements. -/
def HicksianComplements {k : ℕ} (h : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) (i j : Fin k) : Prop := jacobian (fderiv ℝ h p) i j < 0

/-- A positive uncompensated cross-price derivative defines gross substitutes. -/
def MarshallianSubstitutes {k : ℕ} (d : DemandFunction k)
    (p : Fin k → ℝ) (y : ℝ) (i j : Fin k) : Prop :=
  0 < priceEffect (fderiv ℝ (Function.uncurry d) (p, y)) i j

/-- A negative uncompensated cross-price derivative defines gross complements. -/
def MarshallianComplements {k : ℕ} (d : DemandFunction k)
    (p : Fin k → ℝ) (y : ℝ) (i j : Fin k) : Prop :=
  priceEffect (fderiv ℝ (Function.uncurry d) (p, y)) i j < 0

/-- Actual Hicksian cross derivatives agree in magnitude, and both compensated sign relations
are symmetric. -/
theorem hicksian_cross_symmetry {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {v : ℝ} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q v = {h q})
    (hD : DifferentiableAt ℝ h p) (i j : Fin k) :
    jacobian (fderiv ℝ h p) i j = jacobian (fderiv ℝ h p) j i ∧
      (HicksianSubstitutes h p i j ↔ HicksianSubstitutes h p j i) ∧
      (HicksianComplements h p i j ↔ HicksianComplements h p j i) := by
  have he := hicksian_derivative_symmetric hu hp hh hD.hasFDerivAt i j
  exact ⟨he, by unfold HicksianSubstitutes; rw [he],
    by unfold HicksianComplements; rw [he]⟩

/-- The difference between actual uncompensated cross effects is exactly their difference in
income effects. -/
theorem cross_price_income_decomposition {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) (i j : Fin k) :
    let D := fderiv ℝ (Function.uncurry d) (p, y)
    let H := jacobian (fderiv ℝ h p)
    priceEffect D i j = H i j - wealthEffect D i * d p y j ∧
      priceEffect D i j - priceEffect D j i =
        wealthEffect D j * d p y i - wealthEffect D i * d p y j := by
  dsimp only
  have he := (slutsky_equation_local hu hl hpy hd hh hD.hasFDerivAt).fderiv
  have hm := congrArg jacobian he
  rw [jacobian_slutsky_comp] at hm
  have hs := (proposition_11_12 hu hl hpy hd hh hD.hasFDerivAt).2 i j
  rw [hm]
  simp only [slutskyMatrix, Matrix.of_apply] at hs ⊢
  constructor <;> linarith

/-- Gross substitution or complementarity depends on the compensated cross effect relative to
the income effect. -/
theorem cross_price_sign_threshold {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) (i j : Fin k) :
    let income := wealthEffect (fderiv ℝ (Function.uncurry d) (p, y)) i * d p y j
    (MarshallianSubstitutes d p y i j ↔ income < jacobian (fderiv ℝ h p) i j) ∧
      (MarshallianComplements d p y i j ↔ jacobian (fderiv ℝ h p) i j < income) := by
  dsimp only
  unfold MarshallianSubstitutes MarshallianComplements
  rw [(cross_price_income_decomposition hu hl hpy hd hh hD i j).1]
  exact ⟨sub_pos, sub_neg⟩

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Opposite uncompensated cross-price signs

Kreps I, §11.6, p. 283 notes that Marshallian cross effects may have opposite
signs. The constructed witness is `u(x) = -exp(-x₁) + x₂`, a smooth locally
nonsatiated utility on the entire nonnegative orthant. The exact unique demand
formula is proved by a global exponential supporting inequality. Its quantities
stay positive near prices `(1,exp 2)` and income `2+exp 2`, so this formula is
actual demand on a full parameter neighborhood. The two uncompensated cross
derivatives there are `exp(-2)` and `-exp(-2)`. This utility is a constructed
witness of the discussion, not a literal utility printed in Kreps.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A smooth quasilinear utility giving opposite uncompensated cross-price effects. -/
noncomputable def asymmetricUtility (x : Fin 2 → ℝ) : ℝ := -Real.exp (-x 0) + x 1

/-- The negative exponential lies below its tangent. -/
theorem negativeExp_support (a b : ℝ) :
    -Real.exp (-b) + Real.exp (-a) ≤ Real.exp (-a) * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b))
    (Real.exp_pos (-a)).le
  rw [← Real.exp_add] at h
  have he : -a + (a - b) = -b := by ring
  rw [he] at h
  nlinarith

/-- The negative exponential lies strictly below its tangent away from contact. -/
theorem negativeExp_support_strict {a b : ℝ} (hab : b ≠ a) :
    -Real.exp (-b) + Real.exp (-a) < Real.exp (-a) * (b - a) := by
  have h := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (show a - b ≠ 0 by exact sub_ne_zero.mpr (Ne.symm hab)))
    (Real.exp_pos (-a))
  rw [← Real.exp_add] at h
  have he : -a + (a - b) = -b := by ring
  rw [he] at h
  nlinarith

/-- Budget exhaustion and the exponential marginal ratio characterize the unique global optimum. -/
theorem asymmetricUtility_demand {p x : Fin 2 → ℝ} {y : ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant 2) (hb : p ⬝ᵥ x = y)
    (hf : Real.exp (-x 0) = p 0 / p 1) :
    walrasianDemand asymmetricUtility p y = {x} := by
  have hbudget (z : Fin 2 → ℝ) (hz : z ∈ budgetSet p y) :
      (p 0 / p 1) * (z 0 - x 0) + z 1 - x 1 ≤ 0 := by
    have h := hz.2
    rw [← hb] at h
    simp only [dotProduct, Fin.sum_univ_two] at h
    have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hp 1).le
    convert hdiv using 1
    field_simp [(hp 1).ne']
    ring
  have hbest (z : Fin 2 → ℝ) (hz : z ∈ budgetSet p y) :
      asymmetricUtility z ≤ asymmetricUtility x := by
    have hs := negativeExp_support (x 0) (z 0)
    rw [hf] at hs
    have hb' := hbudget z hz
    unfold asymmetricUtility
    linarith
  ext z
  constructor
  · intro hm
    have he : z 0 = x 0 := by
      by_contra hn
      have hs := negativeExp_support_strict hn
      rw [hf] at hs
      have hb' := hbudget z hm.1
      have hh := hm.2 x ⟨hx, hb.le⟩
      unfold asymmetricUtility at hh
      linarith
    have he1 : z 1 = x 1 := by
      have hh := hm.2 x ⟨hx, hb.le⟩
      have hb' := hbudget z hm.1
      rw [he] at hb'
      unfold asymmetricUtility at hh
      rw [he] at hh
      linarith
    apply Set.mem_singleton_iff.mpr
    funext i
    fin_cases i
    · exact he
    · exact he1
  · rintro rfl
    exact ⟨⟨hx, hb.le⟩, hbest⟩

/-- The interior demand formula of the exponential quasilinear utility. -/
noncomputable def asymmetricDemand (p : Fin 2 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  ![Real.log (p 1 / p 0), (y - p 0 * Real.log (p 1 / p 0)) / p 1]

/-- Where its coordinates are nonnegative, the formula is the complete actual demand
correspondence. -/
theorem asymmetricDemand_optimal {p : Fin 2 → ℝ} {y : ℝ} (hp : StrictlyPositive p)
    (hx : asymmetricDemand p y ∈ nonnegOrthant 2) :
    walrasianDemand asymmetricUtility p y = {asymmetricDemand p y} := by
  apply asymmetricUtility_demand hp hx
  · simp only [asymmetricDemand, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(hp 1).ne']
    ring
  · simp only [asymmetricDemand, Matrix.cons_val_zero, Real.exp_neg]
    rw [Real.exp_log (div_pos (hp 1) (hp 0)), inv_div]

/-- At the selected price-income point, both demanded quantities are strictly positive. -/
theorem asymmetricDemand_base :
    asymmetricDemand ![1, Real.exp 2] (2 + Real.exp 2) = ![2, 1] := by
  ext i
  fin_cases i <;> simp [asymmetricDemand, Real.exp_ne_zero]

/-- The counterexample utility is smooth on the entire commodity space. -/
theorem asymmetricUtility_smooth : ContDiff ℝ ⊤ asymmetricUtility := by
  unfold asymmetricUtility
  fun_prop

/-- Increasing the second good slightly establishes local nonsatiation everywhere in the
orthant. -/
theorem asymmetricUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref asymmetricUtility) := by
  intro x hx ε hε
  refine ⟨![x 0, x 1 + ε], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx 0
    · exact add_nonneg (hx 1) hε.le
  · unfold euclidDist
    rw [Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    simp [Fin.sum_univ_two]
  · change asymmetricUtility x ≤ asymmetricUtility ![x 0, x 1 + ε] ∧
      ¬ asymmetricUtility ![x 0, x 1 + ε] ≤ asymmetricUtility x
    dsimp [asymmetricUtility]
    constructor <;> linarith

/-- The interior demand formula is continuous at the selected positive price-income point. -/
theorem asymmetricDemand_continuous :
    ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ => asymmetricDemand q.1 q.2)
      (![1, Real.exp 2], 2 + Real.exp 2) := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ => Real.log (q.1 1 / q.1 0)) _
    fun_prop (disch := norm_num [Real.exp_ne_zero])
  · change ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ =>
      (q.2 - q.1 0 * Real.log (q.1 1 / q.1 0)) / q.1 1) _
    fun_prop (disch := norm_num [Real.exp_ne_zero])

/-- The formula is actual unique demand throughout a full price-income neighborhood. -/
theorem asymmetricDemand_local_optimal :
    ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      walrasianDemand asymmetricUtility q.1 q.2 = {asymmetricDemand q.1 q.2} := by
  have hp : StrictlyPositive (![1, Real.exp 2] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hpn : ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      StrictlyPositive q.1 := positive_near continuousAt_fst hp
  have hx : ∀ i, ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      0 < asymmetricDemand q.1 q.2 i := by
    intro i
    apply ((continuous_apply i).continuousAt.comp asymmetricDemand_continuous).eventually
    apply eventually_gt_nhds
    change 0 < asymmetricDemand ![1, Real.exp 2] (2 + Real.exp 2) i
    rw [asymmetricDemand_base]
    fin_cases i <;> norm_num
  filter_upwards [hpn, eventually_all.mpr hx] with q hq hqx
  exact asymmetricDemand_optimal hq (fun i => (hqx i).le)

/-- The first good has a positive response to the second price. -/
theorem asymmetric_price_one :
    HasDerivAt (fun t => asymmetricDemand ![1, t] (2 + Real.exp 2) 0)
      (Real.exp 2)⁻¹ (Real.exp 2) := by
  simpa [asymmetricDemand] using Real.hasDerivAt_log (Real.exp_ne_zero 2)

/-- The second good has a negative response to the first price. -/
theorem asymmetric_price_zero :
    HasDerivAt (fun t => asymmetricDemand ![t, Real.exp 2] (2 + Real.exp 2) 1)
      (-(Real.exp 2)⁻¹) 1 := by
  have hl : HasDerivAt (fun t : ℝ => Real.log (Real.exp 2 / t)) (-1) 1 := by
    have hd := (hasDerivAt_const (1 : ℝ) (Real.exp 2)).div
      (hasDerivAt_id (1 : ℝ)) (by norm_num)
    have hh := hd.log (by simp)
    simpa [Pi.div_apply, id_eq, Real.exp_ne_zero] using hh
  have hm := (hasDerivAt_id (1 : ℝ)).mul hl
  have hd := ((hasDerivAt_const (1 : ℝ) (2 + Real.exp 2)).sub hm).div_const (Real.exp 2)
  convert hd using 1
  · ext t; simp [asymmetricDemand]
  · norm_num [Real.log_exp, div_eq_mul_inv]

/-- Section 11.6: actual locally unique demand has opposite uncompensated cross-price signs. -/
theorem asymmetric_cross_effects :
    (∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      walrasianDemand asymmetricUtility q.1 q.2 = {asymmetricDemand q.1 q.2}) ∧
    0 < deriv (fun t => asymmetricDemand ![1, t] (2 + Real.exp 2) 0) (Real.exp 2) ∧
      deriv (fun t => asymmetricDemand ![t, Real.exp 2] (2 + Real.exp 2) 1) 1 < 0 := by
  refine ⟨asymmetricDemand_local_optimal, ?_, ?_⟩
  · rw [asymmetric_price_one.deriv]
    positivity
  · rw [asymmetric_price_zero.deriv]
    exact neg_neg_of_pos (inv_pos.mpr (Real.exp_pos 2))

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite Hicks and Slutsky compensation

Kreps I, §11.1 and Figure 11.1, pp. 259–261. The old bundle remains affordable
under Slutsky compensation, and utility increases strictly exactly when that
bundle ceases to be optimal. Hicks compensation costs weakly less, with strict
inequality exactly when Slutsky compensation raises utility. The figure's A,
B and C are actual optimal bundles. A smooth utility witness realizes the
strict configuration after a rise in the second price. The book supplies no
utility formula for the drawing, so the witness is explicitly constructed here.

Despite differing finite compensation, Hicks and Slutsky demand derivatives
agree at the original price-income point, proved directly by the chain rule
and actual demand duality. No global unique demand assumption is added.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The complete demand correspondence when new income exactly purchases the original bundle. -/
def SlutskyCompensatedDemand {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (x q : Fin k → ℝ) : Set (Fin k → ℝ) := walrasianDemand u q (q ⬝ᵥ x)

/-- A one-good price change changes the income needed to repurchase the old bundle by price
change times old quantity. -/
theorem slutsky_compensation_wealth {k : ℕ} {p x : Fin k → ℝ} {y t : ℝ}
    (hb : p ⬝ᵥ x = y) (i : Fin k) :
    (p + t • Pi.single i 1) ⬝ᵥ x = y + t * x i := by
  simp [add_dotProduct, smul_dotProduct, hb]

/-- Slutsky compensation weakly improves utility, strictly exactly when the original bundle is
no longer optimal. -/
theorem slutsky_compensation_utility {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {x q s : Fin k → ℝ} (hx : x ∈ nonnegOrthant k)
    (hs : s ∈ SlutskyCompensatedDemand u x q) :
    u x ≤ u s ∧ (u x < u s ↔ x ∉ SlutskyCompensatedDemand u x q) := by
  have hg := hs.2 x ⟨hx, le_rfl⟩
  refine ⟨hg, ?_⟩
  constructor
  · intro h hxopt
    exact not_lt_of_ge (hxopt.2 s hs.1) h
  · intro hn
    by_contra h
    have he := le_antisymm (le_of_not_gt h) hg
    exact hn ⟨⟨hx, le_rfl⟩, fun z hz => (hs.2 z hz).trans he.le⟩

/-- Hicks compensation costs weakly less, strictly exactly when the original bundle does not
minimize the new cost. -/
theorem hicks_compensation_le_slutsky {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {x q h : Fin k → ℝ} (hx : x ∈ nonnegOrthant k)
    (hh : h ∈ hicksianDemand u q (u x)) :
    expenditure u q (u x) ≤ q ⬝ᵥ x ∧
      (expenditure u q (u x) < q ⬝ᵥ x ↔ x ∉ hicksianDemand u q (u x)) := by
  rw [expenditure_eq_of_mem hh]
  have he := hh.2 x ⟨hx, le_rfl⟩
  refine ⟨he, ?_⟩
  constructor
  · intro ht hxopt
    exact not_lt_of_ge (hxopt.2 h hh.1) ht
  · intro hn
    by_contra ht
    have heq := le_antisymm he (le_of_not_gt ht)
    exact hn ⟨⟨hx, le_rfl⟩, fun z hz => heq ▸ hh.2 z hz⟩

/-- With continuous locally nonsatiated utility, strictly higher Slutsky utility is equivalent
to strictly higher compensation cost. -/
theorem compensation_strict_iff {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {x q h s : Fin k → ℝ} (hq : StrictlyPositive q)
    (hux : u 0 ≤ u x) (hh : h ∈ hicksianDemand u q (u x))
    (hs : s ∈ SlutskyCompensatedDemand u x q) :
    expenditure u q (u x) < q ⬝ᵥ x ↔ u x < u s := by
  rw [expenditure_eq_of_mem hh]
  constructor
  · intro hcost
    obtain ⟨z, hz, hzb, hbetter⟩ := exists_better_affordable hl q hh.1.1 hcost
    have hg : u h < u z := (representsOn_utilityPref _ u).strict_iff hz hh.1.1 |>.mp hbetter
    exact hh.1.2.trans_lt (hg.trans_le (hs.2 z ⟨hz, hzb.le⟩))
  · intro hg
    obtain ⟨a, ha, ha1, hau⟩ := exp_exists_scale_down hu hs.1.1 hg
    have hne : s ≠ 0 := by intro he; rw [he] at hg; linarith
    have hpos := exp_dotProduct_pos hq hs.1.1 hne
    have hc := hh.2 (a • s) ⟨fun i => mul_nonneg ha.le (hs.1.1 i), hau.le⟩
    rw [dotProduct_smul, smul_eq_mul] at hc
    exact (hc.trans_lt (mul_lt_of_lt_one_left hpos ha1)).trans_le hs.1.2

/-- The actual Hicks and Slutsky compensated demand functions have the same derivative at the
original prices. -/
theorem compensated_derivatives_agree {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) :
    fderiv ℝ (fun q => d q (q ⬝ᵥ d p y)) p = fderiv ℝ h p := by
  have hx : d p y ∈ walrasianDemand u p y := by rw [hd.self_of_nhds]; rfl
  have hb : p ⬝ᵥ d p y = y :=
    proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  have hm : HasFDerivAt (fun q => q ⬝ᵥ d p y) (dualityDotCLM (d p y)) p :=
    by
      convert (dualityDotCLM (d p y)).hasFDerivAt (x := p) using 1
      funext q
      rw [dualityDotCLM_apply]
      exact dotProduct_comm q (d p y)
  have hd' : HasFDerivAt (Function.uncurry d) (fderiv ℝ (Function.uncurry d) (p, y))
      (p, p ⬝ᵥ d p y) := by rw [hb]; exact hD.hasFDerivAt
  exact (hd'.comp p ((hasFDerivAt_id p).prodMk hm)).fderiv.trans
    (slutsky_equation_local hu hl hpy hd hh hD.hasFDerivAt).fderiv.symm

/-- Figure 11.1: actual bundles A and B are indifferent, C is strictly preferred, and the Hicks
budget is strictly smaller. -/
theorem figure_11_1 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p q A B C : Fin k → ℝ} {y : ℝ} (hy : 0 < y) (hq : StrictlyPositive q)
    (hA : A ∈ walrasianDemand u p y) (hB : B ∈ hicksianDemand u q (u A))
    (hC : C ∈ SlutskyCompensatedDemand u A q)
    (hchange : A ∉ SlutskyCompensatedDemand u A q) :
    u B = u A ∧ u A < u C ∧
      expenditure u q (u A) < q ⬝ᵥ A ∧
      B ∈ walrasianDemand u q (expenditure u q (u A)) := by
  obtain ⟨z, hz, hzb, hbetter⟩ := exists_better_affordable hl p
    (show (0 : Fin k → ℝ) ∈ nonnegOrthant k from fun _ => le_rfl)
    (show p ⬝ᵥ 0 < y by simpa using hy)
  have hg : u 0 < u z :=
    (representsOn_utilityPref _ u).strict_iff hz (fun _ => le_rfl) |>.mp hbetter
  have hu0 : u 0 < u A := hg.trans_le (hA.2 z ⟨hz, hzb.le⟩)
  have hgain := (slutsky_compensation_utility hA.1.1 hC).2.mpr hchange
  refine ⟨proposition_3_E_3_ii hu hq hu0.le hB, hgain,
    (compensation_strict_iff hu hl hq hu0.le hB hC).mpr hgain, ?_⟩
  rw [← equation_3_E_4_left (representsOn_utilityPref _ u) hu hl hq]
  · exact hB
  · exact hu0
  · exact ⟨A, hA.1.1, le_rfl⟩

/-- A smooth locally nonsatiated utility realizes the strict A–B–C configuration following a
second-price rise. -/
theorem figure_11_1_witness :
    let p : Fin 2 → ℝ := ![1, Real.exp 2]
    let q : Fin 2 → ℝ := ![1, Real.exp 3]
    let A : Fin 2 → ℝ := ![2, 1]
    A ∈ walrasianDemand asymmetricUtility p (2 + Real.exp 2) ∧
      p 1 < q 1 ∧ ∃ B C : Fin 2 → ℝ,
        B ∈ hicksianDemand asymmetricUtility q (asymmetricUtility A) ∧
        C ∈ SlutskyCompensatedDemand asymmetricUtility A q ∧
        asymmetricUtility B = asymmetricUtility A ∧
        asymmetricUtility A < asymmetricUtility C ∧
        expenditure asymmetricUtility q (asymmetricUtility A) < q ⬝ᵥ A := by
  dsimp only
  have hp : StrictlyPositive (![1, Real.exp 2] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hq : StrictlyPositive (![1, Real.exp 3] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hA0 : (![2, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i; fin_cases i <;> norm_num
  have hA : (![2, 1] : Fin 2 → ℝ) ∈
      walrasianDemand asymmetricUtility ![1, Real.exp 2] (2 + Real.exp 2) := by
    have h := asymmetricDemand_optimal hp (by rw [asymmetricDemand_base]; exact hA0)
    rw [h, asymmetricDemand_base]
    rfl
  have hcost : (![1, Real.exp 3] : Fin 2 → ℝ) ⬝ᵥ ![2, 1] = 2 + Real.exp 3 := by
    simp [dotProduct, Fin.sum_univ_two]
  let C := asymmetricDemand ![1, Real.exp 3] (2 + Real.exp 3)
  have hC0 : C ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · norm_num [C, asymmetricDemand]
    · change 0 ≤ (2 + Real.exp 3 - 1 * Real.log (Real.exp 3 / 1)) / Real.exp 3
      simp only [div_one, Real.log_exp, one_mul]
      apply div_nonneg _ (Real.exp_pos 3).le
      linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)]
  have hopt := asymmetricDemand_optimal hq hC0
  have hC : C ∈ SlutskyCompensatedDemand asymmetricUtility ![2, 1] ![1, Real.exp 3] := by
    unfold SlutskyCompensatedDemand
    rw [hcost, hopt]
    rfl
  have hchange : (![2, 1] : Fin 2 → ℝ) ∉
      SlutskyCompensatedDemand asymmetricUtility ![2, 1] ![1, Real.exp 3] := by
    unfold SlutskyCompensatedDemand
    rw [hcost, hopt]
    intro he
    have he0 := congrFun (Set.mem_singleton_iff.mp he) 0
    norm_num [asymmetricDemand] at he0
  have hu := asymmetricUtility_smooth.continuous.continuousOn (s := nonnegOrthant 2)
  obtain ⟨B, hB⟩ := exercise_3_E_3 hu hq ⟨![2, 1], hA0, le_rfl⟩
  have hf := figure_11_1 hu asymmetricUtility_locallyNonsatiated
    (by positivity : 0 < 2 + Real.exp 2) hq hA hB hC hchange
  exact ⟨hA, Real.exp_lt_exp.mpr (by norm_num), B, C, hB, hC, hf.1, hf.2.1, hf.2.2.1⟩

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hessians, symmetry and concavity

Kreps I, Definition 11.11 and the accompanying mathematical facts, p. 280.
The Hessian is the matrix of the derivative of the utility derivative. Primitive
C² smoothness on an open convex domain yields symmetry and the equivalence
between concavity and a negative semidefinite Hessian. Negative definiteness
suffices for strict concavity. Convexity of the domain is explicit: the zero
function on the punctured line is smooth with zero Hessian but is not concave
on that nonconvex domain in Mathlib's standard sense.

The matrix definition and seven supporting calculus proofs are selected adapted
copies from `MWGClassicalDemand/AppendixMJ.lean` and `AppendixMCHessian.lean`,
under `MicroeconomicTheory/03_ClassicalDemand/`, revision
`9fa10bffa67d6e9286dd41d9274a5539799bb1f7`. Their proofs and names are retained
with the receiving namespace and focused imports. The C² wrappers, source
definition and open-domain counterexample are new. These are selected excerpts,
not additional whole-module copies.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology
variable {N : ℕ}

/-- **Section M.J** (MWG, p. 955). The Hessian matrix `D²f(x)` of a second derivative
`D2 = D(∇f)(x)`: entries `∂²f/∂xₙ∂xₘ = D2 eₙ eₘ`. -/
def hessianMatrix (D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun n m => D2 (Pi.single n 1) (Pi.single m 1)

/-- The quadratic form of the Hessian matrix is `z·D²f(x)z = D2 z z`. -/
theorem hessianMatrix_quad (D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) (z : Fin N → ℝ) :
    z ⬝ᵥ (hessianMatrix D2).mulVec z = D2 z z := by
  have hz : z = ∑ n, z n • (Pi.single n 1 : Fin N → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hz]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    hessianMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Along the line `t ↦ x + tz`, the derivative of `t ↦ ∇f(x + tz)·z` at `0` is `D2 z z`. -/
theorem mj_line_second_deriv {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x : Fin N → ℝ}
    (h2 : HasFDerivAt (fderiv ℝ f) D2 x) (z : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • z) z) (D2 z z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
  have h2' : HasFDerivAt (fderiv ℝ f) D2 (x + (0 : ℝ) • z) := by simpa using h2
  have hc := h2'.comp_hasDerivAt (0 : ℝ) h1
  have := hc.clm_apply (hasDerivAt_const (0 : ℝ) z)
  simpa using this

/-- If `f` is differentiable near `x`, then near `t = 0` the line restriction has derivative
`∇f(x + tz)·z`. -/
theorem mj_line_deriv_eventually {f : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (z : Fin N → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • z)) (fderiv ℝ f (x + t • z) z) t := by
  have hpath : Tendsto (fun t : ℝ => x + t • z) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hpath.eventually hdiff] with t ht
  exact mc_line_hasDerivAt_at ht.hasFDerivAt

/-- The derivative of `t ↦ ∇f(x + tz)·z` at any `s`, from the second derivative at `x + sz`. -/
theorem mc_line_second_deriv_at {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x z : Fin N → ℝ} {s : ℝ}
    (h2 : HasFDerivAt (fderiv ℝ f) D2 (x + s • z)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • z) z) (D2 z z) s := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z s := by
    simpa using ((hasDerivAt_id s).smul_const z).const_add x
  have hc := h2.comp_hasDerivAt s h1
  have := hc.clm_apply (hasDerivAt_const s z)
  simpa using this

/-- A positive second directional derivative at `x` puts `f` strictly above its tangent line
along `z`, just to the right of `0`. -/
theorem mc_eventually_gt_of_quad_pos {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x z : Fin N → ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (h2 : HasFDerivAt (fderiv ℝ f) D2 x)
    (hpos : 0 < D2 z z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f x + t * fderiv ℝ f x z < f (x + t • z) := by
  have hψ := mj_line_second_deriv h2 z
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f x z < fderiv ℝ f (x + t • z) z := by
    filter_upwards [hψ.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht
    linarith
  obtain ⟨δ, hδ, hδset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨ε, hε, hεset⟩ := Metric.eventually_nhds_iff.mp (mj_line_deriv_eventually hdiff z)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with t ht
  have htδ : t < δ := ht.2.trans_le (min_le_left _ _)
  have htε : t < ε := ht.2.trans_le (min_le_right _ _)
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
      (fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) s := by
    intro s hs
    have hd := hεset (show dist s 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
    exact (hd.sub ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp)
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
    (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) ht.1
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le, hs.2.le⟩)
  have hcpos : 0 < fderiv ℝ f (x + c • z) z - fderiv ℝ f x z := by
    exact sub_pos.mpr (hδset ⟨hc.1, hc.2.trans htδ⟩)
  rw [hcs, sub_zero, lt_div_iff₀ ht.1, zero_mul] at hcpos
  simp only [zero_smul, add_zero, zero_mul, sub_zero] at hcpos
  linarith

/-- **Theorem M.C.2** (MWG, p. 933). On an open convex set, `f` is concave if and only if
`D²f(y)` is negative semidefinite at every `y ∈ A`. -/
theorem theorem_M_C_2 {A : Set (Fin N → ℝ)} (hAo : IsOpen A) (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {D2 : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ y ∈ A, DifferentiableAt ℝ f y) (h2 : ∀ y ∈ A, HasFDerivAt (fderiv ℝ f) (D2 y) y) :
    ConcaveOn ℝ A f ↔ ∀ y ∈ A, NegSemidef (hessianMatrix (D2 y)) := by
  have hf' : ∀ y ∈ A, HasFDerivAt f (fderiv ℝ f y) y := fun y hy => (hf y hy).hasFDerivAt
  constructor
  · intro hc y hy z
    rw [hessianMatrix_quad]
    by_contra hpos
    push Not at hpos
    have hdiff : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w :=
      Filter.mem_of_superset (hAo.mem_nhds hy) fun w hw => hf w hw
    have hev := mc_eventually_gt_of_quad_pos hdiff (h2 y hy) hpos
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • z ∈ A := by
      have hpath : Tendsto (fun t : ℝ => y + t • z) (𝓝 0) (𝓝 y) := by
        have : Continuous (fun t : ℝ => y + t • z) := by fun_prop
        simpa using this.tendsto 0
      exact (hpath.eventually (hAo.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htA⟩ := (hev.and hmem).exists
    have := theorem_M_C_1_necessity hf' hc hy htA
    rw [map_smul, smul_eq_mul] at this
    linarith
  · intro hnsd
    apply theorem_M_C_1_sufficiency (f' := fun y => fderiv ℝ f y) hA
    intro x hx z hxz
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ A := by
      intro t ht
      have : x + t • z = t • (x + z) + (1 - t) • x := by module
      rw [this]
      exact hA hxz hx ht.1 (by linarith [ht.2]) (by ring)
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • z) z) (D2 (x + t • z) z z) t :=
      fun t ht => mc_line_second_deriv_at (h2 _ (hseg t ht))
    have hψle : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ f (x + t • z) z ≤ fderiv ℝ f x z := by
      intro t ht
      rcases ht.1.lt_or_eq with ht0 | ht0
      · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
          (fun s : ℝ => fderiv ℝ f (x + s • z) z) (fun s => D2 (x + s • z) z z) ht0
          (fun s hs => (hψ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        have hneg : D2 (x + c • z) z z ≤ 0 := by
          have := hnsd _ (hseg c ⟨hc.1.le, hc.2.le.trans ht.2⟩) z
          rwa [hessianMatrix_quad] at this
        rw [hcs, div_nonpos_iff] at hneg
        simp only [zero_smul, add_zero, sub_zero] at hneg
        rcases hneg with h | h <;> linarith [h.1, h.2]
      · rw [← ht0, zero_smul, add_zero]
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
      (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) one_pos
      (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s hs))).sub
        ((hasDerivAt_id s).mul_const _)).continuousAt.continuousWithinAt)
      (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s ⟨hs.1.le, hs.2.le⟩))).sub
          ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp))
    have := hψle c ⟨hc.1.le, hc.2.le⟩
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, div_one] at hcs
    linarith

/-- **Theorem M.C.2** (MWG, p. 933), strict part. If `D²f(y)` is negative definite at every
`y ∈ A`, then `f` is strictly concave on `A`. -/
theorem theorem_M_C_2_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {D2 : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ y ∈ A, DifferentiableAt ℝ f y) (h2 : ∀ y ∈ A, HasFDerivAt (fderiv ℝ f) (D2 y) y)
    (hnd : ∀ y ∈ A, NegDef (hessianMatrix (D2 y))) : StrictConcaveOn ℝ A f := by
  have hf' : ∀ y ∈ A, HasFDerivAt f (fderiv ℝ f y) y := fun y hy => (hf y hy).hasFDerivAt
  apply theorem_M_C_1_strict (f' := fun y => fderiv ℝ f y) hA
  intro x hx z hz hxz
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ A := by
    intro t ht
    have : x + t • z = t • (x + z) + (1 - t) • x := by module
    rw [this]
    exact hA hxz hx ht.1 (by linarith [ht.2]) (by ring)
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • z) z) (D2 (x + t • z) z z) t :=
    fun t ht => mc_line_second_deriv_at (h2 _ (hseg t ht))
  have hψlt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • z) z < fderiv ℝ f x z := by
    intro t ht
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ => fderiv ℝ f (x + s • z) z) (fun s => D2 (x + s • z) z z) ht.1
      (fun s hs => (hψ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hneg : D2 (x + c • z) z z < 0 := by
      have := hnd _ (hseg c ⟨hc.1.le, hc.2.le.trans ht.2⟩) z hz
      rwa [hessianMatrix_quad] at this
    rw [hcs, div_neg_iff] at hneg
    simp only [zero_smul, add_zero, sub_zero] at hneg
    rcases hneg with h | h
    · linarith [h.2, ht.1]
    · linarith [h.1]
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
    (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) one_pos
    (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s hs))).sub
      ((hasDerivAt_id s).mul_const _)).continuousAt.continuousWithinAt)
    (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s ⟨hs.1.le, hs.2.le⟩))).sub
        ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp))
  have := hψlt c ⟨hc.1, hc.2.le⟩
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, div_one] at hcs
  linarith


/-- Definition 11.11(a): the matrix of second partial derivatives of utility. -/
noncomputable def utilityHessian (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := hessianMatrix (fderiv ℝ (fderiv ℝ f) x)

/-- On an open domain, C² utility has symmetric second partial derivatives. -/
theorem utilityHessian_symmetric {A : Set (Fin N → ℝ)} (hA : IsOpen A)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A) {x : Fin N → ℝ}
    (hx : x ∈ A) (i j : Fin N) : utilityHessian f x i j = utilityHessian f x j i := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hA (by norm_num)
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hA.mem_nhds hx] with y hy
    exact ((hf.differentiableOn (by norm_num) y hy).differentiableAt
      (hA.mem_nhds hy)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually he
    ((hg.differentiableOn_one x hx).differentiableAt (hA.mem_nhds hx)).hasFDerivAt
    (Pi.single i 1) (Pi.single j 1)

/-- On an open convex domain, C² utility is concave exactly when its Hessian is negative
semidefinite everywhere. -/
theorem concave_iff_hessian_nonpositive {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    (hAc : Convex ℝ A) {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, NegSemidef (utilityHessian f x) := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hAo (by norm_num)
  exact theorem_M_C_2 hAo hAc
    (fun x hx => (hf.differentiableOn (by norm_num) x hx).differentiableAt (hAo.mem_nhds hx))
    (fun x hx => ((hg.differentiableOn_one x hx).differentiableAt
      (hAo.mem_nhds hx)).hasFDerivAt)

/-- A negative definite Hessian gives strict concavity on the open convex domain. -/
theorem strictlyConcave_of_hessian_negative {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    (hAc : Convex ℝ A) {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A)
    (hn : ∀ x ∈ A, NegDef (utilityHessian f x)) : StrictConcaveOn ℝ A f := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hAo (by norm_num)
  exact theorem_M_C_2_strict hAc
    (fun x hx => (hf.differentiableOn (by norm_num) x hx).differentiableAt (hAo.mem_nhds hx))
    (fun x hx => ((hg.differentiableOn_one x hx).differentiableAt
      (hAo.mem_nhds hx)).hasFDerivAt) hn

/-- An open domain alone is insufficient: constant utility on the punctured line has zero
curvature but its domain is not convex. -/
theorem open_domain_needs_convexity :
    IsOpen {x : ℝ | x ≠ 0} ∧ ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ x : ℝ, deriv (deriv (fun _ : ℝ => (0 : ℝ))) x = 0) ∧
      ¬ ConcaveOn ℝ {x : ℝ | x ≠ 0} (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨isOpen_ne, contDiff_const, ?_, ?_⟩
  · intro x; simp
  · intro h
    have hh := h.1 (show (-1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
      (show (1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num at hh

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ParabolicContours.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# Global minimization on parabolic contours

Supporting mathematics for the literal Figure 10.2 construction (Kreps I, pp. 251–252).
Square completion gives the constrained minimizer and its exact expenditure, including
corner solutions. The minimum stays strictly left of a positive horizontal intercept.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- Nonnegative minimizer of a strictly convex quadratic cost. -/
noncomputable def QuadraticInput (a p d : ℝ) : ℝ := max 0 (a - p / (2 * d))

/-- Completing the square gives the global constrained quadratic minimum. -/
theorem quadraticInput_minimizes {a p d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    p * QuadraticInput a p d + d * (a - QuadraticInput a p d) ^ 2 ≤
      p * t + d * (a - t) ^ 2 := by
  let b := a - p / (2 * d)
  have hb : 2 * d * b = 2 * d * a - p := by
    dsimp [b]
    field_simp
  by_cases hb0 : b ≤ 0
  · have hz : QuadraticInput a p d = 0 := max_eq_left hb0
    rw [hz]
    have hlin : 0 ≤ p - 2 * d * a := by nlinarith
    nlinarith [mul_nonneg hd.le (sq_nonneg t), mul_nonneg hlin ht]
  · have hz : QuadraticInput a p d = b := max_eq_right (le_of_not_ge hb0)
    rw [hz]
    have he := congrArg (fun r : ℝ => r * (t - b)) hb
    nlinarith [mul_nonneg hd.le (sq_nonneg (t - b))]

/-- The quadratic minimizer is between zero and the contour's horizontal intercept. -/
theorem quadraticInput_bounds {a p d : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hd : 0 < d) :
    0 ≤ QuadraticInput a p d ∧ QuadraticInput a p d ≤ a := by
  refine ⟨le_max_left _ _, max_le ha ?_⟩
  exact sub_le_self _ (div_pos hp (mul_pos (by norm_num) hd)).le

/-- At a positive intercept every optimum has strictly positive vertical consumption. -/
theorem quadraticInput_lt_intercept {a p d : ℝ} (ha : 0 < a) (hp : 0 < p) (hd : 0 < d) :
    QuadraticInput a p d < a :=
  max_lt_iff.mpr ⟨ha, sub_lt_self _ (div_pos hp (mul_pos (by norm_num) hd))⟩

/-- The parabolic upper contour used to realize Figure 10.2. -/
noncomputable def QuadraticContourUtility (a c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 1 - c * (max (a - x 0) 0) ^ 2

/-- The parabolic contour has an explicitly attained minimizing bundle. -/
noncomputable def QuadraticBundle (a c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let z := QuadraticInput a (p 0) (c * p 1)
  ![z, c * (a - z) ^ 2]

/-- Global cost minimization on each parabolic contour. -/
theorem quadraticBundle_minimizes {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    QuadraticBundle a c p ∈ HicksianDemand (QuadraticContourUtility a c) p 0 := by
  let z := QuadraticInput a (p 0) (c * p 1)
  have hd : 0 < c * p 1 := mul_pos hc (hp 1)
  obtain ⟨hz0, hza⟩ := quadraticInput_bounds ha (hp 0) hd
  have hfeas : QuadraticBundle a c p ∈ empConstraintSet (QuadraticContourUtility a c) 0 := by
    constructor
    · intro i
      fin_cases i
      · exact hz0
      · exact mul_nonneg hc.le (sq_nonneg _)
    · simp only [QuadraticContourUtility, QuadraticBundle, Matrix.cons_val_zero,
        Matrix.cons_val_one, max_eq_left (sub_nonneg.mpr hza), sub_self, le_refl]
  refine ⟨hfeas, fun x hx => ?_⟩
  let t := min (x 0) a
  have ht0 : 0 ≤ t := le_min (hx.1 0) ha
  have hta : t ≤ a := min_le_right _ _
  have htx : t ≤ x 0 := min_le_left _ _
  have hm : max (a - x 0) 0 = a - t := by
    dsimp [t]
    by_cases h : x 0 ≤ a
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right (le_of_not_ge h), sub_self,
        max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hxy : c * (a - t) ^ 2 ≤ x 1 := by
    have h := hx.2
    change 0 ≤ x 1 - c * (max (a - x 0) 0) ^ 2 at h
    rw [hm] at h
    linarith
  have hmin := quadraticInput_minimizes (a := a) (p := p 0) hd ht0
  have hcost : p 0 * t + (c * p 1) * (a - t) ^ 2 ≤ p 0 * x 0 + p 1 * x 1 := by
    have h₀ := mul_le_mul_of_nonneg_left htx (hp 0).le
    have h₁ := mul_le_mul_of_nonneg_left hxy (hp 1).le
    nlinarith
  change p ⬝ᵥ ![z, c * (a - z) ^ 2] ≤ p ⬝ᵥ x
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [z]
  nlinarith

/-- The explicit continuous value formula for parabolic expenditure. -/
theorem quadratic_expenditure_formula {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 =
      p 0 * QuadraticInput a (p 0) (c * p 1) +
        p 1 * c * (a - QuadraticInput a (p 0) (c * p 1)) ^ 2 := by
  have h := expenditure_eq_of_mem (quadraticBundle_minimizes ha hc hp)
  simpa only [QuadraticBundle, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using h

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/FigureExpenditure.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# An explicit regular expenditure function for Figure 10.2

Kreps I, pp. 251–252. Parabolic contours have a common horizontal intercept at one for
utility levels two through four, with curvature changing continuously between them.
Outside this band the curves are horizontal translates. Exact minimization proves
joint continuity, strict target increase, unboundedness and all price-section properties.
Thus this is a concrete realization of the figure satisfying all Proposition 10.15 hypotheses.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- The horizontal intercept is constant for utility levels two through four. -/
noncomputable def FigureIntercept (v : ℝ) : ℝ := min (v / 2) 1 + max (v / 2 - 2) 0

/-- Curvature increases from one to two between the two heavy curves in Figure 10.2. -/
noncomputable def FigureCurvature (v : ℝ) : ℝ := max 1 (min (v / 2) 2)

/-- Intercept plus curvature encodes the target level exactly. -/
theorem figure_parameter_sum (v : ℝ) : FigureIntercept v + FigureCurvature v = v / 2 + 1 := by
  unfold FigureIntercept FigureCurvature
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Both parabolic parameters are nondecreasing. -/
theorem figure_parameters_monotone : Monotone FigureIntercept ∧ Monotone FigureCurvature := by
  constructor
  · intro v w hvw
    have hd : v / 2 ≤ w / 2 := by linarith
    exact add_le_add (min_le_min hd le_rfl) (max_le_max (by linarith) le_rfl)
  · intro v w hvw
    exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

/-- The intercept is nonnegative on the target domain. -/
theorem figure_intercept_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ FigureIntercept v :=
  add_nonneg (le_min (by linarith) zero_le_one) (le_max_right _ _)

/-- The intercept is strictly positive above the zero target. -/
theorem figure_intercept_pos {v : ℝ} (hv : 0 < v) : 0 < FigureIntercept v :=
  add_pos_of_pos_of_nonneg (lt_min (by linarith) zero_lt_one) (le_max_right _ _)

/-- Curvature stays strictly positive. -/
theorem figure_curvature_ge_one (v : ℝ) : 1 ≤ FigureCurvature v := le_max_left _ _

/-- Above level four the curves are horizontal translates of one fixed parabola. -/
theorem figure_intercept_high {v : ℝ} (hv : 4 ≤ v) : FigureIntercept v = v / 2 - 1 := by
  unfold FigureIntercept
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- Expenditure on the explicit parabolic family. -/
noncomputable def FigureExpenditure (p : Fin 2 → ℝ) (v : ℝ) : ℝ :=
  expenditure (QuadraticContourUtility (FigureIntercept v) (FigureCurvature v)) p 0

/-- Any nonnegative horizontal coordinate gives a feasible point on the parabolic graph. -/
theorem quadratic_expenditure_le_graph {a c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 ≤
      p 0 * t + p 1 * c * (max (a - t) 0) ^ 2 := by
  have hx : (![t, c * (max (a - t) 0) ^ 2] : Fin 2 → ℝ) ∈
      empConstraintSet (QuadraticContourUtility a c) 0 := by
    constructor
    · intro i
      fin_cases i
      · exact ht
      · exact mul_nonneg hc (sq_nonneg _)
    · simp [QuadraticContourUtility]
  have h := supportFn_le (exp_bddBelow (u := QuadraticContourUtility a c) hp 0) hx
  simpa only [expenditure, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_assoc] using h

/-- Increasing intercept and curvature weakly raises expenditure. -/
theorem quadratic_expenditure_monotone {a b c d : ℝ}
    (hab : a ≤ b) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : 0 < d)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 ≤
      expenditure (QuadraticContourUtility b d) p 0 := by
  let z := QuadraticInput b (p 0) (d * p 1)
  obtain ⟨hz0, hzb⟩ := quadraticInput_bounds hb (hp 0) (mul_pos hd (hp 1))
  have ht : max (a - z) 0 ≤ b - z := max_le (by linarith) (sub_nonneg.mpr hzb)
  have hsq : (max (a - z) 0) ^ 2 ≤ (b - z) ^ 2 :=
    sq_le_sq₀ (le_max_right _ _) (sub_nonneg.mpr hzb) |>.mpr ht
  have hmul := (mul_le_mul_of_nonneg_left hsq hc).trans
    (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))
  have h := quadratic_expenditure_le_graph (a := a) hc hz0 hp
  rw [quadratic_expenditure_formula hb hd hp]
  exact h.trans (by dsimp [z] at hmul ⊢; nlinarith [mul_le_mul_of_nonneg_left hmul (hp 1).le])

/-- Strict increase in the intercept strictly raises expenditure at positive prices. -/
theorem quadratic_expenditure_strict_intercept {a b c : ℝ}
    (hab : a < b) (hb : 0 < b) (hc : 0 < c) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 <
      expenditure (QuadraticContourUtility b c) p 0 := by
  let z := QuadraticInput b (p 0) (c * p 1)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hzb := quadraticInput_lt_intercept hb (hp 0) (mul_pos hc (hp 1))
  have ht : max (a - z) 0 < b - z := max_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hsq : (max (a - z) 0) ^ 2 < (b - z) ^ 2 :=
    sq_lt_sq₀ (le_max_right _ _) (by linarith) |>.mpr ht
  have hmul := mul_lt_mul_of_pos_left hsq (mul_pos (hp 1) hc)
  have h := quadratic_expenditure_le_graph (a := a) hc.le hz0 hp
  rw [quadratic_expenditure_formula hb.le hc hp]
  exact h.trans_lt (by dsimp [z] at hmul ⊢; linarith)

/-- Strict increase in curvature strictly raises expenditure when the intercept is positive. -/
theorem quadratic_expenditure_strict_curvature {a c d : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hcd : c < d) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 <
      expenditure (QuadraticContourUtility a d) p 0 := by
  have hd : 0 < d := hc.trans_lt hcd
  let z := QuadraticInput a (p 0) (d * p 1)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hza := quadraticInput_lt_intercept ha (hp 0) (mul_pos hd (hp 1))
  have hsq : 0 < (a - z) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hcd hsq) (hp 1)
  have h := quadratic_expenditure_le_graph (a := a) hc hz0 hp
  rw [max_eq_left (show 0 ≤ a - z by linarith)] at h
  rw [quadratic_expenditure_formula ha.le hd hp]
  exact h.trans_lt (by dsimp [z] at hmul ⊢; nlinarith)

/-- The Figure 10.2 expenditure is strictly increasing at every positive price. -/
theorem figure_expenditure_strictMono {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (FigureExpenditure p) (Set.Ici 0) := by
  intro v hv w hw hvw
  have ha := figure_parameters_monotone.1 hvw.le
  have hc := figure_parameters_monotone.2 hvw.le
  have hc₀ : 0 < FigureCurvature v := zero_lt_one.trans_le (figure_curvature_ge_one v)
  have hc₁ : 0 < FigureCurvature w := zero_lt_one.trans_le (figure_curvature_ge_one w)
  have haw := figure_intercept_pos (lt_of_le_of_lt hv hvw)
  change expenditure (QuadraticContourUtility _ _) p 0 < expenditure _ p 0
  rcases ha.eq_or_lt with he | hlt
  · have hcw : FigureCurvature v < FigureCurvature w := by
      have hsumv := figure_parameter_sum v
      have hsumw := figure_parameter_sum w
      linarith
    rw [he]
    exact quadratic_expenditure_strict_curvature haw hc₀.le hcw hp
  · exact (quadratic_expenditure_strict_intercept hlt haw hc₀ hp).trans_le
      (quadratic_expenditure_monotone le_rfl haw.le hc₀.le hc hc₁ hp)

/-- Expenditure on the parabolic family is jointly continuous in positive prices and targets. -/
theorem figure_expenditure_continuous :
    ContinuousOn (fun z : (Fin 2 → ℝ) × ℝ => FigureExpenditure z.1 z.2)
      {z | StrictlyPositive z.1 ∧ 0 ≤ z.2} := by
  let F : ((Fin 2 → ℝ) × ℝ) → ℝ := fun q =>
    q.1 0 * QuadraticInput (FigureIntercept q.2) (q.1 0) (FigureCurvature q.2 * q.1 1) +
      q.1 1 * FigureCurvature q.2 *
        (FigureIntercept q.2 -
          QuadraticInput (FigureIntercept q.2) (q.1 0) (FigureCurvature q.2 * q.1 1)) ^ 2
  have hF : ContinuousOn F {z | StrictlyPositive z.1 ∧ 0 ≤ z.2} := by
    intro q hq
    have hc : 0 < FigureCurvature q.2 := zero_lt_one.trans_le (figure_curvature_ge_one q.2)
    have hp : 0 < q.1 1 := hq.1 1
    have hd : 2 * (FigureCurvature q.2 * q.1 1) ≠ 0 := by positivity
    have ha : Continuous FigureIntercept := by unfold FigureIntercept; fun_prop
    have hb : Continuous FigureCurvature := by unfold FigureCurvature; fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold F QuadraticInput
    fun_prop
  apply hF.congr
  intro q hq
  exact quadratic_expenditure_formula (figure_intercept_nonneg hq.2)
    (zero_lt_one.trans_le (figure_curvature_ge_one q.2)) hq.1

/-- The zero target costs zero at every positive price. -/
theorem figure_expenditure_zero {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    FigureExpenditure p 0 = 0 := by
  have ha : FigureIntercept 0 = 0 := by norm_num [FigureIntercept]
  have hc : FigureCurvature 0 = 1 := by norm_num [FigureCurvature]
  have hu : QuadraticContourUtility 0 1 0 = 0 := by norm_num [QuadraticContourUtility]
  unfold FigureExpenditure
  rw [ha, hc]
  simpa only [hu] using proposition_10_4b_zero (QuadraticContourUtility 0 1) hp

/-- A lower bound for parabolic cost obtained by unconstrained square completion. -/
theorem quadratic_expenditure_lower_bound {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    p 0 * a - (p 0) ^ 2 / (4 * (c * p 1)) ≤
      expenditure (QuadraticContourUtility a c) p 0 := by
  rw [quadratic_expenditure_formula ha hc hp]
  let z := QuadraticInput a (p 0) (c * p 1)
  let d := c * p 1
  have hd : 0 < d := mul_pos hc (hp 1)
  have h : p 0 * a - (p 0 * z + d * (a - z) ^ 2) ≤ (p 0) ^ 2 / (4 * d) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * d)).mpr
    nlinarith [sq_nonneg (2 * d * (a - z) - p 0)]
  dsimp [d, z] at h
  nlinarith

/-- The candidate expenditure is unbounded on its nonnegative target interval. -/
theorem figure_expenditure_unbounded {p : Fin 2 → ℝ} (hp : StrictlyPositive p) (K : ℝ) :
    ∃ v ∈ Set.Ici 0, K < FigureExpenditure p v := by
  let C := (p 0) ^ 2 / (4 * p 1)
  let a := max ((K + C) / p 0 + 1) 2
  let v := 2 * (a + 1)
  have ha : 2 ≤ a := le_max_right _ _
  have hv : 4 ≤ v := by dsimp [v]; linarith
  have hav : FigureIntercept v = a := by rw [figure_intercept_high hv]; dsimp [v]; ring
  have hC : p 0 * a - C ≤ FigureExpenditure p v := by
    have hc := figure_curvature_ge_one v
    have h₀ := quadratic_expenditure_lower_bound (a := a) (c := 1) (by linarith)
      zero_lt_one hp
    have h₁ := quadratic_expenditure_monotone (a := a) (b := a) (c := 1)
      le_rfl (by linarith) zero_le_one hc (zero_lt_one.trans_le hc) hp
    change p 0 * a - C ≤ expenditure (QuadraticContourUtility _ _) p 0
    rw [hav]
    have h₀' : p 0 * a - C ≤ expenditure (QuadraticContourUtility a 1) p 0 := by
      simpa only [one_mul, C] using h₀
    exact h₀'.trans h₁
  refine ⟨v, show 0 ≤ v by dsimp [v]; linarith, lt_of_lt_of_le ?_ hC⟩
  have hl := le_max_left ((K + C) / p 0 + 1) 2
  have he : (K + C) / p 0 * p 0 = K + C := div_mul_cancel₀ _ (hp 0).ne'
  have hm := mul_le_mul_of_nonneg_left hl (hp 0).le
  dsimp [a]
  nlinarith [hp 0]

/-- Figure 10.2 satisfies every primitive candidate-expenditure assumption. -/
theorem figure_candidateSystem : CandidateSystem FigureExpenditure (Set.Ici 0) := by
  refine ⟨by simp, fun _ hv => hv, fun _ _ _ hv => hv.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨v + 1, show 0 ≤ v + 1 by have h : 0 ≤ v := hv; linarith, by linarith⟩
  · intro v _
    exact ⟨proposition_10_3a_value _ 0, proposition_10_4d _ 0,
      fun p _ _ ha => proposition_10_4a _ p 0 ha,
      fun _ _ hp hpq => proposition_10_4c_prices _ hp hpq 0⟩
  · intro p hp
    have hc := figure_expenditure_continuous.comp (s := Set.Ici 0)
      (f := fun v : ℝ => (p, v)) (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hp, hv⟩)
    exact hc
  · exact fun _ hp => figure_expenditure_strictMono hp
  · exact fun _ hp => figure_expenditure_zero hp
  · exact fun _ hp => figure_expenditure_unbounded hp

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/FigureUtility.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# The exact discontinuous-utility mechanism in Figure 10.2

Kreps I, pp. 251–252, Figure 10.2. Positive prices recover the exact parabolic contours.
The utility is upper semicontinuous, strictly increasing and quasiconcave, yet jumps
from the left-hand axis limit two to value four at (1,0). Every expenditure minimizer
avoids this point; assigning it any value in [2,4] preserves expenditure. Reconstruction
restores four. Horizontal tangents and the translated outer curve families are explicit.
The book specifies a qualitative curve family, not a formula; these parabolas realize
all of its mathematical features with the same marked utility levels.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- Positive prices recover each parabolic contour exactly; an explicit tangent price
strictly separates every nonnegative point lying below the parabola. -/
theorem quadratic_recovered_contour {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    RecoveredContour (fun p => expenditure (QuadraticContourUtility a c) p 0) =
      empConstraintSet (QuadraticContourUtility a c) 0 := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    by_contra hn
    have hbelow : x 1 < c * (max (a - x 0) 0) ^ 2 := by
      change ¬0 ≤ x 1 - c * (max (a - x 0) 0) ^ 2 at hn
      linarith
    have hxa : x 0 < a := by
      by_contra h
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] at hbelow
      nlinarith [hx.1 1]
    let p : Fin 2 → ℝ := ![2 * c * (a - x 0), 1]
    have hp : StrictlyPositive p := by
      intro i
      fin_cases i
      · change 0 < 2 * c * (a - x 0)
        positivity
      · exact one_pos
    have hz : QuadraticInput a (p 0) (c * p 1) = x 0 := by
      have he : a - p 0 / (2 * (c * p 1)) = x 0 := by
        dsimp [p]
        field_simp
        ring
      simp only [QuadraticInput, he, max_eq_right (hx.1 0)]
    have he := quadratic_expenditure_formula ha hc hp
    rw [hz] at he
    have hcost := hx.2 p hp
    change expenditure (QuadraticContourUtility a c) p 0 ≤ p ⬝ᵥ x at hcost
    rw [he] at hcost
    simp only [dotProduct, Fin.sum_univ_two, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at hcost
    rw [max_eq_left (sub_pos.mpr hxa).le] at hbelow
    linarith
  · intro hx
    exact ⟨hx.1, fun p hp => supportFn_le (exp_bddBelow hp 0) hx⟩

/-- The upper-semicontinuous utility reconstructed from Figure 10.2 expenditure. -/
noncomputable def FigureUtility : (Fin 2 → ℝ) → ℝ :=
  CandidateUtility FigureExpenditure (Set.Ici 0)

/-- The reconstructed utility has the exact parabolic upper contours in the figure. -/
theorem figure_utility_contour {v : ℝ} (hv : 0 ≤ v) :
    empConstraintSet FigureUtility v =
      empConstraintSet (QuadraticContourUtility (FigureIntercept v) (FigureCurvature v)) 0 := by
  rw [FigureUtility, candidateUtility_contour figure_candidateSystem hv]
  exact quadratic_recovered_contour (figure_intercept_nonneg hv)
    (zero_lt_one.trans_le (figure_curvature_ge_one v))

/-- Along the horizontal axis, the intercept is the exact upper-contour threshold. -/
theorem figure_axis_contour {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    v ≤ FigureUtility ![t, 0] ↔ FigureIntercept v ≤ t := by
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht
    · exact le_rfl
  have hm := Set.ext_iff.mp (figure_utility_contour hv) (![t, 0] : Fin 2 → ℝ)
  simp only [empConstraintSet, Set.mem_ofPred_eq, hx, true_and, QuadraticContourUtility,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_nonneg] at hm
  rw [hm]
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < FigureIntercept v - t := sub_pos.mpr (lt_of_not_ge hn)
    rw [max_eq_left hpos.le] at h
    exact (not_le_of_gt (mul_pos (zero_lt_one.trans_le (figure_curvature_ge_one v))
      (sq_pos_of_pos hpos))) h
  · intro h
    rw [max_eq_right (sub_nonpos.mpr h)]
    simp

/-- The upper-semicontinuous reconstruction assigns utility four to the meeting point. -/
theorem figure_utility_meeting_point : FigureUtility ![1, 0] = 4 := by
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  have hu := (candidateUtility_greatest figure_candidateSystem hx).1
  have hu0 : 0 ≤ FigureUtility ![1, 0] := hu.1
  have ha := (figure_axis_contour zero_le_one hu0).mp le_rfl
  apply le_antisymm
  · by_contra hn
    have h := figure_intercept_high (le_of_not_ge hn)
    rw [h] at ha
    linarith
  · apply (figure_axis_contour zero_le_one (by norm_num)).mpr
    norm_num [FigureIntercept]

/-- Immediately to the left of the meeting point the horizontal-axis utility approaches two. -/
theorem figure_utility_axis_left {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    FigureUtility ![t, 0] = 2 * t := by
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht
    · exact le_rfl
  have hu := (candidateUtility_greatest figure_candidateSystem hx).1
  have hu0 : 0 ≤ FigureUtility ![t, 0] := hu.1
  have ha := (figure_axis_contour ht hu0).mp le_rfl
  have hmin : min (FigureUtility ![t, 0] / 2) 1 ≤ t :=
    (le_add_of_nonneg_right (le_max_right _ _)).trans ha
  apply le_antisymm
  · rcases le_total (FigureUtility ![t, 0] / 2) 1 with h | h
    · rw [min_eq_left h] at hmin
      linarith
    · rw [min_eq_right h] at hmin
      linarith
  · apply (figure_axis_contour ht (by linarith)).mpr
    unfold FigureIntercept
    rw [show 2 * t / 2 = t by ring, min_eq_left ht1.le,
      max_eq_right (by linarith : t - 2 ≤ 0)]
    simp

/-- Figure 10.2 fails Jackson's condition exactly at the meeting of levels two through four. -/
theorem figure_not_jackson : ¬JacksonCondition FigureExpenditure (Set.Ici 0) := by
  intro hJ
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  have h4 : (![1, 0] : Fin 2 → ℝ) ∈ RecoveredContour (fun p => FigureExpenditure p 4) := by
    rw [← candidateUtility_contour figure_candidateSystem (show 4 ∈ Set.Ici (0 : ℝ) by simp)]
    exact ⟨hx, figure_utility_meeting_point.ge⟩
  obtain ⟨a, ha0, ha1, ha⟩ := hJ _ hx 3 (by simp) (by norm_num) 4 (by simp) (by norm_num) h4
  rw [← candidateUtility_contour figure_candidateSystem (show 3 ∈ Set.Ici (0 : ℝ) by simp)] at ha
  have he : a • (![1, 0] : Fin 2 → ℝ) = ![a, 0] := by ext i; fin_cases i <;> simp
  rw [he] at ha
  have hval : CandidateUtility FigureExpenditure (Set.Ici 0) ![a, 0] = 2 * a :=
    figure_utility_axis_left ha0.le ha1
  have hle := ha.2
  rw [hval] at hle
  linarith

/-- The figure's expenditure is fully regular but its reconstructed utility is discontinuous. -/
theorem figure_utility_not_continuous : ¬ContinuousOn FigureUtility (nonnegOrthant 2) := by
  intro h
  exact figure_not_jackson ((candidateUtility_continuous_iff_jackson figure_candidateSystem).mp h)

/-- The literal counterexample has all the utility properties asserted in Figure 10.2. -/
theorem figure_utility_properties :
    UpperSemicontinuous (fun x : nonnegOrthant 2 => FigureUtility x.val) ∧
      MonotoneOn FigureUtility (nonnegOrthant 2) ∧
      QuasiconcaveOn ℝ (nonnegOrthant 2) FigureUtility ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref FigureUtility) ∧
      FigureUtility 0 = 0 ∧ FigureUtility '' nonnegOrthant 2 = Set.Ici 0 :=
  ⟨candidateUtility_upperSemicontinuous figure_candidateSystem,
    candidateUtility_monotone figure_candidateSystem,
    candidateUtility_quasiconcave figure_candidateSystem,
    candidateUtility_locallyNonsatiated figure_candidateSystem,
    candidateUtility_zero figure_candidateSystem, candidateUtility_range figure_candidateSystem⟩

/-- Positive increases in every coordinate strictly increase the figure's utility. -/
theorem figure_utility_strict_increase {x y : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hxy : ∀ i, x i < y i) : FigureUtility x < FigureUtility y := by
  have ho : IsOpen {z : Fin 2 → ℝ | ∀ i, z i < y i} := by
    have he : {z : Fin 2 → ℝ | ∀ i, z i < y i} = ⋂ i, {z | z i < y i} := by ext z; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨z, hz, hzu⟩ := (mem_closure_iff_nhds.mp
    (candidateUtility_mem_closure_better figure_candidateSystem hx)) _ (ho.mem_nhds hxy)
  have hy : y ∈ nonnegOrthant 2 := fun i => (hx i).trans (hxy i).le
  exact hzu.2.trans_le (candidateUtility_monotone figure_candidateSystem hzu.1 hy
    (fun i => (hz i).le))

/-- The discontinuity occurs at exactly the meeting point highlighted in the figure. -/
theorem figure_not_continuousAt_meeting :
    ¬ContinuousWithinAt FigureUtility (nonnegOrthant 2) ![1, 0] := by
  intro hu
  have hpath : Tendsto (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (𝓝[<] 1)
      (𝓝[nonnegOrthant 2] ![1, 0]) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht i
      fin_cases i
      · exact ht.1.le
      · exact le_rfl
  have hlim := hu.tendsto.comp hpath
  rw [figure_utility_meeting_point] at hlim
  have hev := hlim.eventually (eventually_gt_nhds (show (3 : ℝ) < 4 by norm_num))
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htu⟩ := (hI.and hev).exists
  change 3 < FigureUtility ![t, 0] at htu
  rw [figure_utility_axis_left ht.1.le ht.2] at htu
  linarith [ht.2]

/-- All parabolic indifference curves have horizontal tangent at their horizontal intercept. -/
theorem figure_horizontal_tangent (a c : ℝ) :
    HasDerivAt (fun t : ℝ => c * (a - t) ^ 2) 0 a := by
  have h := (((hasDerivAt_const a a).sub (hasDerivAt_id a)).pow 2).const_mul c
  simpa using h

/-- An explicit expenditure minimizer for the figure's reconstructed utility. -/
theorem figure_hicksian_minimizer {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    QuadraticBundle (FigureIntercept v) (FigureCurvature v) p ∈
      HicksianDemand FigureUtility p v := by
  change _ ∈ supportArgmin (empConstraintSet FigureUtility v) p
  rw [figure_utility_contour hv]
  exact quadraticBundle_minimizes (figure_intercept_nonneg hv)
    (zero_lt_one.trans_le (figure_curvature_ge_one v)) hp

/-- The explicit minimizer avoids the meeting point at every positive price and target. -/
theorem figure_minimizer_avoids_meeting {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    QuadraticBundle (FigureIntercept v) (FigureCurvature v) p ≠ (![1, 0] : Fin 2 → ℝ) := by
  have hc : 0 < FigureCurvature v := zero_lt_one.trans_le (figure_curvature_ge_one v)
  rcases hv.eq_or_lt with he | hpos
  · subst v
    have ha : FigureIntercept 0 = 0 := by norm_num [FigureIntercept]
    have hzero := (quadraticInput_bounds (a := 0) le_rfl (hp 0)
      (mul_pos hc (hp 1))).2
    intro h
    have h0 := congrFun h 0
    simp only [QuadraticBundle, Matrix.cons_val_zero, ha] at h0
    rw [h0] at hzero
    norm_num at hzero
  · have hb := quadraticInput_lt_intercept (figure_intercept_pos hpos) (hp 0)
      (mul_pos hc (hp 1))
    have hy : 0 < (QuadraticBundle (FigureIntercept v) (FigureCurvature v) p) 1 :=
      mul_pos hc (sq_pos_of_pos (sub_pos.mpr hb))
    intro h
    rw [h] at hy
    norm_num at hy

/-- Any value from two to four may be assigned at the meeting point without changing expense. -/
noncomputable def FigureUtilityWithValue (r : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  if x = ![1, 0] then r else FigureUtility x

/-- Lowering utility at the meeting point preserves all nonnegative-target expenditures,
because a minimizing bundle avoiding that point is available at every positive price. -/
theorem figure_override_expenditure {r v : ℝ} (hr : r ≤ 4) (hv : 0 ≤ v)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (FigureUtilityWithValue r) p v = FigureExpenditure p v := by
  let z := QuadraticBundle (FigureIntercept v) (FigureCurvature v) p
  have hz := figure_hicksian_minimizer hv hp
  have hne := figure_minimizer_avoids_meeting hv hp
  have hlu : ∀ x, FigureUtilityWithValue r x ≤ FigureUtility x := by
    intro x
    unfold FigureUtilityWithValue
    split_ifs with h
    · simpa only [h, figure_utility_meeting_point] using hr
    · exact le_rfl
  have hz' : z ∈ HicksianDemand (FigureUtilityWithValue r) p v := by
    refine ⟨⟨hz.1.1, ?_⟩, fun x hx => hz.2 x ⟨hx.1, hx.2.trans (hlu x)⟩⟩
    simpa only [z, FigureUtilityWithValue, ite_eq_right hne] using hz.1.2
  rw [expenditure_eq_of_mem hz', ← expenditure_eq_of_mem hz]
  exact candidateUtility_expenditure figure_candidateSystem hv hp

/-- Reconstructing the unchanged expenditure always restores the upper-semicontinuous value four. -/
theorem figure_override_reconstruction {r : ℝ} (hr : r ≤ 4) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) (v : ℝ) (hv : 0 ≤ v) :
    expenditure (FigureUtilityWithValue r) p v = expenditure FigureUtility p v ∧
      FigureUtility ![1, 0] = 4 :=
  ⟨(figure_override_expenditure hr hv hp).trans
      (candidateUtility_expenditure figure_candidateSystem hv hp).symm,
    figure_utility_meeting_point⟩

/-- Above the meeting point the horizontal-axis utility is again affine, shifted by two. -/
theorem figure_utility_axis_right {t : ℝ} (ht : 1 ≤ t) :
    FigureUtility ![t, 0] = 2 * (t + 1) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hx : (![t, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact ht0
    · exact le_rfl
  have hu0 : 0 ≤ FigureUtility ![t, 0] := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have ha := (figure_axis_contour ht0 hu0).mp le_rfl
  apply le_antisymm
  · by_cases h : FigureUtility ![t, 0] ≤ 4
    · linarith
    · rw [figure_intercept_high (le_of_not_ge h)] at ha
      linarith
  · apply (figure_axis_contour ht0 (by linarith)).mpr
    rw [figure_intercept_high (by linarith)]
    linarith

/-- Horizontal-axis utility is strictly increasing across the discontinuity as well. -/
theorem figure_axis_strict {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    FigureUtility ![s, 0] < FigureUtility ![t, 0] := by
  by_cases hs1 : s < 1
  · rw [figure_utility_axis_left hs hs1]
    by_cases ht1 : t < 1
    · rw [figure_utility_axis_left (hs.trans hst.le) ht1]
      linarith
    · rw [figure_utility_axis_right (le_of_not_gt ht1)]
      linarith
  · rw [figure_utility_axis_right (le_of_not_gt hs1),
      figure_utility_axis_right ((le_of_not_gt hs1).trans hst.le)]
    linarith

/-- Strict feasibility for one parabolic contour permits a strictly higher nearby target. -/
theorem figure_slack_improvement {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    {v : ℝ} (hv : 0 ≤ v)
    (hslack : 0 < QuadraticContourUtility (FigureIntercept v) (FigureCurvature v) x) :
    v < FigureUtility x := by
  have hc : Continuous (fun w : ℝ =>
      QuadraticContourUtility (FigureIntercept w) (FigureCurvature w) x) := by
    unfold QuadraticContourUtility FigureIntercept FigureCurvature
    fun_prop
  have he : ∀ᶠ w : ℝ in 𝓝[>] v,
      0 < QuadraticContourUtility (FigureIntercept w) (FigureCurvature w) x :=
    (hc.continuousAt.eventually (eventually_gt_nhds hslack)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ w : ℝ in 𝓝[>] v, v < w := self_mem_nhdsWithin
  obtain ⟨w, hw, hwu⟩ := (hI.and he).exists
  have hxw : x ∈ empConstraintSet FigureUtility w := by
    rw [figure_utility_contour (hv.trans hw.le)]
    exact ⟨hx, hwu.le⟩
  exact hw.trans_le hxw.2

/-- The parabolic constraint binds at every bundle's recovered utility. -/
theorem figure_constraint_binding {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) :
    QuadraticContourUtility (FigureIntercept (FigureUtility x))
      (FigureCurvature (FigureUtility x)) x = 0 := by
  have hv : 0 ≤ FigureUtility x := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have hmem : x ∈ empConstraintSet FigureUtility (FigureUtility x) := ⟨hx, le_rfl⟩
  rw [figure_utility_contour hv] at hmem
  apply le_antisymm ?_ hmem.2
  by_contra hn
  exact (lt_irrefl _) (figure_slack_improvement hx hv (lt_of_not_ge hn))

/-- The figure's utility is strictly increasing for every nonzero nonnegative bundle increase. -/
theorem figure_utility_strictlyMonotone {x y : Fin 2 → ℝ}
    (hx : x ∈ nonnegOrthant 2) (hxy : x ≤ y) (hne : x ≠ y) :
    FigureUtility x < FigureUtility y := by
  have hy : y ∈ nonnegOrthant 2 := fun i => (hx i).trans (hxy i)
  let v := FigureUtility x
  let a := FigureIntercept v
  let c := FigureCurvature v
  have hv : 0 ≤ v := (candidateUtility_greatest figure_candidateSystem hx).1.1
  have hc : 0 < c := zero_lt_one.trans_le (figure_curvature_ge_one v)
  have hbind := figure_constraint_binding hx
  change x 1 - c * (max (a - x 0) 0) ^ 2 = 0 at hbind
  have hm : max (a - y 0) 0 ≤ max (a - x 0) 0 :=
    max_le_max (by linarith [hxy 0]) le_rfl
  have hs : (max (a - y 0) 0) ^ 2 ≤ (max (a - x 0) 0) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr hm
  rcases (hxy 1).eq_or_lt with he | hlt
  · by_cases hx1 : x 1 = 0
    · have hxe : x = ![x 0, 0] := by ext i; fin_cases i <;> simp [hx1]
      have hye : y = ![y 0, 0] := by ext i; fin_cases i <;> simp [← he, hx1]
      have h0 : x 0 < y 0 := lt_of_le_of_ne (hxy 0) (by
        intro he0
        apply hne
        ext i
        fin_cases i
        · exact he0
        · exact he)
      rw [hxe, hye]
      exact figure_axis_strict (hx 0) h0
    · have hxpos : 0 < x 1 := lt_of_le_of_ne (hx 1) (Ne.symm hx1)
      have ham : 0 < max (a - x 0) 0 := by
        by_contra hn
        have hz : max (a - x 0) 0 = 0 := le_antisymm (le_of_not_gt hn) (le_max_right _ _)
        rw [hz] at hbind
        nlinarith
      have hax : x 0 < a := by
        rcases lt_max_iff.mp ham with h | h
        · linarith
        · exact False.elim (lt_irrefl _ h)
      have h0 : x 0 < y 0 := lt_of_le_of_ne (hxy 0) (by
        intro he0
        apply hne
        ext i
        fin_cases i
        · exact he0
        · exact he)
      have hm' : max (a - y 0) 0 < max (a - x 0) 0 := by
        rw [max_eq_left (sub_pos.mpr hax).le]
        exact max_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hs' := (sq_lt_sq₀ (le_max_right (a - y 0) 0)
        (le_max_right (a - x 0) 0)).mpr hm'
      apply figure_slack_improvement hy hv
      change 0 < y 1 - c * (max (a - y 0) 0) ^ 2
      nlinarith [mul_lt_mul_of_pos_left hs' hc]
  · apply figure_slack_improvement hy hv
    change 0 < y 1 - c * (max (a - y 0) 0) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

/-- Below level two the contours are horizontal translates of the lower heavy curve. -/
theorem figure_parameters_low {v : ℝ} (hv : v ≤ 2) :
    FigureIntercept v = v / 2 ∧ FigureCurvature v = 1 := by
  constructor
  · unfold FigureIntercept
    rw [min_eq_left (by linarith), max_eq_right (by linarith), add_zero]
  · unfold FigureCurvature
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Between levels two and four the contours meet at the same horizontal intercept. -/
theorem figure_parameters_middle {v : ℝ} (hv : 2 ≤ v) (hv4 : v ≤ 4) :
    FigureIntercept v = 1 ∧ FigureCurvature v = v / 2 := by
  constructor
  · unfold FigureIntercept
    rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]
  · unfold FigureCurvature
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Above level four the contours are horizontal translates of the upper heavy curve. -/
theorem figure_parameters_high {v : ℝ} (hv : 4 ≤ v) :
    FigureIntercept v = v / 2 - 1 ∧ FigureCurvature v = 2 := by
  refine ⟨figure_intercept_high hv, ?_⟩
  unfold FigureCurvature
  rw [min_eq_right (by linarith)]
  norm_num

/-- At utility four, the horizontal tangent makes the meeting point strictly more
expensive than an available bundle at every strictly positive price. -/
theorem figure_cost_below_meeting {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    FigureExpenditure p 4 < p 0 := by
  have hp₁ : 0 < p 1 := hp 1
  let ε := min (1 / 2 : ℝ) (p 0 / (4 * p 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (hp 0) (by positivity))
  have hεh : ε ≤ 1 / 2 := min_le_left _ _
  have hεp : ε ≤ p 0 / (4 * p 1) := min_le_right _ _
  have hprod : ε * (4 * p 1) ≤ p 0 :=
    (le_div_iff₀ (by positivity : 0 < 4 * p 1)).mp hεp
  have hstrict : 2 * p 1 * ε < p 0 := by nlinarith [hp 0]
  have hquad := mul_lt_mul_of_pos_right hstrict hε
  have h := quadratic_expenditure_le_graph (a := 1) (c := 2) (t := 1 - ε)
    (by norm_num) (by linarith) hp
  rw [show 1 - (1 - ε) = ε by ring, max_eq_left hε.le] at h
  have ha : FigureIntercept 4 = 1 := by norm_num [FigureIntercept]
  have hc : FigureCurvature 4 = 2 := by norm_num [FigureCurvature]
  unfold FigureExpenditure
  rw [ha, hc]
  exact h.trans_lt (by nlinarith)

/-- Every expenditure minimizer stays away from the discontinuity, not only the explicit one. -/
theorem figure_meeting_not_minimizer {v : ℝ} (hv : 0 ≤ v) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) :
    (![1, 0] : Fin 2 → ℝ) ∉ HicksianDemand FigureUtility p v := by
  intro hx
  have hv4 : v ≤ 4 := by simpa only [figure_utility_meeting_point] using hx.1.2
  have hmono := (figure_expenditure_strictMono hp).monotoneOn hv
    (show (4 : ℝ) ∈ Set.Ici 0 by simp) hv4
  have hlt : FigureExpenditure p v < p 0 := hmono.trans_lt (figure_cost_below_meeting hp)
  have he := expenditure_eq_of_mem hx
  have he' : FigureExpenditure p v = p 0 := by
    rw [← candidateUtility_expenditure figure_candidateSystem hv hp]
    simpa [FigureUtility, dotProduct, Fin.sum_univ_two] using he
  rw [he'] at hlt
  exact lt_irrefl _ hlt

end Kreps.ClassicDemandTheory.Expenditure

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Inverting expenditure without assuming continuous recovered utility

Kreps I, p. 274, recalling the counterexample of pp. 251–252. A general bridge
inverts a candidate expenditure system on the full nonnegative target range.
Joint inverse continuity includes zero income and follows from the expenditure
conditions, without assuming the recovered utility is continuous. Both recovery
constructions agree exactly, and the actual indirect utility is identified.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Expenditure Filter Topology
variable {k : ℕ}

/-- The maximum affordable nonnegative utility target, constructed directly from candidate
expenditure. -/
noncomputable def ExpenditureInverse (e : (Fin k → ℝ) → ℝ → ℝ)
    (p : Fin k → ℝ) (y : ℝ) : ℝ := sSup {v | 0 ≤ v ∧ e p v ≤ y}

/-- Continuous unbounded expenditure attains every nonnegative income at a nonnegative target. -/
theorem expenditureInverse_surjective {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : ∃ v, 0 ≤ v ∧ e p v = y := by
  obtain ⟨b, hb, hby⟩ := he.unbounded p hp y
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hb
    ((he.target_continuous p hp).mono fun _ hv => hv.1)
    (show y ∈ Set.Icc (e p 0) (e p b) by rw [he.zero p hp]; exact ⟨hy, hby.le⟩)
  exact ⟨v, hv.1, heq⟩

/-- The supremum construction equals every exact inverse target. -/
theorem expenditureInverse_eq_of_value {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v y : ℝ} (hv : 0 ≤ v) (hy : e p v = y) : ExpenditureInverse e p y = v := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨hv, hy.le⟩, ?_⟩
  intro w hw
  exact ((he.target_strictMono p hp).le_iff_le hw.1 hv).mp (hw.2.trans_eq hy.symm)

/-- The inverse target is nonnegative and spends the entire given income. -/
theorem expenditureInverse_spec {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ExpenditureInverse e p y ∧ e p (ExpenditureInverse e p y) = y := by
  obtain ⟨v, hv, heq⟩ := expenditureInverse_surjective he hp hy
  rw [expenditureInverse_eq_of_value he hp hv heq]
  exact ⟨hv, heq⟩

/-- An inverse target is below a nonnegative level exactly when that level costs at least the
given income. -/
theorem expenditureInverse_le_iff {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    ExpenditureInverse e p y ≤ v ↔ y ≤ e p v := by
  have hs := expenditureInverse_spec he hp hy
  simpa only [hs.2] using ((he.target_strictMono p hp).le_iff_le hs.1 hv).symm

/-- A nonnegative target is below inverse utility exactly when it is affordable. -/
theorem le_expenditureInverse_iff {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    v ≤ ExpenditureInverse e p y ↔ e p v ≤ y := by
  have hs := expenditureInverse_spec he hp hy
  simpa only [hs.2] using ((he.target_strictMono p hp).le_iff_le hv hs.1).symm

/-- The inverse utility is jointly continuous in positive prices and nonnegative income,
including zero, without continuity of recovered primitive utility. -/
theorem expenditureInverse_continuous {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ => ExpenditureInverse e q.1 q.2)
      (NonnegativeIncomeDomain k) := by
  intro q hq
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · have hlt : e q.1 a < q.2 :=
        lt_of_not_ge (fun h => (not_le_of_gt ha)
          ((expenditureInverse_le_iff he hq.1 hq.2 ha0).mpr h))
      have hc : ContinuousWithinAt (fun z : (Fin k → ℝ) × ℝ => e z.1 a - z.2)
          (NonnegativeIncomeDomain k) q :=
        (((he.price a ha0).continuous q.1 hq.1).comp continuous_fst.continuousWithinAt
          (fun _ hz => hz.1)).sub continuous_snd.continuousWithinAt
      have hev := hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))
      filter_upwards [hev, self_mem_nhdsWithin] with z hz hdom
      exact lt_of_not_ge fun h => (not_le_of_gt (sub_neg.mp hz))
        ((expenditureInverse_le_iff he hdom.1 hdom.2 ha0).mp h)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (lt_of_not_ge ha0).trans_le (expenditureInverse_spec he hz.1 hz.2).1
  · intro b hb
    have hb0 : 0 ≤ b := (expenditureInverse_spec he hq.1 hq.2).1.trans hb.le
    have hlt : q.2 < e q.1 b :=
      lt_of_not_ge (fun h => (not_le_of_gt hb)
        ((le_expenditureInverse_iff he hq.1 hq.2 hb0).mpr h))
    have hc : ContinuousWithinAt (fun z : (Fin k → ℝ) × ℝ => z.2 - e z.1 b)
        (NonnegativeIncomeDomain k) q :=
      continuous_snd.continuousWithinAt.sub
        (((he.price b hb0).continuous q.1 hq.1).comp continuous_fst.continuousWithinAt
          (fun _ hz => hz.1))
    have hev := hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hdom
    exact lt_of_not_ge fun h => (not_le_of_gt (sub_neg.mp hz))
      ((le_expenditureInverse_iff he hdom.1 hdom.2 hb0).mp h)



/-- Every candidate expenditure system on the full nonnegative target range generates all
primitive candidate indirect-utility properties. -/
theorem expenditureInverse_candidate {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) : CandidateIndirect (ExpenditureInverse e) := by
  refine ⟨expenditureInverse_continuous he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy z hz hyz
    have hs := expenditureInverse_spec he hp hy
    have ht := expenditureInverse_spec he hp hz
    exact ((he.target_strictMono p hp).lt_iff_lt hs.1 ht.1).mp (by rwa [hs.2, ht.2])
  · intro p q hp hq hpq y hy
    have hs := expenditureInverse_spec he hp hy
    apply (expenditureInverse_le_iff he hq hy hs.1).mpr
    exact hs.2.symm.trans_le ((he.price _ hs.1).monotone p q hp hpq)
  · intro p q hp hpq y hy
    have hq : StrictlyPositive q := fun i => (hp i).trans (hpq i)
    have hs := expenditureInverse_spec he hq hy.le
    obtain ⟨x, hx, hcost, _⟩ := proposition_10_15_attainment (he.price _ hs.1) hq
    have hxy : q ⬝ᵥ x = y := hcost.trans hs.2
    have hne : x ≠ 0 := by
      intro hzero
      rw [hzero, dotProduct_zero] at hxy
      exact hy.ne' hxy.symm
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, x i = 0 from fun h => hne (funext h))
    have hxi : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
    have hless : p ⬝ᵥ x < q ⬝ᵥ x := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (hpq j).le (hx.1 j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hpq i) hxi⟩
    have hval : e p (ExpenditureInverse e q y) < y :=
      (hx.2 p hp).trans_lt (hless.trans_eq hxy)
    exact lt_of_not_ge fun h => (not_le_of_gt hval)
      ((expenditureInverse_le_iff he hp hy.le hs.1).mp h)
  · intro p y hp hy a ha
    have hs := expenditureInverse_spec he hp hy
    apply expenditureInverse_eq_of_value he (fun i => mul_pos ha (hp i)) hs.1
    have hh := (he.price _ hs.1).homogeneous p hp a ha
    rw [hs.2] at hh
    convert hh using 1
  · intro t q hq q' hq' a b ha hb hab
    have ht : 0 ≤ t := (expenditureInverse_spec he hq.1.1 hq.1.2).1.trans hq.2
    have hdom := convex_nonnegativeIncomeDomain hq.1 hq'.1 ha hb hab
    refine ⟨hdom, (expenditureInverse_le_iff he hdom.1 hdom.2 ht).mpr ?_⟩
    have hc := (he.price t ht).concave.2 hq.1.1 hq'.1.1 ha hb hab
    have h1 := (expenditureInverse_le_iff he hq.1.1 hq.1.2 ht).mp hq.2
    have h2 := (expenditureInverse_le_iff he hq'.1.1 hq'.1.2 ht).mp hq'.2
    change a * q.2 + b * q'.2 ≤ e (a • q.1 + b • q'.1) t
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
      (mul_le_mul_of_nonneg_left h2 hb)).trans hc
  · intro p hp
    exact expenditureInverse_eq_of_value he hp le_rfl (he.zero p hp)
  · intro p hp B
    let v := max B 0 + 1
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hval : 0 ≤ e p v := by
      rw [← he.zero p hp]
      exact (he.target_strictMono p hp).monotoneOn (by simp) hv hv
    refine ⟨e p v, hval, ?_⟩
    rw [expenditureInverse_eq_of_value he hp hv rfl]
    dsimp [v]
    linarith [le_max_left B 0]



/-- The literal Chapter 11 all-price contour equals the existing Chapter 10 expenditure contour. -/
theorem expenditureInverse_contour {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {v : ℝ} (hv : 0 ≤ v) :
    IndirectContour (ExpenditureInverse e) v = RecoveredContour (fun p => e p v) := by
  ext x
  constructor
  · rintro ⟨hx, hval⟩
    refine ⟨hx, fun p hp => ?_⟩
    exact (le_expenditureInverse_iff he hp
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) hv).mp (hval p hp)
  · rintro ⟨hx, hval⟩
    refine ⟨hx, fun p hp => ?_⟩
    exact (le_expenditureInverse_iff he hp
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)) hv).mpr (hval p hp)

/-- Recovering utility through the Chapter 11 indirect construction gives exactly the Chapter 10
candidate utility on the nonnegative orthant. -/
theorem expenditureInverse_recovered {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IndirectRecoveredUtility (ExpenditureInverse e) x = CandidateUtility e (Set.Ici 0) x := by
  have hV := expenditureInverse_candidate he
  have hr := indirectRecoveredUtility_greatest hV hx
  have hnonneg : 0 ≤ IndirectRecoveredUtility (ExpenditureInverse e) x :=
    (candidateUtility_greatest (incomeInverse_candidateSystem hV) hx).1.1
  have hu := candidateUtility_greatest he hx
  apply le_antisymm
  · apply hu.2
    refine ⟨hnonneg, ?_⟩
    rw [← expenditureInverse_contour he hnonneg]
    exact hr.1
  · apply hr.2
    change x ∈ IndirectContour (ExpenditureInverse e) (CandidateUtility e (Set.Ici 0) x)
    rw [expenditureInverse_contour he hu.1.1]
    exact hu.1.2

/-- The actual indirect utility of the recovered Chapter 10 utility equals the constructed
inverse expenditure. -/
theorem expenditureInverse_indirect {e : (Fin k → ℝ) → ℝ → ℝ}
    (he : CandidateSystem e (Set.Ici 0)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility (CandidateUtility e (Set.Ici 0)) p y = ExpenditureInverse e p y := by
  rw [← indirectRecoveredUtility_indirect (expenditureInverse_candidate he) hp hy]
  unfold indirectUtility indirectUtilityOn
  congr 1
  exact Set.image_congr fun x hx => (expenditureInverse_recovered he hx.1).symm

end Kreps.ClassicDemandTheory

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal Chapter 10 continuity counterexample in indirect utility

Kreps I, p. 274, recalling Figure 10.2, pp. 251–252. Attributed whole-file
copies preserve the exact parabolic contour family. The general expenditure
inverse proves all candidate indirect-utility hypotheses and exact recovery of
the original discontinuous utility. Every consumer optimum avoids the meeting
point; changing its value in [2,4] preserves actual indirect utility.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Expenditure Filter Topology

/-- The candidate indirect utility obtained by inverting the literal Figure 10.2 expenditure. -/
noncomputable def FigureIndirect : (Fin 2 → ℝ) → ℝ → ℝ := ExpenditureInverse FigureExpenditure

/-- The literal example satisfies every Proposition 11.8 candidate hypothesis, including joint
continuity and zero income. -/
theorem figureIndirect_candidate : CandidateIndirect FigureIndirect :=
  expenditureInverse_candidate figure_candidateSystem

/-- The inverse is exactly the actual indirect utility of the discontinuous Figure 10.2 utility. -/
theorem figureIndirect_actual {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : indirectUtility FigureUtility p y = FigureIndirect p y :=
  expenditureInverse_indirect figure_candidateSystem hp hy

/-- Equations (11.5)–(11.6) recover exactly the original Chapter 10 figure utility on every
nonnegative bundle. -/
theorem figureIndirect_recovery {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) :
    IndirectRecoveredUtility FigureIndirect x = FigureUtility x :=
  expenditureInverse_recovered figure_candidateSystem hx

/-- The literal indirect-utility construction fails continuity despite all candidate hypotheses. -/
theorem figureIndirect_not_continuous_recovery :
    ¬ ContinuousOn (IndirectRecoveredUtility FigureIndirect) (nonnegOrthant 2) := by
  intro h
  exact figure_utility_not_continuous (h.congr fun x hx => (figureIndirect_recovery hx).symm)

/-- At (1,0), utility four is approached from the left by values tending to two, so lower
semicontinuity fails. -/
theorem figure_not_lowerSemicontinuous_meeting :
    ¬ LowerSemicontinuousWithinAt FigureUtility (nonnegOrthant 2) ![1, 0] := by
  intro hu
  have hpath : Tendsto (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (𝓝[<] 1)
      (𝓝[nonnegOrthant 2] ![1, 0]) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht i
      fin_cases i
      · exact ht.1.le
      · exact le_rfl
  have hev := hpath.eventually (hu 3 (by
    change (3 : ℝ) < FigureUtility ![1, 0]
    rw [figure_utility_meeting_point]
    norm_num))
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htu⟩ := (hI.and hev).exists
  change 3 < FigureUtility ![t, 0] at htu
  rw [figure_utility_axis_left ht.1.le ht.2] at htu
  linarith [ht.2]

/-- The discontinuity is never a solution of the consumer problem at strictly positive prices,
at any income. -/
theorem figure_meeting_not_consumer_optimal {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    (y : ℝ) : (![1, 0] : Fin 2 → ℝ) ∉ walrasianDemand FigureUtility p y := by
  intro hx
  have hbudget : p 0 ≤ y := by simpa [dotProduct, Fin.sum_univ_two] using hx.1.2
  have hy : 0 ≤ y := (hp 0).le.trans hbudget
  have he := indirectUtility_eq_of_mem hx
  rw [figureIndirect_actual hp hy, figure_utility_meeting_point] at he
  have hbound := (expenditureInverse_le_iff figure_candidateSystem hp hy
    (by norm_num : (0 : ℝ) ≤ 4)).mp (show FigureIndirect p y ≤ 4 by rw [he])
  linarith [figure_cost_below_meeting hp]

/-- Every positive-price nonnegative-income budget has an optimizer avoiding the discontinuity
and attaining the exact inverse utility. -/
theorem figureIndirect_avoiding_maximizer {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : ∃ x ∈ walrasianDemand FigureUtility p y,
      x ≠ ![1, 0] ∧ FigureUtility x = FigureIndirect p y := by
  obtain ⟨x, hx, hval⟩ := indirectRecoveredUtility_attainment figureIndirect_candidate hp hy
  have hx' : x ∈ walrasianDemand FigureUtility p y := by
    refine ⟨hx.1, fun z hz => ?_⟩
    rw [← figureIndirect_recovery hz.1, ← figureIndirect_recovery hx.1.1]
    exact hx.2 z hz
  refine ⟨x, hx', ?_, ?_⟩
  · intro he
    exact figure_meeting_not_consumer_optimal hp y (he ▸ hx')
  · rw [← figureIndirect_recovery hx.1.1]
    exact hval

/-- Assigning any value at most four to the meeting point preserves indirect utility, in
particular every reassignment in the source interval [2,4]. -/
theorem figure_override_indirect {r : ℝ} (hr : r ≤ 4) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility (FigureUtilityWithValue r) p y = FigureIndirect p y := by
  classical
  obtain ⟨x, hx, hne, hval⟩ := figureIndirect_avoiding_maximizer hp hy
  have hlu : ∀ z, FigureUtilityWithValue r z ≤ FigureUtility z := by
    intro z
    unfold FigureUtilityWithValue
    split_ifs with he
    · simpa only [he, figure_utility_meeting_point] using hr
    · exact le_rfl
  have hxe : FigureUtilityWithValue r x = FigureUtility x := by
    simp only [FigureUtilityWithValue, ite_eq_right hne]
  have hx' : x ∈ walrasianDemand (FigureUtilityWithValue r) p y :=
    ⟨hx.1, fun z hz => (hlu z).trans ((hx.2 z hz).trans_eq hxe.symm)⟩
  exact (indirectUtility_eq_of_mem hx').trans (hxe.trans hval)

/-- **Counterexample, p. 274:** all candidate indirect-utility hypotheses hold, but the literal
recovered utility is discontinuous. -/
theorem figure_indirect_counterexample :
    CandidateIndirect FigureIndirect ∧
      (∀ x ∈ nonnegOrthant 2, IndirectRecoveredUtility FigureIndirect x = FigureUtility x) ∧
      ¬ ContinuousOn (IndirectRecoveredUtility FigureIndirect) (nonnegOrthant 2) :=
  ⟨figureIndirect_candidate, fun _ hx => figureIndirect_recovery hx,
    figureIndirect_not_continuous_recovery⟩

end Kreps.ClassicDemandTheory

set_option linter.style.longLine false
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Complete
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.TransitivePref
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Rational
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.PrefChoice
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.UtilityPref
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Represents
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Strict
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Indifferent
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.utilityPref_rational
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.NonnegativeOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.LocallyInsatiable
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Mix
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ConvexMenu
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ConvexPreference
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.StrictlyConvexPreference
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ConcaveUtility
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.QuasiConcaveUtility
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.StrictlyQuasiConcaveUtility
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.PositivePrices
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ZeroBundle
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.Expenditure
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.BudgetSet
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_nonneg
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_nonempty
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.commodity_expenditure_le
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_coordinate_bound
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_continuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_isClosed
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_isCompact
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_mix
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_convex
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ScalePrices
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_scalePrices
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_scale
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.nonnegOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.mem_nonnegOrthant_iff
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.range_val_nonnegativeOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convexCombination_apply
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_nonnegOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_1_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_2_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_3_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_4_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_5_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_C_6_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_figure_2_C_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_figure_2_C_4
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_figure_2_C_5
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_figure_2_C_6
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.not_convex_figure_2_C_2
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.not_convex_figure_2_C_3
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.StrictlyPositive
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.definition_2_D_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetHyperplane
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.image_val_krepsBudgetSet
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_zero_wealth
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetHyperplane_orthogonal
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetLine_two_goods
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_subset_of_price_fall
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_ssubset_of_price_fall
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetLine_steeper
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.convex_budgetSet
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSetOn
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSetOn_nonnegOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_D_3b
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_D_3a
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_D_4_income
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_D_4_consumption
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_D_4_set
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_D_4
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_D_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_D_2
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.PWDomain
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.DemandCorrespondence
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.DemandFunction
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.HomogeneousZeroCorr
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.WalrasLawCorr
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.HomogeneousZero
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.WalrasLaw
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.toCorrespondence
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.homogeneousZero_iff_corr
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.walrasLaw_iff_corr
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.pwDomain_smul
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_smul
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.vertex_mem_budgetSet
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_eq_imp_proportional
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.demand_depends_only_on_budget
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.walrasianBudgetFamily
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetSet_infinite
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.finite_not_mem_walrasianBudgetFamily
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.normalize_price
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.normalize_wealth
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.priceEffect
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.wealthEffect
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.priceJacobian
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.wealthJacobian
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.prod_eq_sum_single
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.deriv_apply_eq
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.deriv_apply_eq_mulVec
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.engelFunction
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.wealthExpansionPath
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.NormalAt
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.InferiorAt
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.NormalDemand
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.GiffenAt
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.inferiorAt_iff_not_normalAt
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.priceEffect_fderiv
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.demand_2_E_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_1_homogeneous
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.demand_2_E_1_expenditure
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_1_walras_iff
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_7
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.FullMenus
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.ChoiceRule
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.FeasibleOn
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Feasible
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.FiniteNonempty
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.CoherentOn
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Coherent
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Complete
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.TransitivePref
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Rational
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.PrefChoice
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.UtilityPref
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.UtilityChoice
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Represents
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Revealed
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Strict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Indifferent
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.NoBetterThan
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.complete_refl
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.prefChoice_feasible
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.feasible_empty
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.represents_choice
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.coherent_iff_on_full
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.euclidDist
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.euclidDist_nonneg
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.euclidDist_comm
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.abs_sub_le_euclidDist
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dist_le_euclidDist
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.euclidDist_le_sqrt_mul_dist
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.euclidDist_add_const
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exists_pos_le_of_pos
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RationalOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.restrictPref
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RepresentsOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.utilityPref
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefMonotone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefStronglyMonotone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.LocallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.upperContour
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.lowerContour
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indifferenceSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefStrictlyConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.Homothetic
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.quasilinearDomain
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.unitVec
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.QuasilinearWrt
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefContinuous
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasianDemandOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasianDemand
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasianDemandPref
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtilityOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mem_walrasianDemand_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasianDemand_eq_pref
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasianDemand_eq_pref_of_represents
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtilityOn_eq_of_mem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtility_eq_of_mem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.rationalOn_iff_rational
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.representsOn_iff_represents
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RepresentsOn.rationalOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RepresentsOn.strict_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RepresentsOn.indifferent_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.representsOn_utilityPref
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.dotProduct_eq_transpose_mul
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.vecMul_eq_transpose_mul
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.jacobian
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.jacobian_mulVec
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.gradientVec
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.gradient_eq_transpose_jacobian
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.fderiv_apply_eq_gradient_dot
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.partialJacobianFst
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.partialJacobianFst_apply
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hessianMatrix
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.equation_M_A_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.equation_M_A_2
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.equation_M_A_3
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.equation_M_A_5
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.rank_vecMulVec_le_one
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.equation_M_A_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.halfSpace
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.hyperplane
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.hyperplane_normal
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_halfSpace
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_hyperplane
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.isClosed_halfSpace
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_inter_section_3_F
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotCLM
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotCLM_apply
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.gradientVec_dualityDotCLM
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotCLM_gradientVec
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotCLM_injective
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_hasFDerivAt_dot_left
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_abs_dotProduct_le
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_exists_dot_of_clm
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.separation_section_3_F
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFnE
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportArgmin
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFnE_eq_coe
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFnE_eq_bot
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.eq_supportFnE_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn_eq_of_mem_argmin
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn_le
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.le_supportFn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn_smul
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_supportDomain
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn_concaveOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.subset_supportHalfSpace
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.halfspace_inter_eq_closure
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_F_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_F_1_halfspaces
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_F_2
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_F_2_example
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.SupportDifferentiableAt
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.footnote_3_F_14
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.supportFn_bounded_sublevel
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_unique_of_differentiable
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_key_estimate
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.duality_differentiable_of_unique
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_F_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityCounterexampleSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_F_1_nonconvex_counterexample
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.prefs_strict_of_weak_strict
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_1a
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_1b
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.nonnegOrthant_upward
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_1b_orthant
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_1_needs_commodity
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.locallyNonsatiated_no_thick_indifference
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.locallyNonsatiated_not_all_bads
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.definition_3_B_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.prefConvex_iff_of_convex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_of_prefConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.half_mixture_of_prefConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefStrictlyConvex.prefConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_2
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_3_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_B_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.figure_3_B_4_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.figure_3_B_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mc_line_hasDerivAt
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mc_line_hasDerivAt_at
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mc_le_deriv_of_slope
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.definition_M_C_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.definition_M_C_1_strict
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_M_C_2
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.concaveOn_iff_neg_convexOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_1_necessity
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_1_sufficiency
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_1_strict
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_1_convex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.definition_M_C_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.StrictlyQuasiconcaveOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.StrictlyQuasiconvexOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.strictlyQuasiconcaveOn_iff_min
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.quasiconcaveOn_iff_neg_quasiconvexOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.strictlyQuasiconcaveOn_iff_neg
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_M_C_7
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.quasiconcaveOn_of_concaveOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.quasiconcave_not_concave_cube
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.quasiconcaveOn_monotone_comp
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.concave_not_preserved
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.neg_pow_four_strictConcave
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mc_segment_point
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3_necessity
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3_sufficiency
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3_strict_sufficiency
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3_strict_necessity
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_C_3_cube
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.AsymmetricPref
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.NegativelyTransitive
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.WeakFromStrict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.IndifferenceFromStrict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9a
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9b
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strict_weak_trans
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.weak_strict_trans
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9c
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9d
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9e
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9f
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9g
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_9h
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_10
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.problem_1_9
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.OrderSeparating
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.exists_positive_summable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.WeightedUtility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.weightedTerm_le
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.weightedUtility_mono
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.weightedUtility_strict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.weightedUtility_represents
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.represents_of_countable_separating
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_11
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strict_iff_utility_lt
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.countable_separating_of_represents
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_12
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.NoWorseThan
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.StrictlyBetterThan
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.StrictlyWorseThan
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.ContinuousPreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.MetricContinuousPreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuousPreference_iff_metric
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuousPreference_of_continuous_utility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.ClosedContours
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.OpenStrictContours
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuousPreference_openStrictContours
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.closedContours_iff_openStrictContours
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.openStrictContours_continuousPreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_14c
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_14d
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.SequenceWeakContinuity
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.SequenceStrictContinuity
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_14a
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_14b
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.problem_1_11
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.exists_strict_between
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.dense_orderSeparating
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.represents_of_continuous_connected
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.NonnegativeOrthant
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_15
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_1_15_metric
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.MonotonePreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.StrictlyMonotonePreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.StrictAllIncreasePreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.GloballyInsatiable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.LocallyInsatiable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_2_monotone
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_2_strict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.monotone_all_representations
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.monotone_of_some_representation
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strict_all_representations
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strict_of_some_representation
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strictlyMonotone_monotone
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strictlyMonotone_strictAllIncrease
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.locallyInsatiable_iff_open
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.locallyInsatiable_global
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.globallyInsatiable_iff_utility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.locallyInsatiable_iff_utility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.RaisedBundle
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.raisedBundle_dist_le
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.strictAllIncrease_locallyInsatiable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.monotone_locallyInsatiable_strictAllIncrease
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuous_strictAllIncrease_monotone
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.problem_2_6
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.UnitSegment
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.LexicographicPreference
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.lexicographic_rational
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.lexicographic_not_representable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.problem_1_10
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_9_forward
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.compact_choice_of_continuous_utility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.indifference_on_connected_image
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.lemma_2_10
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.monotone_path_crossing
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.StrictRankSeparator
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.dense_strictRankSeparator
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.InteriorRankSet
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.interiorRank_witness
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.interiorRank_between
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.interiorRankSet_countable
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.RationalUnit
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.interiorRanks_orderIso
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.RationalRankValue
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rationalRankValue_bounds
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rationalRankValue_strictMono
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.RankCutSet
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutSet_nonempty
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutSet_bddAbove
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.RankCutUtility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_nonneg
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_le_one
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_mono
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_upper
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_lower
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_at_rank
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_strict
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_represents
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_attains_rationals
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuous_of_dense_rational_range
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.rankCutUtility_continuous
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuous_represents_of_continuous_connected
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_9
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_9_metric
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.Diagonal
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_continuous
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.MinCoordinate
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.MaxCoordinate
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.minCoordinate_nonneg
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.minCoordinate_le
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.le_maxCoordinate
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.maxCoordinate_nonneg
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_indifference_exists
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_weak_iff
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_indifferent_iff
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_indifference_unique
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonal_indifference_existsUnique
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.DiagonalCoordinate
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonalCoordinate_spec
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.DiagonalUtility
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonalUtility_nonneg
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonalUtility_represents
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonalUtility_diagonal
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuous_of_full_nonnegative_range
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.diagonalUtility_continuous
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.proposition_2_9_monotone
#print axioms Kreps.ClassicDemandTheory.PreferenceProperties.continuous_representation_strictAllIncrease
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RationalOn.refl
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RationalOn.strict_of_not
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.prefContinuous_iff_continuousPreference
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.PrefContinuous.isClosed_contours
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_3_relation
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_3_needs_rationality
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_2
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.lexPref
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_1_rational
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_1_stronglyMonotone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_1_strictlyConvex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.example_3_C_1_not_representable
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.example_3_C_1_not_continuous
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.extendOrthant
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.extendOrthant_apply
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.extendOrthant_continuous
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.representsOn_extendOrthant
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_C_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_C_1_convex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_C_1_monotone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.representsOn_comp_strictMono
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.jumpTransform
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.discontinuous_representation
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.utility_strict_of_monotone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.prefConvex_iff_quasiconcaveOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.prefStrictlyConvex_iff_strictlyQuasiconcaveOn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.flatUtility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_pref_no_concave_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_C_4
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.MarshallianDemand
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.mem_marshallianDemand_iff
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.mem_marshallianDemand_iff_isMaxOn
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_1a
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_1b
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.marshallianDemand_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_1c_convex
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.marshallianDemand_subsingleton
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_1c_unique
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.preferenceChoice_exhausts_budget
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_1d
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.SequentialUpper
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.SequentialLower
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ParametricMaxima
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.parametricMaxima_nonempty
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.parametricMaxima_sequentialUpper
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.sequentialUpper_upperHemicontinuousAt
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.sequentialLower_of_continuous_selections
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.LocalCompactBound
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ParametricValue
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.parametricValue_eq_of_maximum
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.parametricValue_continuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.LocalCompactBound.mono
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.SequentialUpper.isClosed
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.SequentialUpper.isCompact
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.continuous_of_singleton_correspondence
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.SameObjectiveUpperBounds
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.maximum_theorem_auxiliary
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.maximum_theorem
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.sameObjectiveUpperBounds_iff_value_eq
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.PriceIncome
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.ScaleBundle
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.scaleBundle_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.scaleBundle_one
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_scaleBundle
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_pos
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_price_continuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.expenditure_joint_continuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.BudgetAdjustmentFactor
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.BudgetAdjustment
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetAdjustment_self
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetAdjustment_feasible
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetAdjustment_continuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_continuous_selection
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_sequentialLower
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_sequentialUpper
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.budgetSet_localCompactBound
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.IndirectUtility
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.indirectUtility_eq_of_mem
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.indirectUtility_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_3a
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.consumer_maximum_theorem
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_3b
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.marshallianDemand_localCompactBound
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.marshallianDemand_isCompact
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.marshallianDemand_upperHemicontinuous
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_3c
#print axioms Kreps.ClassicDemandTheory.ConsumerDemand.proposition_3_3b_unique
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.budgetSet_coord_le
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.isClosed_budgetSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.isCompact_budgetSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.zero_mem_budgetSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.bddAbove_image_budgetSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.le_indirectUtility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_2_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.homogeneousZeroCorr_walrasianDemand
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dotProduct_sub_le_euclidDist
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exists_better_affordable
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_2_ii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.walrasLawCorr_walrasianDemand
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_2_iii_convex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_2_iii_unique
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_2_iii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.deriv_nonpos_of_feasible
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.gradientVec_apply
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.ump_kuhn_tucker
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equations_3_D_2_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_D_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_D_5
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.footnote_3_D_10
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.lagrange_multiplier_marginal_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.ump_kuhn_tucker_sufficient
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.ump_kuhn_tucker_sufficient_concave
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_3_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_3_ii_wealth
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_3_ii_prices
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.pwDomainSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_pwDomainSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_3_iii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtility_eq_kreps
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_D_3_iv
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.indirectUtility_comp
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.empConstraintSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.hicksianDemand
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure_eq_supportFn
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.mem_hicksianDemand_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_isClosed_nonnegOrthant
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.isClosed_empConstraintSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_bddBelow
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure_nonneg
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_dotProduct_pos
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_exists_scale_down
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure_eq_of_mem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_1_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_3_ii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_1_ii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_3_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_4_convex
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_4_unique
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_3_iii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_4_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_4_printed_counterexample
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_2_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_2_ii_utility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_2_ii_prices
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_convex_strictlyPositive
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_2_iii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure_le_linear
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_E_1_left
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_E_1_right
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_indirectUtility_ge_zero
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_E_4_left
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.equation_3_E_4_right
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.compensated_own_price
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_1_lam_pos
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_E_1_counterexample
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expDomain
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.lt_expenditure_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.expenditure_lt_iff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_indirectUtility_zero_wealth
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exp_continuousAt_indirectUtility_prices
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_E_2_iv
#print axioms Kreps.ClassicDemandTheory.NonnegativeIncomeDomain
#print axioms Kreps.ClassicDemandTheory.convex_nonnegativeIncomeDomain
#print axioms Kreps.ClassicDemandTheory.indirectUtility_continuousOn_nonnegative
#print axioms Kreps.ClassicDemandTheory.indirectUtility_quasiconvex_nonnegative
#print axioms Kreps.ClassicDemandTheory.indirectUtility_monotone_income
#print axioms Kreps.ClassicDemandTheory.indirectUtility_eq_zero_iff
#print axioms Kreps.ClassicDemandTheory.indirectUtility_strict_prices
#print axioms Kreps.ClassicDemandTheory.indirectUtility_tendsto_sup
#print axioms Kreps.ClassicDemandTheory.proposition_11_4
#print axioms Kreps.ClassicDemandTheory.Expenditure.GloballyInsatiable
#print axioms Kreps.ClassicDemandTheory.Expenditure.AdmissibleTarget
#print axioms Kreps.ClassicDemandTheory.Expenditure.HicksianDemand
#print axioms Kreps.ClassicDemandTheory.Expenditure.ExpenditureFunction
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_2a
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_2b
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_2c_convex
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_2c_unique
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_2d
#print axioms Kreps.ClassicDemandTheory.Expenditure.hicksianDemand_below_zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4a
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4b_zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4b_pos
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4c_utility
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4c_prices
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4d
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_5_support
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_4e
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3b_value
#print axioms Kreps.ClassicDemandTheory.Expenditure.ComprehensiveConvexHull
#print axioms Kreps.ClassicDemandTheory.Expenditure.subset_comprehensiveConvexHull
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_upward
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_convex
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_minimal
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_eq_iff
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_8
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_10
#print axioms Kreps.ClassicDemandTheory.Expenditure.dot_nonneg_of_nonneg
#print axioms Kreps.ClassicDemandTheory.Expenditure.bddBelow_of_subset_nonneg
#print axioms Kreps.ClassicDemandTheory.Expenditure.vcost_mono
#print axioms Kreps.ClassicDemandTheory.Expenditure.vcost_iii
#print axioms Kreps.ClassicDemandTheory.Expenditure.supportFn_hasFDerivAt_of_compact
#print axioms Kreps.ClassicDemandTheory.Expenditure.vcost_shephard
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_nonnegative
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.ExtendedExpenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_extendedExpenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_11_forward
#print axioms Kreps.ClassicDemandTheory.Expenditure.regular_utility_contour_recovery
#print axioms Kreps.ClassicDemandTheory.Expenditure.regular_utility_recovered_maximum
#print axioms Kreps.ClassicDemandTheory.Expenditure.regular_utility_unique
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_bounded_witness
#print axioms Kreps.ClassicDemandTheory.Expenditure.HullUtilityValues
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtilityValues_nonempty
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtilityValues_bddAbove
#print axioms Kreps.ClassicDemandTheory.Expenditure.HullUtility
#print axioms Kreps.ClassicDemandTheory.Expenditure.utility_le_hullUtility
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_monotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_mono
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_quasiconcave
#print axioms Kreps.ClassicDemandTheory.Expenditure.finite_scale_down
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_lowerSemicontinuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.HullPerspective
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullPerspective_closed
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_fixed_perspective
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_of_fixed_perspective
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_9
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_recovered
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_11_iff
#print axioms Kreps.ClassicDemandTheory.Expenditure.corollary_10_12
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullPerspective_closed_graph
#print axioms Kreps.ClassicDemandTheory.Expenditure.comprehensiveConvexHull_closed_graph
#print axioms Kreps.ClassicDemandTheory.Expenditure.utility_contour_graph_closed
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_attained
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_upperContour
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_upperSemicontinuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_continuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_14_contours
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_14_maximum
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.Expenditure.hullUtility_unique
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_13
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hasDerivAt_line
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hasDerivAt_path
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hasDerivAt_path_apply
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.eventually_pwDomain
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hasDerivAt_eq_zero_of_eventually_const
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.walras_deriv_identity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.homogeneous_deriv_identity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.priceElasticity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.wealthElasticity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.budgetShare
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_1_matrix
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_1_elasticity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_2
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_2_matrix
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_3
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_E_3_matrix
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_2_price
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_2_wealth
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_3
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_3_via_homogeneity
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.HomogeneousOneInWealth
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_4_wealthJacobian
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_4
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_E_4_engel
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.WeakAxiom
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.ValuesInOrthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.compensatedWealth
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.CompensatedLawOfDemand
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.compensatedWealth_pos
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.weakAxiom_iff_compensated
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_F_1_i
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_F_1_ii
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_F_1
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.own_price_compensated_law
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.figure_2_F_4
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.leontiefDemand
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.leontiefDemand_walras
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.leontiefDemand_homogeneous
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.leontiefDemand_orthant
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.leontiefDemand_weakAxiom
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.own_price_strict_counterexample
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.NegSemidef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.NegDef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.PosSemidefMWG
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.PosDefMWG
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.posSemidefMWG_iff_neg
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.posDefMWG_iff_neg
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.NegDef.negSemidef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.posSemidefMWG_iff_posSemidef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.posDefMWG_iff_posDef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutskyMatrix
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutskyMatrix_eq
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutskyMatrix_mulVec
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.hasDerivAt_nonpos_of_right_le
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_F_2
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutsky_diag_nonpos
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.giffen_imp_inferior
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.proposition_2_F_3
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_7
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutsky_det_eq_zero
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.slutsky_not_negDef
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.symmetric_of_two_by_two
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_11
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_9b
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_8
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_5
#print axioms Kreps.ClassicDemandTheory.ConsumerChoice.exercise_2_F_5_infinitesimal
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.relations_isOpen_strictlyPositive
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.relations_eventually_strictlyPositive
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_empConstraintSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.shephard_lemma
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotLin
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.dualityDotLin_apply
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.eventually_hasFDerivAt_expenditure
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_2_i
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_2_ii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_2_iii
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_2_iv
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.every_good_has_substitute
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.jacobian_slutsky_comp
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.relations_indirectUtility_gt_zero
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_3
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.slutsky_matrix_properties
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.no_rationalization_of_asymmetric_slutsky
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.hicks_le_slutsky_compensation
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_4
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.royCounterexampleUtility
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.relations_cube_strictMono
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.royCounterexample_demand
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_G_4_printed_counterexample
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.exercise_3_G_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.HD1OnPos
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.MonotoneOnPos
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.posPrices
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_strictlyPositive_of_le
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_apply_eq_dot
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_concave_le_tangent
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_euler
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_gradient_nonneg
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_supergradient_mem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_H_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.integ_exists_supergradient
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.proposition_3_H_1_general
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.isClosed_recoveredSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.convex_recoveredSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet_subset_orthant
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet_upward
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet_antitone
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet_ssubset
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.subset_recoveredSet
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.recoveredSet_generates_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection.mk
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection.continuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection.concave
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection.homogeneous
#print axioms Kreps.ClassicDemandTheory.Expenditure.RegularPriceSection.monotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.RecoveredContour
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_15_geometry
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_15_attainment
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_15_nesting
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_15_exclusion
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.mk
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.zero_mem
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.nonnegative
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.downward
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.no_max
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.price
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.target_continuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.target_strictMono
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateSystem.unbounded
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateValues
#print axioms Kreps.ClassicDemandTheory.Expenditure.CandidateUtility
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateValues_zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateValues_bounded
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateValues_compact
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_greatest
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_monotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_closed_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_upperSemicontinuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_quasiconcave
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_mem_closure_better
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.mk
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.continuous
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.income_strictMono
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.prices_antitone
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.prices_strict
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.homogeneous
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.quasiconvex
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.zero
#print axioms Kreps.ClassicDemandTheory.CandidateIndirect.unbounded
#print axioms Kreps.ClassicDemandTheory.IncomeInverse
#print axioms Kreps.ClassicDemandTheory.candidateIndirect_surjective
#print axioms Kreps.ClassicDemandTheory.incomeInverse_eq_of_value
#print axioms Kreps.ClassicDemandTheory.incomeInverse_spec
#print axioms Kreps.ClassicDemandTheory.incomeInverse_value
#print axioms Kreps.ClassicDemandTheory.incomeInverse_le_iff
#print axioms Kreps.ClassicDemandTheory.incomeInverse_strictMono
#print axioms Kreps.ClassicDemandTheory.candidateIndirect_nonnegative
#print axioms Kreps.ClassicDemandTheory.incomeInverse_continuous
#print axioms Kreps.ClassicDemandTheory.incomeInverse_concave
#print axioms Kreps.ClassicDemandTheory.incomeInverse_homogeneous
#print axioms Kreps.ClassicDemandTheory.incomeInverse_monotone_prices
#print axioms Kreps.ClassicDemandTheory.incomeInverse_candidateSystem
#print axioms Kreps.ClassicDemandTheory.indirectUtility_ge_iff_extendedExpenditure_le
#print axioms Kreps.ClassicDemandTheory.hull_mem_iff_indirectUtility
#print axioms Kreps.ClassicDemandTheory.indirectUtility_le_of_hulls_subset
#print axioms Kreps.ClassicDemandTheory.proposition_11_5
#print axioms Kreps.ClassicDemandTheory.corollary_11_6
#print axioms Kreps.ClassicDemandTheory.proposition_11_7
#print axioms Kreps.ClassicDemandTheory.Expenditure.eventually_positive_prices
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_5
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_6
#print axioms Kreps.ClassicDemandTheory.Expenditure.ExpenditureDomain
#print axioms Kreps.ClassicDemandTheory.Expenditure.HicksianCorrespondence
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3a_value
#print axioms Kreps.ClassicDemandTheory.Expenditure.hicksian_localCompactBound
#print axioms Kreps.ClassicDemandTheory.Expenditure.hicksian_sequentialUpper
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3b_demand
#print axioms Kreps.ClassicDemandTheory.Expenditure.strictlyQuasiconcave_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3c
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3a_upper
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_3a_demand
#print axioms Kreps.ClassicDemandTheory.Expenditure.JacksonCondition
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_lowerSemicontinuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_jackson
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_continuous_iff_jackson
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_range
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_unique
#print axioms Kreps.ClassicDemandTheory.Expenditure.locallyNonsatiated_globallyInsatiable
#print axioms Kreps.ClassicDemandTheory.Expenditure.expenditure_candidateSystem
#print axioms Kreps.ClassicDemandTheory.Expenditure.regular_utility_real_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_of_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.expenditure_jackson
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_admissible
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_16
#print axioms Kreps.ClassicDemandTheory.Expenditure.candidateUtility_unique_of_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.proposition_10_17_existence
#print axioms Kreps.ClassicDemandTheory.IndirectContour
#print axioms Kreps.ClassicDemandTheory.IndirectRecoveredUtility
#print axioms Kreps.ClassicDemandTheory.indirectContour_eq_recovered
#print axioms Kreps.ClassicDemandTheory.indirectContour_geometry
#print axioms Kreps.ClassicDemandTheory.indirectRecoveredUtility_greatest
#print axioms Kreps.ClassicDemandTheory.indirectRecoveredUtility_eq_sSup
#print axioms Kreps.ClassicDemandTheory.indirectRecoveredUtility_budget_bound
#print axioms Kreps.ClassicDemandTheory.indirectRecoveredUtility_attainment
#print axioms Kreps.ClassicDemandTheory.indirectRecoveredUtility_indirect
#print axioms Kreps.ClassicDemandTheory.proposition_11_8
#print axioms Kreps.ClassicDemandTheory.WeakIndirectJacksonCondition
#print axioms Kreps.ClassicDemandTheory.indirectJackson_weak_necessary
#print axioms Kreps.ClassicDemandTheory.indirectJackson_iff
#print axioms Kreps.ClassicDemandTheory.recovered_continuous_iff_weakJackson
#print axioms Kreps.ClassicDemandTheory.problem_11_5_recovered_properties
#print axioms Kreps.ClassicDemandTheory.IndirectJacksonCondition
#print axioms Kreps.ClassicDemandTheory.indirectJackson_iff_weak
#print axioms Kreps.ClassicDemandTheory.proposition_11_9_necessary
#print axioms Kreps.ClassicDemandTheory.proposition_11_9
#print axioms Kreps.ClassicDemandTheory.candidateIndirect_of_utility
#print axioms Kreps.ClassicDemandTheory.problem_11_5_forward
#print axioms Kreps.ClassicDemandTheory.problem_11_5_reverse
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.LocallySolvable
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.swapSystem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.hasStrictFDerivAt_swapSystem
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.locallySolvable_of_eventually
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_E_1
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.theorem_M_E_1_contDiff
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.implicit_function_one_variable
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.inverse_function_theorem_M_E
#print axioms Kreps.ClassicDemandTheory.ClassicalDemand.RegularSystemAt
#print axioms Kreps.ClassicDemandTheory.proposition_A7_1
#print axioms Kreps.ClassicDemandTheory.dot_nonneg_of_nonneg
#print axioms Kreps.ClassicDemandTheory.bddBelow_of_subset_nonneg
#print axioms Kreps.ClassicDemandTheory.vcost_mono
#print axioms Kreps.ClassicDemandTheory.supportFn_hasFDerivAt_of_compact
#print axioms Kreps.ClassicDemandTheory.vcost_shephard
#print axioms Kreps.ClassicDemandTheory.expenditure_derivative_of_singleton
#print axioms Kreps.ClassicDemandTheory.roys_identity_local
#print axioms Kreps.ClassicDemandTheory.slutsky_equation_local
#print axioms Kreps.ClassicDemandTheory.walrasianDemand_mem_iff_native
#print axioms Kreps.ClassicDemandTheory.local_demand_continuousAt
#print axioms Kreps.ClassicDemandTheory.hasFDerivAt_of_eventually_between
#print axioms Kreps.ClassicDemandTheory.strictFDerivAt_moving_difference
#print axioms Kreps.ClassicDemandTheory.hasFDerivAt_mul_continuous_zero
#print axioms Kreps.ClassicDemandTheory.optimalValue_hasFDerivAt_of_repairs
#print axioms Kreps.ClassicDemandTheory.convex_continuousDerivative_strictWithin
#print axioms Kreps.ClassicDemandTheory.contDiffOn_strictWithin
#print axioms Kreps.ClassicDemandTheory.contDiffOn_moving_difference
#print axioms Kreps.ClassicDemandTheory.optimalValue_hasFDerivAt_of_withinRepairs
#print axioms Kreps.ClassicDemandTheory.CoordinateBudgetRepair
#print axioms Kreps.ClassicDemandTheory.coordinateBudgetRepair_self
#print axioms Kreps.ClassicDemandTheory.coordinateBudgetRepair_expenditure
#print axioms Kreps.ClassicDemandTheory.coordinateBudgetRepair_nonnegative
#print axioms Kreps.ClassicDemandTheory.BudgetDiscrepancy
#print axioms Kreps.ClassicDemandTheory.price_change_dot_hasFDerivAt
#print axioms Kreps.ClassicDemandTheory.uniqueDiffOn_nonnegOrthant
#print axioms Kreps.ClassicDemandTheory.proposition_11_1
#print axioms Kreps.ClassicDemandTheory.exists_positive_consumption
#print axioms Kreps.ClassicDemandTheory.singleton_selection_of_locally_unique
#print axioms Kreps.ClassicDemandTheory.indirectUtility_differentiableAt_of_unique
#print axioms Kreps.ClassicDemandTheory.proposition_11_1_partials
#print axioms Kreps.ClassicDemandTheory.corollary_11_2
#print axioms Kreps.ClassicDemandTheory.corollary_11_3
#print axioms Kreps.ClassicDemandTheory.problem117Demand
#print axioms Kreps.ClassicDemandTheory.problem117Utility
#print axioms Kreps.ClassicDemandTheory.problem117Alternative
#print axioms Kreps.ClassicDemandTheory.problem117_budget
#print axioms Kreps.ClassicDemandTheory.problem117_unique
#print axioms Kreps.ClassicDemandTheory.problem117_max
#print axioms Kreps.ClassicDemandTheory.problem_11_7
#print axioms Kreps.ClassicDemandTheory.problem117_alternative_at_demand
#print axioms Kreps.ClassicDemandTheory.problem117_alternative_demand
#print axioms Kreps.ClassicDemandTheory.problem117_continuous
#print axioms Kreps.ClassicDemandTheory.locallyNonsatiated_of_ray_shift
#print axioms Kreps.ClassicDemandTheory.problem117_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.problem117_different_preferences
#print axioms Kreps.ClassicDemandTheory.hicksian_derivative_negSemidef
#print axioms Kreps.ClassicDemandTheory.hicksian_derivative_symmetric
#print axioms Kreps.ClassicDemandTheory.proposition_11_12
#print axioms Kreps.ClassicDemandTheory.compensated_substitutes_symmetric
#print axioms Kreps.ClassicDemandTheory.compensated_complements_symmetric
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.Complete
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.TransitivePref
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.Rational
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.Strict
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.Indifferent
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.PrefChoice
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.UtilityPref
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.Represents
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.complete_refl
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.strict_weak_trans
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.weak_strict_trans
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.utilityPref_rational
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.represents_rational
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.strict_iff_utility_lt
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.DirectWeak
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.DirectStrict
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.RevealedWeak
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.RevealedStrict
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.MatrixGARP
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.directWeak_revealedWeak
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.directStrict_revealedStrict
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.revealedStrict_weak
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.revealedWeak_strict_trans
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.revealedStrict_weak_trans
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.revealedStrict_trans
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.matrixGARP_no_reverse
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.matrixGARP_iff_return_cost
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.matrixGARP_diagonal_zero
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.negative_diagonal_not_matrixGARP
#print axioms Kreps.ClassicDemandTheory.RevealedPreference.matrixGARP_of_scores
#print axioms Kreps.ClassicDemandTheory.DemandRevealed
#print axioms Kreps.ClassicDemandTheory.DemandWARP
#print axioms Kreps.ClassicDemandTheory.DemandSARP
#print axioms Kreps.ClassicDemandTheory.DemandFeasible
#print axioms Kreps.ClassicDemandTheory.utility_strict_of_strict_budget
#print axioms Kreps.ClassicDemandTheory.corollary_11_13
#print axioms Kreps.ClassicDemandTheory.demandRevealed_utility_lt
#print axioms Kreps.ClassicDemandTheory.demandSARP_of_unique_utility
#print axioms Kreps.ClassicDemandTheory.demandWARP_of_demandSARP
#print axioms Kreps.ClassicDemandTheory.demandSARP_homogeneous
#print axioms Kreps.ClassicDemandTheory.weakAxiom_of_demandWARP
#print axioms Kreps.ClassicDemandTheory.demandWARP_compensated
#print axioms Kreps.ClassicDemandTheory.demandWARP_compensated_prices
#print axioms Kreps.ClassicDemandTheory.BudgetStrictRevealed
#print axioms Kreps.ClassicDemandTheory.budgetStrictRevealed_walras
#print axioms Kreps.ClassicDemandTheory.demandWARP_slutsky_negSemidef
#print axioms Kreps.ClassicDemandTheory.satiatedUtility
#print axioms Kreps.ClassicDemandTheory.satiatedUtility_continuous
#print axioms Kreps.ClassicDemandTheory.satiatedUtility_unique_maximum
#print axioms Kreps.ClassicDemandTheory.satiatedUtility_strictlyConvex
#print axioms Kreps.ClassicDemandTheory.satiatedUtility_demand
#print axioms Kreps.ClassicDemandTheory.sarp_does_not_imply_walrasLaw
#print axioms Kreps.ClassicDemandTheory.implicit_contDiffAt_of_continuous_solution
#print axioms Kreps.ClassicDemandTheory.borderedOperator
#print axioms Kreps.ClassicDemandTheory.demandJacobian
#print axioms Kreps.ClassicDemandTheory.scaleFirst
#print axioms Kreps.ClassicDemandTheory.scaleFirst_invertible
#print axioms Kreps.ClassicDemandTheory.borderedOperator_multiplier_ne_zero
#print axioms Kreps.ClassicDemandTheory.demandJacobian_invertible
#print axioms Kreps.ClassicDemandTheory.demandSystem
#print axioms Kreps.ClassicDemandTheory.demandSystem_contDiffAt
#print axioms Kreps.ClassicDemandTheory.demandSystem_unknown_derivative
#print axioms Kreps.ClassicDemandTheory.demandSystem_solution_contDiffAt
#print axioms Kreps.ClassicDemandTheory.marginalGradient
#print axioms Kreps.ClassicDemandTheory.marginalGradient_contDiffAt
#print axioms Kreps.ClassicDemandTheory.positive_near
#print axioms Kreps.ClassicDemandTheory.positive_orthant_mem_nhds
#print axioms Kreps.ClassicDemandTheory.borderedOperator_gradient_ne_zero
#print axioms Kreps.ClassicDemandTheory.interior_optimum_contDiffAt
#print axioms Kreps.ClassicDemandTheory.activeEmbedding
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_apply
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_coordinate
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_off
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_reconstruct
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_nonnegative
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_expenditure
#print axioms Kreps.ClassicDemandTheory.active_utility_contDiffOn
#print axioms Kreps.ClassicDemandTheory.active_demand_optimal
#print axioms Kreps.ClassicDemandTheory.proposition_11_10
#print axioms Kreps.ClassicDemandTheory.borderedOperator_coordinates
#print axioms Kreps.ClassicDemandTheory.borderedOperator_basis
#print axioms Kreps.ClassicDemandTheory.activeEmbedding_basis
#print axioms Kreps.ClassicDemandTheory.active_marginalGradient
#print axioms Kreps.ClassicDemandTheory.scalarMap_invertible
#print axioms Kreps.ClassicDemandTheory.smooth_income_inverse
#print axioms Kreps.ClassicDemandTheory.problem_11_3_joint
#print axioms Kreps.ClassicDemandTheory.problem_11_3
#print axioms Kreps.ClassicDemandTheory.emp_kuhn_tucker_necessary
#print axioms Kreps.ClassicDemandTheory.emp_kuhn_tucker_sufficient
#print axioms Kreps.ClassicDemandTheory.emp_kuhn_tucker_sufficient_concave
#print axioms Kreps.ClassicDemandTheory.interior_demand_contDiffAt
#print axioms Kreps.ClassicDemandTheory.smooth_indirect_of_interior_demand
#print axioms Kreps.ClassicDemandTheory.bordered_income_derivative_pos
#print axioms Kreps.ClassicDemandTheory.hicksian_smooth_of_smooth_demand
#print axioms Kreps.ClassicDemandTheory.problem_11_6
#print axioms Kreps.ClassicDemandTheory.literal_log_tangent
#print axioms Kreps.ClassicDemandTheory.literal_log_tangent_strict
#print axioms Kreps.ClassicDemandTheory.literalLogUtility
#print axioms Kreps.ClassicDemandTheory.literalLogDomain
#print axioms Kreps.ClassicDemandTheory.literalLogDemand
#print axioms Kreps.ClassicDemandTheory.literalLog_support_strict
#print axioms Kreps.ClassicDemandTheory.literalLogDemand_singleton
#print axioms Kreps.ClassicDemandTheory.literalLogDemand_eq_walrasian
#print axioms Kreps.ClassicDemandTheory.switchingLogUtility
#print axioms Kreps.ClassicDemandTheory.switchingLogBundle
#print axioms Kreps.ClassicDemandTheory.switchingLog_contDiffOn
#print axioms Kreps.ClassicDemandTheory.switchingLog_strictConcave
#print axioms Kreps.ClassicDemandTheory.switchingLog_demand_low
#print axioms Kreps.ClassicDemandTheory.switchingLog_demand_high
#print axioms Kreps.ClassicDemandTheory.switchingLog_demand
#print axioms Kreps.ClassicDemandTheory.switchingLog_second_abs
#print axioms Kreps.ClassicDemandTheory.switchingLog_not_differentiable
#print axioms Kreps.ClassicDemandTheory.switchingPriceBundle
#print axioms Kreps.ClassicDemandTheory.switchingLog_price_high
#print axioms Kreps.ClassicDemandTheory.switchingLog_price_low
#print axioms Kreps.ClassicDemandTheory.switchingLog_price_demand
#print axioms Kreps.ClassicDemandTheory.switchingPrice_first_abs
#print axioms Kreps.ClassicDemandTheory.switchingLog_price_not_differentiable
#print axioms Kreps.ClassicDemandTheory.problem111Utility
#print axioms Kreps.ClassicDemandTheory.problem111Domain
#print axioms Kreps.ClassicDemandTheory.problem111Demand
#print axioms Kreps.ClassicDemandTheory.problem111Bundle
#print axioms Kreps.ClassicDemandTheory.problem111Multiplier
#print axioms Kreps.ClassicDemandTheory.problem111Indirect
#print axioms Kreps.ClassicDemandTheory.problem111Utility_eq
#print axioms Kreps.ClassicDemandTheory.problem111Domain_eq
#print axioms Kreps.ClassicDemandTheory.problem111Demand_eq
#print axioms Kreps.ClassicDemandTheory.problem111_low
#print axioms Kreps.ClassicDemandTheory.problem111_high
#print axioms Kreps.ClassicDemandTheory.problem_11_1_demand
#print axioms Kreps.ClassicDemandTheory.problem111_zero_income
#print axioms Kreps.ClassicDemandTheory.problem111_indirect_formula
#print axioms Kreps.ClassicDemandTheory.problem111_indirect_max
#print axioms Kreps.ClassicDemandTheory.problem111_low_derivative
#print axioms Kreps.ClassicDemandTheory.problem111_high_derivative
#print axioms Kreps.ClassicDemandTheory.problem111_indirect_threshold
#print axioms Kreps.ClassicDemandTheory.problem_11_1_envelope
#print axioms Kreps.ClassicDemandTheory.problem111_utility_derivative
#print axioms Kreps.ClassicDemandTheory.problem111_multiplier_conditions
#print axioms Kreps.ClassicDemandTheory.budget_selection_isBigO
#print axioms Kreps.ClassicDemandTheory.linear_indirect_scale
#print axioms Kreps.ClassicDemandTheory.linear_indirect_origin_derivative
#print axioms Kreps.ClassicDemandTheory.origin_moving_remainder
#print axioms Kreps.ClassicDemandTheory.selectedDemand
#print axioms Kreps.ClassicDemandTheory.selectedDemand_mem
#print axioms Kreps.ClassicDemandTheory.indirect_zeroIncome_derivative
#print axioms Kreps.ClassicDemandTheory.problem_11_2_zeroIncome
#print axioms Kreps.ClassicDemandTheory.origin_slope_isLUB
#print axioms Kreps.ClassicDemandTheory.indirectDerivativeField
#print axioms Kreps.ClassicDemandTheory.indirectDerivativeField_eq
#print axioms Kreps.ClassicDemandTheory.indirectDerivativeField_continuousAt
#print axioms Kreps.ClassicDemandTheory.indirectUtility_contDiffAt_of_unique
#print axioms Kreps.ClassicDemandTheory.problem_11_2_jointExpenditure
#print axioms Kreps.ClassicDemandTheory.oneGood_demand
#print axioms Kreps.ClassicDemandTheory.oneGood_indirect
#print axioms Kreps.ClassicDemandTheory.oneGood_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.kinkValue
#print axioms Kreps.ClassicDemandTheory.kinkValue_strictMono
#print axioms Kreps.ClassicDemandTheory.kinkValue_continuous
#print axioms Kreps.ClassicDemandTheory.kinkValue_abs
#print axioms Kreps.ClassicDemandTheory.kinkValue_not_differentiable
#print axioms Kreps.ClassicDemandTheory.kink_indirect_income
#print axioms Kreps.ClassicDemandTheory.kink_indirect_price
#print axioms Kreps.ClassicDemandTheory.problem_11_2_counterexample
#print axioms Kreps.ClassicDemandTheory.HicksianSubstitutes
#print axioms Kreps.ClassicDemandTheory.HicksianComplements
#print axioms Kreps.ClassicDemandTheory.MarshallianSubstitutes
#print axioms Kreps.ClassicDemandTheory.MarshallianComplements
#print axioms Kreps.ClassicDemandTheory.hicksian_cross_symmetry
#print axioms Kreps.ClassicDemandTheory.cross_price_income_decomposition
#print axioms Kreps.ClassicDemandTheory.cross_price_sign_threshold
#print axioms Kreps.ClassicDemandTheory.asymmetricUtility
#print axioms Kreps.ClassicDemandTheory.negativeExp_support
#print axioms Kreps.ClassicDemandTheory.negativeExp_support_strict
#print axioms Kreps.ClassicDemandTheory.asymmetricUtility_demand
#print axioms Kreps.ClassicDemandTheory.asymmetricDemand
#print axioms Kreps.ClassicDemandTheory.asymmetricDemand_optimal
#print axioms Kreps.ClassicDemandTheory.asymmetricDemand_base
#print axioms Kreps.ClassicDemandTheory.asymmetricUtility_smooth
#print axioms Kreps.ClassicDemandTheory.asymmetricUtility_locallyNonsatiated
#print axioms Kreps.ClassicDemandTheory.asymmetricDemand_continuous
#print axioms Kreps.ClassicDemandTheory.asymmetricDemand_local_optimal
#print axioms Kreps.ClassicDemandTheory.asymmetric_price_one
#print axioms Kreps.ClassicDemandTheory.asymmetric_price_zero
#print axioms Kreps.ClassicDemandTheory.asymmetric_cross_effects
#print axioms Kreps.ClassicDemandTheory.SlutskyCompensatedDemand
#print axioms Kreps.ClassicDemandTheory.slutsky_compensation_wealth
#print axioms Kreps.ClassicDemandTheory.slutsky_compensation_utility
#print axioms Kreps.ClassicDemandTheory.hicks_compensation_le_slutsky
#print axioms Kreps.ClassicDemandTheory.compensation_strict_iff
#print axioms Kreps.ClassicDemandTheory.compensated_derivatives_agree
#print axioms Kreps.ClassicDemandTheory.figure_11_1
#print axioms Kreps.ClassicDemandTheory.figure_11_1_witness
#print axioms Kreps.ClassicDemandTheory.hessianMatrix
#print axioms Kreps.ClassicDemandTheory.hessianMatrix_quad
#print axioms Kreps.ClassicDemandTheory.mj_line_second_deriv
#print axioms Kreps.ClassicDemandTheory.mj_line_deriv_eventually
#print axioms Kreps.ClassicDemandTheory.mc_line_second_deriv_at
#print axioms Kreps.ClassicDemandTheory.mc_eventually_gt_of_quad_pos
#print axioms Kreps.ClassicDemandTheory.theorem_M_C_2
#print axioms Kreps.ClassicDemandTheory.theorem_M_C_2_strict
#print axioms Kreps.ClassicDemandTheory.utilityHessian
#print axioms Kreps.ClassicDemandTheory.utilityHessian_symmetric
#print axioms Kreps.ClassicDemandTheory.concave_iff_hessian_nonpositive
#print axioms Kreps.ClassicDemandTheory.strictlyConcave_of_hessian_negative
#print axioms Kreps.ClassicDemandTheory.open_domain_needs_convexity
#print axioms Kreps.ClassicDemandTheory.Expenditure.QuadraticInput
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadraticInput_minimizes
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadraticInput_bounds
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadraticInput_lt_intercept
#print axioms Kreps.ClassicDemandTheory.Expenditure.QuadraticContourUtility
#print axioms Kreps.ClassicDemandTheory.Expenditure.QuadraticBundle
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadraticBundle_minimizes
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_formula
#print axioms Kreps.ClassicDemandTheory.Expenditure.FigureIntercept
#print axioms Kreps.ClassicDemandTheory.Expenditure.FigureCurvature
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_parameter_sum
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_parameters_monotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_intercept_nonneg
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_intercept_pos
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_curvature_ge_one
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_intercept_high
#print axioms Kreps.ClassicDemandTheory.Expenditure.FigureExpenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_le_graph
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_monotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_strict_intercept
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_strict_curvature
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_expenditure_strictMono
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_expenditure_continuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_expenditure_zero
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_expenditure_lower_bound
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_expenditure_unbounded
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_candidateSystem
#print axioms Kreps.ClassicDemandTheory.Expenditure.quadratic_recovered_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.FigureUtility
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_axis_contour
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_meeting_point
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_axis_left
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_not_jackson
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_not_continuous
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_properties
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_strict_increase
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_not_continuousAt_meeting
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_horizontal_tangent
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_hicksian_minimizer
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_minimizer_avoids_meeting
#print axioms Kreps.ClassicDemandTheory.Expenditure.FigureUtilityWithValue
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_override_expenditure
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_override_reconstruction
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_axis_right
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_axis_strict
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_slack_improvement
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_constraint_binding
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_utility_strictlyMonotone
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_parameters_low
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_parameters_middle
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_parameters_high
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_cost_below_meeting
#print axioms Kreps.ClassicDemandTheory.Expenditure.figure_meeting_not_minimizer
#print axioms Kreps.ClassicDemandTheory.ExpenditureInverse
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_surjective
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_eq_of_value
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_spec
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_le_iff
#print axioms Kreps.ClassicDemandTheory.le_expenditureInverse_iff
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_continuous
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_candidate
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_contour
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_recovered
#print axioms Kreps.ClassicDemandTheory.expenditureInverse_indirect
#print axioms Kreps.ClassicDemandTheory.FigureIndirect
#print axioms Kreps.ClassicDemandTheory.figureIndirect_candidate
#print axioms Kreps.ClassicDemandTheory.figureIndirect_actual
#print axioms Kreps.ClassicDemandTheory.figureIndirect_recovery
#print axioms Kreps.ClassicDemandTheory.figureIndirect_not_continuous_recovery
#print axioms Kreps.ClassicDemandTheory.figure_not_lowerSemicontinuous_meeting
#print axioms Kreps.ClassicDemandTheory.figure_meeting_not_consumer_optimal
#print axioms Kreps.ClassicDemandTheory.figureIndirect_avoiding_maximizer
#print axioms Kreps.ClassicDemandTheory.figure_override_indirect
#print axioms Kreps.ClassicDemandTheory.figure_indirect_counterexample
