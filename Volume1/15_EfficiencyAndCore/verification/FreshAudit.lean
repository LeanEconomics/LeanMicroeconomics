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
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.EfficiencyAndCore.ConsumerDemand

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

end Kreps.EfficiencyAndCore.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.EfficiencyAndCore.ConsumerDemand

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

end Kreps.EfficiencyAndCore.ConsumerDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

# Commodities and consumption sets

MWG, Sections 2.B and 2.C, pp. 17–20. A commodity vector is a point of `ℝ^L`, encoded as
`Fin L → ℝ`. The standard consumption set is the nonnegative orthant `ℝ^L_+`; it is convex
(p. 19). The six consumption sets drawn in Figures 2.C.1–2.C.6 are defined for `L = 2`
(good `0` is the horizontal axis, good `1` the vertical axis), and the text's claims on
p. 20 are proved: the sets of Figures 2.C.1, 2.C.4, 2.C.5 and 2.C.6 are convex, and those of
Figures 2.C.2 and 2.C.3 are not.

The orthant is bridged to Kreps' `NonnegativeOrthant` subtype (Kreps I, Chapter 3).
-/

namespace Kreps.EfficiencyAndCore.ConsumerChoice

/-- **Section 2.C** (MWG, p. 19). The consumption set `ℝ^L_+ = {x ∈ ℝ^L : x_ℓ ≥ 0}`. -/
def nonnegOrthant (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ l, 0 ≤ x l}

/-- Membership in `ℝ^L_+` is the pointwise order `0 ≤ x`. -/
theorem mem_nonnegOrthant_iff {L : ℕ} (x : Fin L → ℝ) : x ∈ nonnegOrthant L ↔ 0 ≤ x :=
  Iff.rfl

/-- Bridge: MWG's `ℝ^L_+` is exactly the carrier of Kreps' `NonnegativeOrthant L`. -/
theorem range_val_nonnegativeOrthant (L : ℕ) :
    Set.range (Subtype.val : Kreps.EfficiencyAndCore.ConsumerDemand.NonnegativeOrthant L → Fin L
    → ℝ) =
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

end Kreps.EfficiencyAndCore.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of
    `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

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

namespace Kreps.EfficiencyAndCore.ConsumerChoice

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
    Kreps.EfficiencyAndCore.ConsumerDemand.PositivePrices L)
    (y : NNReal) :
    Subtype.val '' Kreps.EfficiencyAndCore.ConsumerDemand.BudgetSet p y = budgetSet p.val (y : ℝ)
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

end Kreps.EfficiencyAndCore.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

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

namespace Kreps.EfficiencyAndCore.ConsumerChoice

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

end Kreps.EfficiencyAndCore.ConsumerChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

Local prerequisite copy from Chapter 1, commit dfb548d. Only the project namespace
and imports are changed; mathematical statements and proofs are preserved.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.EfficiencyAndCore.PreferenceProperties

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

end Kreps.EfficiencyAndCore.PreferenceProperties

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean`
at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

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

namespace Kreps.EfficiencyAndCore.ClassicalDemand

open Kreps.EfficiencyAndCore.ConsumerChoice Kreps.EfficiencyAndCore.PreferenceProperties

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

end Kreps.EfficiencyAndCore.ClassicalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite averaging for strictly convex preferences

Four selected proofs copied from MWG Chapter 18 `EqualTreatment.lean`,
commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
They support Kreps Proposition 15.10 without extra monotonicity assumptions.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.ConsumerChoice Kreps.EfficiencyAndCore.ClassicalDemand
  Kreps.EfficiencyAndCore.PreferenceProperties

variable {L : ℕ}

/-- With strictly convex preferences on `ℝ^L₊` the upper contour set `{y ≥ 0 : y ≿ x}` is
convex. -/
theorem convex_upper_of_strictlyConvex {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {x : Fin L → ℝ}
    (hx : x ∈ nonnegOrthant L) : Convex ℝ {y | y ∈ nonnegOrthant L ∧ r y x} := by
  intro y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant L hy.1 hz.1 ha hb hab, ?_⟩
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · by_cases hyz : y = z
      · subst hyz
        rw [← add_smul, hab, one_smul]
        exact hy.2
      · have hb1 : b = 1 - a := by linarith
        subst hb1
        exact (hsc x hx y hy.1 z hz.1 hy.2 hz.2 hyz a ha' (by linarith)).1
    · subst hb'
      have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hy.2
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hz.2

/-- A worst element: for a rational preference, finitely many bundles have a worst one. -/
theorem exists_worst {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hr : RationalOn (nonnegOrthant L) r) (s : Finset κ) (hs : s.Nonempty)
    (f : κ → Fin L → ℝ) (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L) :
    ∃ k ∈ s, ∀ j ∈ s, r (f j) (f k) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun j hj => ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    have ha := hf j (Finset.mem_singleton_self j)
    exact (hr.1 _ ha _ ha).elim id id
  | cons a s ha hs ih =>
    have hf' : ∀ k ∈ s, f k ∈ nonnegOrthant L := fun k hk => hf k (Finset.mem_cons_of_mem hk)
    obtain ⟨k, hk, hkw⟩ := ih hf'
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfk := hf' k hk
    rcases hr.1 (f k) hfk (f a) hfa with h | h
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact (hr.1 _ hfa _ hfa).elim id id
      · exact hr.2 _ (hf' j hj) _ hfk _ hfa (hkw j hj) h
    · refine ⟨k, Finset.mem_cons_of_mem hk, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact h
      · exact hkw j hj

/-- The average of finitely many bundles each weakly preferred to `w` is weakly preferred to `w`
(strictly convex, hence convex, preferences). -/
theorem avg_pref {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {w : Fin L → ℝ}
    (hw : w ∈ nonnegOrthant L) (s : Finset κ) (hs : s.Nonempty) (f : κ → Fin L → ℝ)
    (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L ∧ r (f k) w) :
    (s.card : ℝ)⁻¹ • ∑ k ∈ s, f k ∈ nonnegOrthant L ∧
      r ((s.card : ℝ)⁻¹ • ∑ k ∈ s, f k) w := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have := (convex_upper_of_strictlyConvex hsc hw).sum_mem (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (z := f) (fun _ _ => inv_nonneg.mpr hc.le) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hf
  rwa [← Finset.smul_sum] at this

/-- **Section 18.B** (MWG, p. 656, (18.B.1)). If finitely many bundles are weakly preferred to `w`
and two of them differ, their average is strictly preferred to `w` (strict convexity). -/
theorem avg_strict {κ : Type*} {r : (Fin L → ℝ) → (Fin L → ℝ) → Prop}
    (hsc : PrefStrictlyConvex (nonnegOrthant L) r) {w : Fin L → ℝ}
    (hw : w ∈ nonnegOrthant L) (s : Finset κ) (f : κ → Fin L → ℝ)
    (hf : ∀ k ∈ s, f k ∈ nonnegOrthant L ∧ r (f k) w) {a b : κ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : f a ≠ f b) : Strict r ((s.card : ℝ)⁻¹ • ∑ k ∈ s, f k) w := by
  classical
  set c := (s.card : ℝ)⁻¹ • ∑ k ∈ s, f k with hcdef
  -- a member different from the average
  obtain ⟨k₀, hk₀, hne⟩ : ∃ k₀ ∈ s, f k₀ ≠ c := by
    by_contra hall
    push Not at hall
    exact hab ((hall a ha).trans (hall b hb).symm)
  have hab' : a ≠ b := fun h => hab (h ▸ rfl)
  set s' := s.erase k₀ with hs'
  have hs'ne : s'.Nonempty := by
    by_cases hk : k₀ = a
    · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab' (hk.symm.trans h.symm), hb⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨fun h => hk h.symm, ha⟩⟩
  have hm : (0 : ℝ) < s'.card := by exact_mod_cast hs'ne.card_pos
  have hcard : (s.card : ℝ) = s'.card + 1 := by
    have := Finset.card_erase_add_one hk₀
    rw [hs']
    exact_mod_cast this.symm
  set d := (s'.card : ℝ)⁻¹ • ∑ k ∈ s', f k with hd
  obtain ⟨hdX, hdR⟩ := avg_pref hsc hw s' hs'ne f fun k hk => hf k (Finset.mem_of_mem_erase hk)
  have hcd : c = (s.card : ℝ)⁻¹ • f k₀ + (1 - (s.card : ℝ)⁻¹) • d := by
    rw [hcdef, hd, ← Finset.add_sum_erase s f hk₀, smul_add, smul_smul, ← hs']
    congr 2
    rw [hcard]
    field_simp
    ring
  have hfd : f k₀ ≠ d := by
    intro h
    apply hne
    rw [hcd, ← h, ← add_smul, add_sub_cancel, one_smul]
  have hn2 : (1 : ℝ) < s.card := by rw [hcard]; linarith
  rw [hcd]
  exact hsc w hw (f k₀) (hf k₀ hk₀).1 d hdX (hf k₀ hk₀).2 hdR hfd _ (by positivity)
    (inv_lt_one_of_one_lt₀ hn2)

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Attributed local copy of Chapter 14 Basic in this repository.
Source snapshot SHA256: `f77509864ca03d677ffebaefac5be4452546912342b8d226e4f4eb7eb7717534`.

# Economies and Walrasian equilibrium

Kreps I, Definitions 14.2–14.3 and Proposition 14.4, pp. 329–334.
Prices are unrestricted real vectors. Market clearing and social feasibility permit disposal.
Consumption spaces are arbitrary sets; the orthant assumption is explicit where needed.
-/

namespace Kreps.EfficiencyAndCore.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The primitives of a finite private-ownership economy, pp. 329–330. -/
structure Economy (H F : Type*) [Fintype H] [Fintype F] (k : ℕ) where
  /-- Consumption spaces. -/
  consumption : H → Set (Fin k → ℝ)
  /-- Utility functions, restricted to the consumption spaces. -/
  utility : H → (Fin k → ℝ) → ℝ
  /-- Consumers' commodity endowments. -/
  endowment : H → Fin k → ℝ
  /-- Each consumer owns a bundle in her consumption space. -/
  endowment_mem : ∀ h, endowment h ∈ consumption h
  /-- Firms' production possibility sets. -/
  production : F → Set (Fin k → ℝ)
  /-- A firm has some available production plan. -/
  production_nonempty : ∀ f, (production f).Nonempty
  /-- Consumer ownership shares of firms. -/
  share : H → F → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ h f, 0 ≤ share h f
  /-- Consumers jointly own each entire firm. -/
  share_sum : ∀ f, ∑ h, share h f = 1

/-- Endogenous wealth from endowment and distributed profits, p. 331. -/
noncomputable def wealth (E : Economy H F k) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * (p ⬝ᵥ z f)

variable (E : Economy H F k) (p : Fin k → ℝ)
  (x : H → Fin k → ℝ) (z : F → Fin k → ℝ)

/-- Definition 14.2: consumer optimality, firm optimality, and market clearing with disposal. -/
structure WalrasianEquilibrium : Prop where
  /-- Consumption feasibility. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Endogenous budget constraints. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Consumers maximize utility subject to their budgets. -/
  consumer_optimal : ∀ h y, y ∈ E.consumption h →
    p ⬝ᵥ y ≤ wealth E p z h → E.utility h y ≤ E.utility h (x h)
  /-- Production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Firms maximize profit at the same prices. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Free disposal of aggregate excess supply. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Definition 14.3: an allocation is socially feasible if some production plans support it. -/
def SociallyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧
      ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Every equilibrium allocation is socially feasible. -/
theorem WalrasianEquilibrium.sociallyFeasible {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) : SociallyFeasible E x :=
  ⟨he.consumption_mem, z, he.production_mem, he.clearing⟩

/-- Endogenous wealth scales linearly with prices. -/
theorem wealth_scale (E : Economy H F k) (a : ℝ) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : wealth E (a • p) z h = a * wealth E p z h := by
  simp only [wealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Proposition 14.4(a): multiplying equilibrium prices by a positive scalar preserves it. -/
theorem proposition_14_4a {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {a : ℝ} (ha : 0 < a) :
    WalrasianEquilibrium E (a • p) x z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, he.clearing⟩
  · intro h
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale] using
      mul_le_mul_of_nonneg_left (he.budget h) ha.le
  · intro h y hy hb
    apply he.consumer_optimal h y hy
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale, mul_le_mul_iff_right₀ ha] using hb
  · intro f y hy
    simpa only [smul_dotProduct, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (he.firm_optimal f y hy) ha.le

/-- Local insatiability on a consumption space, with the ambient metric. -/
def LocallyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ y ∈ X, dist y x < ε ∧ u x < u y

/-- Global insatiability on a consumption space. -/
def GloballyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∃ y ∈ X, u x < u y

/-- Local insatiability implies global insatiability. -/
theorem LocallyInsatiableOn.globally {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) : GloballyInsatiableOn X u := by
  intro x hx
  obtain ⟨y, hy, _, hbetter⟩ := hu x hx 1 zero_lt_one
  exact ⟨y, hy, hbetter⟩

/-- Proposition 14.4(b): a locally insatiable consumer exhausts endogenous wealth.
The neighborhood argument of Proposition 3.1(d) works for arbitrary real prices. -/
theorem proposition_14_4b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    p ⬝ᵥ x h = wealth E p z h := by
  apply le_antisymm (he.budget h)
  by_contra hn
  have hslack : p ⬝ᵥ x h < wealth E p z h := lt_of_not_ge hn
  have hc : Continuous (fun y : Fin k → ℝ => p ⬝ᵥ y) := by fun_prop
  have hopen : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < wealth E p z h} :=
    isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x h) hslack
  obtain ⟨y, hy, hd, hu'⟩ := hu (x h) (he.consumption_mem h) ε hε
  exact (not_lt_of_ge (he.consumer_optimal h y hy (hb hd).le)) hu'

/-- Proposition 14.4(c): global insatiability excludes the zero price vector. -/
theorem proposition_14_4c {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h)) : p ≠ 0 := by
  intro hp
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  have hb : p ⬝ᵥ y ≤ wealth E p z h := by simp [hp, wealth]
  exact (not_lt_of_ge (he.consumer_optimal h y hy hb)) hbetter

/-- Profit maximizers earn nonnegative profits when doing nothing is feasible. -/
theorem equilibrium_profit_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f) :
    0 ≤ p ⬝ᵥ z f := by simpa using he.firm_optimal f 0 h0

/-- Nonnegative profits make a consumer's initial endowment affordable, p. 331. -/
theorem endowment_affordable {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (h0 : ∀ f, 0 ∈ E.production f) (h : H) :
    p ⬝ᵥ E.endowment h ≤ wealth E p z h := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (equilibrium_profit_nonneg he (h0 f)))

/-- Aggregate wealth is aggregate endowment value plus aggregate profit. -/
theorem aggregate_wealth (E : Economy H F k) (p : Fin k → ℝ) (z : F → Fin k → ℝ) :
    ∑ h, wealth E p z h = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  simp only [wealth, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_mul, E.share_sum, one_mul]

/-- Proposition 14.4(e), aggregate Walras' law. -/
theorem proposition_14_4e_walras {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  calc (∑ h, p ⬝ᵥ x h) = ∑ h, wealth E p z h :=
      Finset.sum_congr rfl fun h _ => proposition_14_4b he (hu h)
    _ = _ := aggregate_wealth E p z

end Kreps.EfficiencyAndCore.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Welfare and supporting prices

Kreps I, Assumption 15.1, Proposition 15.2 and equations (15.1)–(15.2), pp. 359–362.
The economy, endogenous wealth and equilibrium definitions are the local Chapter 14 copies.
Prices may have zero coordinates. Feasibility uses the book's free-disposal inequality.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Assumption 15.1 together with the orthant consumption convention. -/
def Standing (E : Economy H F k) : Prop :=
  (∀ h, E.consumption h = ConsumerChoice.nonnegOrthant k) ∧
    (∀ h, ContinuousOn (E.utility h) (E.consumption h)) ∧
      ∀ f, IsClosed (E.production f)

/-- A strict Pareto improvement: everyone weakly gains and someone strictly gains. -/
def ParetoDominates (E : Economy H F k) (y x : H → Fin k → ℝ) : Prop :=
  (∀ h, E.utility h (x h) ≤ E.utility h (y h)) ∧
    ∃ h, E.utility h (x h) < E.utility h (y h)

/-- Pareto efficiency within the socially feasible allocations, p. 360. -/
def ParetoEfficient (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ y, SociallyFeasible E y → ¬ ParetoDominates E y x

/-- The aggregate production-feasibility set permits negative coordinates, p. 359. -/
def AggregateFeasible (E : Economy H F k) : Set (Fin k → ℝ) :=
  {y | ∃ z : F → Fin k → ℝ, (∀ f, z f ∈ E.production f) ∧
    ∀ i, y i ≤ (∑ h, E.endowment h i) + ∑ f, z f i}

/-- The aggregate bundle of a feasible consumption allocation is technologically feasible. -/
theorem sociallyFeasible_sum {E : Economy H F k} {x} (hx : SociallyFeasible E x) :
    (∑ h, x h) ∈ AggregateFeasible E := by
  obtain ⟨_, z, hz, hc⟩ := hx
  exact ⟨z, hz, by simpa using hc⟩

/-- Local insatiability supplies a better bundle without crossing a strict budget bound. -/
theorem better_cheaper {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hu : LocallyInsatiableOn X u) {p x : Fin k → ℝ} {w : ℝ}
    (hx : x ∈ X) (hw : p ⬝ᵥ x < w) :
    ∃ y ∈ X, p ⬝ᵥ y < w ∧ u x < u y := by
  have ho : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < w} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hw
  obtain ⟨y, hy, hd, hu'⟩ := hu x hx ε hε
  exact ⟨y, hy, hb hd, hu'⟩

/-- A weakly preferred bundle cannot cost less than equilibrium wealth, p. 361. -/
theorem weakly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) ≤ E.utility h y) :
    wealth E p z h ≤ p ⬝ᵥ y := by
  by_contra hn
  obtain ⟨y', hy', hb, hs⟩ := better_cheaper hu hy (lt_of_not_ge hn)
  exact (not_lt_of_ge (he.consumer_optimal h y' hy' hb.le)) (hbetter.trans_lt hs)

/-- A strictly preferred bundle costs strictly more than equilibrium wealth, p. 361. -/
theorem strictly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) < E.utility h y) :
    wealth E p z h < p ⬝ᵥ y := by
  by_contra hn
  exact (not_lt_of_ge (he.consumer_optimal h y hy (le_of_not_gt hn))) hbetter

/-- Nonnegative prices preserve the coordinatewise feasibility order. -/
theorem dot_mono {p a b : Fin k → ℝ} (hp : 0 ≤ p) (hab : a ≤ b) :
    p ⬝ᵥ a ≤ p ⬝ᵥ b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hp i)

/-- **Equation (15.1):** aggregate feasible goods cannot exceed aggregate equilibrium wealth. -/
theorem equation_15_1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p) {y : Fin k → ℝ}
    (hy : y ∈ AggregateFeasible E) : p ⬝ᵥ y ≤ ∑ h, wealth E p z h := by
  obtain ⟨z', hz', hc⟩ := hy
  have hbound : y ≤ (∑ h, E.endowment h) + ∑ f, z' f := by
    intro i
    simpa using hc i
  calc p ⬝ᵥ y ≤ p ⬝ᵥ ((∑ h, E.endowment h) + ∑ f, z' f) := dot_mono hp hbound
    _ = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z' f := by
      rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
    _ ≤ (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f :=
      add_le_add le_rfl (Finset.sum_le_sum fun f _ => he.firm_optimal f _ (hz' f))
    _ = _ := (aggregate_wealth E p z).symm

/-- **Equation (15.2):** any Pareto-improving allocation costs more than total wealth. -/
theorem equation_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {y}
    (hy : ∀ h, y h ∈ E.consumption h) (hd : ParetoDominates E y x) :
    (∑ h, wealth E p z h) < p ⬝ᵥ (∑ h, y h) := by
  rw [dotProduct_sum]
  obtain ⟨hw, h, hh⟩ := hd
  exact Finset.sum_lt_sum (fun h _ => weakly_preferred_cost he (hu h) (hy h) (hw h))
    ⟨h, Finset.mem_univ h, strictly_preferred_cost he (hy h) hh⟩

/-- **Proposition 15.2:** every nonnegative-price equilibrium with locally insatiable
consumers is Pareto efficient. No convexity or strict positivity of prices is needed. -/
theorem proposition_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ParetoEfficient E x := by
  refine ⟨he.sociallyFeasible, fun y hy hd => ?_⟩
  exact (not_lt_of_ge (equation_15_1 he hp (sociallyFeasible_sum hy)))
    (equation_15_2 he hu hy.1 hd)

/-- The Euclidean local-insatiability definition used in demand theory implies the
ambient-metric definition used by Chapter 14. -/
theorem locallyInsatiable_of_demand {X : Set (Fin k → ℝ)} {u}
    (hu : ClassicalDemand.LocallyNonsatiated X (ClassicalDemand.utilityPref u)) :
    LocallyInsatiableOn X u := by
  intro x hx ε hε
  obtain ⟨y, hy, hd, hs⟩ := hu x hx (ε / 2) (half_pos hε)
  refine ⟨y, hy, (ClassicalDemand.dist_le_euclidDist y x).trans_lt ?_, ?_⟩
  · exact hd.trans_lt (half_lt_self hε)
  · exact lt_of_not_ge hs.2

/-- The reverse bridge; the equivalent finite-dimensional norms preserve local insatiability. -/
theorem demand_locallyNonsatiated {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) :
    ClassicalDemand.LocallyNonsatiated X (ClassicalDemand.utilityPref u) := by
  intro x hx ε hε
  have hd : 0 < Real.sqrt k + 1 := by positivity
  obtain ⟨y, hy, hdist, hbetter⟩ := hu x hx (ε / (Real.sqrt k + 1)) (div_pos hε hd)
  refine ⟨y, hy, ?_, hbetter.le, not_le_of_gt hbetter⟩
  have hmul := (lt_div_iff₀ hd).mp hdist
  have he := ClassicalDemand.euclidDist_le_sqrt_mul_dist y x
  nlinarith [dist_nonneg (x := y) (y := x)]

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quasi-equilibrium and budget balance

Kreps I, Definition 15.3 and Propositions 15.4–15.5, pp. 362–364.
The nonzero-price requirement is explicit. Proposition 15.4's printed forward implication
needs this qualification; `zeroPrice_counterexample` exhibits the omitted case.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators Topology
open Filter

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

variable (E : Economy H F k) (p : Fin k → ℝ) (x : H → Fin k → ℝ)
  (z : F → Fin k → ℝ)

/-- **Definition 15.3:** a nonzero supporting price with budget feasibility and weak
exclusion of strictly preferred bundles. -/
structure QuasiEquilibrium : Prop where
  /-- A supporting hyperplane must be nontrivial. -/
  price_ne_zero : p ≠ 0
  /-- Each consumption bundle lies in its consumption set. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Condition (a), production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Condition (a), profit maximization. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Condition (b), consumer budgets. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Condition (c), strictly better bundles cost at least wealth. -/
  support : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
    wealth E p z h ≤ p ⬝ᵥ y
  /-- Condition (d), market clearing with disposal. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

variable {E p x z}

/-- **Proposition 15.4, forward direction (corrected):** nonzero equilibrium prices
give quasi-equilibrium. See the zero-price counterexample below. -/
theorem proposition_15_4_forward {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F →
    Fin k → ℝ}
    (he : WalrasianEquilibrium E p x z) (hp : p ≠ 0) : QuasiEquilibrium E p x z :=
  ⟨hp, he.consumption_mem, he.production_mem, he.firm_optimal, he.budget,
    fun _ _ hy hb => (strictly_preferred_cost he hy hb).le, he.clearing⟩

/-- Local insatiability of one consumer supplies the omitted nonzero-price hypothesis. -/
theorem proposition_15_4_forward_of_insatiable {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k
    → ℝ} {z : F → Fin k → ℝ}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    QuasiEquilibrium E p x z :=
  proposition_15_4_forward he (proposition_14_4c he hu.globally)

/-- Continuity preserves a strict utility improvement after a small proportional shrink.
Adapted from MWG `exp_exists_scale_down`, commit `1d3b13b`, Chapter 3 `ExpBasic.lean`. -/
theorem scale_down_improvement {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ConsumerChoice.nonnegOrthant k)) {y : Fin k → ℝ}
    (hy : y ∈ ConsumerChoice.nonnegOrthant k) {t : ℝ} (ht : t < u y) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ t < u (a • y) := by
  have hpath : Tendsto (fun a : ℝ => a • y) (𝓝[<] 1)
      (𝓝[ConsumerChoice.nonnegOrthant k] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hlim : Tendsto (fun a : ℝ => a • y) (𝓝 1) (𝓝 ((1 : ℝ) • y)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha i
      exact mul_nonneg ha.1.le (hy i)
  have hlim := ((hu y hy).tendsto.comp hpath).eventually (lt_mem_nhds ht)
  have hI : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨a, ha, hlt⟩ := (hI.and hlim).exists
  exact ⟨a, ha.1, ha.2, hlt⟩

/-- **Proposition 15.4, individual converse:** positive wealth makes the supporting
inequality strict, using continuity and the orthant domain. -/
theorem proposition_15_4_individual {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z :
    F → Fin k → ℝ}
    (he : QuasiEquilibrium E p x z) {h : H}
    (hX : E.consumption h = ConsumerChoice.nonnegOrthant k)
    (hu : ContinuousOn (E.utility h) (E.consumption h))
    (hw : 0 < wealth E p z h) {y : Fin k → ℝ} (hy : y ∈ E.consumption h)
    (hbetter : E.utility h (x h) < E.utility h y) : wealth E p z h < p ⬝ᵥ y := by
  have hge := he.support h y hy hbetter
  by_contra hn
  have heq : p ⬝ᵥ y = wealth E p z h := le_antisymm (le_of_not_gt hn) hge
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX ▸ hu) (hX ▸ hy) hbetter
  have hmem : a • y ∈ E.consumption h := by
    rw [hX]
    exact fun i => mul_nonneg ha0.le ((hX ▸ hy) i)
  have hs := he.support h (a • y) hmem hau
  rw [dotProduct_smul, smul_eq_mul, heq] at hs
  nlinarith

/-- **Proposition 15.4, converse:** positive consumer wealth turns quasi-equilibrium
into equilibrium under the chapter's continuous-utility orthant assumptions. -/
theorem proposition_15_4_converse {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F
    → Fin k → ℝ}
    (he : QuasiEquilibrium E p x z)
    (hX : ∀ h, E.consumption h = ConsumerChoice.nonnegOrthant k)
    (hu : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hw : ∀ h, 0 < wealth E p z h) : WalrasianEquilibrium E p x z := by
  refine ⟨he.consumption_mem, he.budget, ?_, he.production_mem,
    he.firm_optimal, he.clearing⟩
  intro h y hy hb
  by_contra hn
  exact (not_lt_of_ge hb)
    (proposition_15_4_individual he (hX h) (hu h) (hw h) hy (lt_of_not_ge hn))

/-- **Proposition 15.5(a):** support alone forces expenditure to cover wealth. -/
theorem proposition_15_5a {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) : ∀ h, wealth E p z h ≤ p ⬝ᵥ x h := by
  intro h
  by_contra hn
  obtain ⟨y, hy, hb, hi⟩ := better_cheaper (hu h) (hx h) (lt_of_not_ge hn)
  exact (not_lt_of_ge (hs h y hy hi)) hb

/-- The aggregate inequality in Proposition 15.5(a). -/
theorem proposition_15_5a_aggregate {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z :
    F → Fin k → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) :
    (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f ≤ ∑ h, p ⬝ᵥ x h := by
  rw [← aggregate_wealth E p z]
  exact Finset.sum_le_sum fun h _ => proposition_15_5a hx hu hs h

/-- A finite collection of nonnegative budget gaps summing to at most zero vanishes. -/
theorem budgets_of_aggregate {a b : H → ℝ} (h : ∀ h, a h ≤ b h)
    (hs : ∑ h, b h ≤ ∑ h, a h) : ∀ h, b h ≤ a h := by
  intro j
  by_contra hn
  have hlt : ∑ h, a h < ∑ h, b h := Finset.sum_lt_sum (fun j _ => h j)
    ⟨j, Finset.mem_univ j, lt_of_not_ge hn⟩
  exact (not_lt_of_ge hs) hlt

/-- **Proposition 15.5(b):** nonnegative prices and physical feasibility recover budgets. -/
theorem proposition_15_5b {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) (hp : 0 ≤ p)
    (hc : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i) :
    ∀ h, p ⬝ᵥ x h ≤ wealth E p z h := by
  apply budgets_of_aggregate (proposition_15_5a hx hu hs)
  rw [aggregate_wealth, ← dotProduct_sum, ← dotProduct_sum,
    ← dotProduct_sum, ← dotProduct_add]
  exact dot_mono hp (by intro i; simpa using hc i)

/-- **Proposition 15.5(c):** exact market clearing recovers budgets for arbitrary prices. -/
theorem proposition_15_5c {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y)
    (hc : (∑ h, x h) = (∑ h, E.endowment h) + ∑ f, z f) :
    ∀ h, p ⬝ᵥ x h ≤ wealth E p z h := by
  apply budgets_of_aggregate (proposition_15_5a hx hu hs)
  rw [aggregate_wealth, ← dotProduct_sum, hc, dotProduct_add,
    dotProduct_sum, dotProduct_sum]

/-- A constant-utility exchange economy satisfying Assumption 15.1. -/
def satiatedEconomy : Economy Unit Empty 1 where
  consumption := fun _ => ConsumerChoice.nonnegOrthant 1
  utility := fun _ _ => 0
  endowment := fun _ => 0
  endowment_mem := fun _ _ => le_rfl
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The zero-price counterexample obeys all standing continuity and closedness assumptions. -/
theorem satiatedEconomy_standing : Standing satiatedEconomy :=
  ⟨fun _ => rfl, fun _ => continuousOn_const, fun f => nomatch f⟩

/-- **Correction to Proposition 15.4:** the source permits zero-price equilibria, while
Definition 15.3 excludes them. Constant continuous utilities witness the missing hypothesis. -/
theorem zeroPrice_counterexample :
    WalrasianEquilibrium satiatedEconomy 0 (fun _ => 0) Empty.elim ∧
      ¬ QuasiEquilibrium satiatedEconomy 0 (fun _ => 0) Empty.elim := by
  refine ⟨?_, fun h => h.price_ne_zero rfl⟩
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    exact fun _ => le_rfl
  · intro h
    simp [wealth, satiatedEconomy]
  · intro h y hy hb
    exact le_rfl
  · intro i
    simp [satiatedEconomy]

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Coalitions, the core and production rights

Kreps I, Definition 15.7 and Propositions 15.8–15.9, pp. 367–370.
Blocking requires weak improvement for every coalition member and strict improvement for one.
The five production-rights rules of pp. 369–370 are kept distinct.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- A coalition's aggregate fraction of each firm's shares. -/
noncomputable def coalitionShare (E : Economy H F k) (S : Finset H) (f : F) : ℝ :=
  ∑ h ∈ S, E.share h f

/-- Feasibility for a coalition endowed with a scaled copy of each firm's technology. -/
def CoalitionFeasible (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (S : Finset H) (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧ ∀ i,
      (∑ h ∈ S, y h i) ≤ (∑ h ∈ S, E.endowment h i) + ∑ f, capacity S f * z f i

/-- A nonempty coalition blocks an allocation when it can weakly improve everyone's
utility and strictly improve at least one member's utility. -/
def Blocks (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (S : Finset H) (x : H → Fin k → ℝ) : Prop :=
  S.Nonempty ∧ ∃ y, CoalitionFeasible E capacity S y ∧
    (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) ∧
      ∃ h ∈ S, E.utility h (x h) < E.utility h (y h)

/-- The core relative to the specified coalition production rights. -/
def InCore (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ S, ¬ Blocks E capacity S x

/-- **Definition 15.7(a):** coalition feasibility in a pure-exchange economy. -/
def ExchangeCoalitionFeasible (E : Economy H Empty k) (S : Finset H)
    (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧
    ∀ i, (∑ h ∈ S, y h i) ≤ ∑ h ∈ S, E.endowment h i

/-- With no firms, the general coalition feasibility definition is exactly Definition 15.7(a). -/
theorem exchangeCoalitionFeasible_iff (E : Economy H Empty k) (S : Finset H) (y) :
    CoalitionFeasible E (fun _ => Empty.elim) S y ↔ ExchangeCoalitionFeasible E S y := by
  constructor
  · rintro ⟨hy, z, hz, hc⟩
    exact ⟨hy, by simpa using hc⟩
  · rintro ⟨hy, hc⟩
    exact ⟨hy, Empty.elim, (fun f => nomatch f), by simpa using hc⟩

/-- **Definition 15.7(b):** the pure-exchange core. -/
def ExchangeCore (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  InCore E (fun _ => Empty.elim) x

/-- The book's contrapositive definition of the exchange core equals absence of blocking. -/
theorem definition_15_7 (E : Economy H Empty k) (x) :
    ExchangeCore E x ↔ SociallyFeasible E x ∧
      ∀ S : Finset H, S.Nonempty → ∀ y, ExchangeCoalitionFeasible E S y →
        (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) →
          ∀ h ∈ S, E.utility h (y h) ≤ E.utility h (x h) := by
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun S hS y hy hw h hh => ?_⟩
    by_contra hb
    exact hn S ⟨hS, y, (exchangeCoalitionFeasible_iff E S y).mpr hy,
      hw, h, hh, lt_of_not_ge hb⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun S hb => ?_⟩
    obtain ⟨hS, y, hy, hw, h, hh, hb⟩ := hb
    exact (not_lt_of_ge (hn S hS y ((exchangeCoalitionFeasible_iff E S y).mp hy)
      hw h hh)) hb

/-- Aggregate wealth of a coalition, including its shares of equilibrium profits. -/
theorem coalition_wealth (E : Economy H F k) (S : Finset H) (p : Fin k → ℝ) (z) :
    (∑ h ∈ S, wealth E p z h) = (∑ h ∈ S, p ⬝ᵥ E.endowment h) +
      ∑ f, coalitionShare E S f * (p ⬝ᵥ z f) := by
  simp only [wealth, Finset.sum_add_distrib, coalitionShare]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => (Finset.sum_mul ..).symm

/-- Value bound for coalition production plans whenever scaled profits do not exceed
the coalition's ownership income. -/
theorem coalition_value_bound {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    {capacity : Finset H → F → ℝ} {S : Finset H} {y}
    (hy : CoalitionFeasible E capacity S y)
    (hc : ∀ f, 0 ≤ capacity S f)
    (hprofit : ∀ f, capacity S f * (p ⬝ᵥ z f) ≤
      coalitionShare E S f * (p ⬝ᵥ z f)) :
    (∑ h ∈ S, p ⬝ᵥ y h) ≤ ∑ h ∈ S, wealth E p z h := by
  obtain ⟨_, z', hz', hphysical⟩ := hy
  have hb : (∑ h ∈ S, y h) ≤ (∑ h ∈ S, E.endowment h) +
      ∑ f, capacity S f • z' f := by
    intro i
    simpa using hphysical i
  have hv := dot_mono hp hb
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hv
  rw [coalition_wealth]
  refine hv.trans (add_le_add le_rfl (Finset.sum_le_sum fun f _ => ?_))
  exact (mul_le_mul_of_nonneg_left (he.firm_optimal f _ (hz' f)) (hc f)).trans (hprofit f)

/-- The common separating-value proof of core membership, pp. 368–370. -/
theorem equilibrium_inCore {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {capacity : Finset H → F → ℝ} (hc : ∀ S f, 0 ≤ capacity S f)
    (hprofit : ∀ S f, capacity S f * (p ⬝ᵥ z f) ≤
      coalitionShare E S f * (p ⬝ᵥ z f)) : InCore E capacity x := by
  refine ⟨he.sociallyFeasible, fun S hb => ?_⟩
  obtain ⟨_, y, hy, hw, h, hh, hs⟩ := hb
  have hlt : (∑ h ∈ S, wealth E p z h) < ∑ h ∈ S, p ⬝ᵥ y h :=
    Finset.sum_lt_sum (fun h hh => weakly_preferred_cost he (hu h) (hy.1 h hh) (hw h hh))
      ⟨h, hh, strictly_preferred_cost he (hy.1 h hh) hs⟩
  exact (not_lt_of_ge (coalition_value_bound he hp hy (hc S) (hprofit S))) hlt

/-- **Proposition 15.8 / Problem 15.5:** a nonnegative-price exchange equilibrium with
locally insatiable consumers belongs to the core defined by weak blocking. -/
theorem proposition_15_8 {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) : ExchangeCore E x :=
  equilibrium_inCore he hp hu (fun _ f => nomatch f) (fun _ f => nomatch f)

/-- Core membership implies Pareto efficiency through the coalition of the whole. -/
theorem exchangeCore_pareto {E : Economy H Empty k} {x} (hx : ExchangeCore E x) :
    ParetoEfficient E x := by
  classical
  refine ⟨hx.1, fun y hy hd => ?_⟩
  obtain ⟨hw, h, hh⟩ := hd
  obtain ⟨hmem, z, hz, hc⟩ := hy
  apply hx.2 Finset.univ
  refine ⟨⟨h, Finset.mem_univ h⟩, y, ?_, ?_, h, Finset.mem_univ h, hh⟩
  · exact ⟨fun h _ => hmem h, z, hz, by simpa using hc⟩
  · exact fun h _ => hw h

/-- Individual rationality is forced by singleton coalitions. -/
theorem exchangeCore_individuallyRational {E : Economy H Empty k} {x}
    (hx : ExchangeCore E x) (h : H) : E.utility h (E.endowment h) ≤ E.utility h (x h) := by
  classical
  by_contra hn
  have hs : E.utility h (x h) < E.utility h (E.endowment h) := lt_of_not_ge hn
  apply hx.2 {h}
  refine ⟨Finset.singleton_nonempty h, E.endowment, ?_, ?_, h, by simp, hs⟩
  · exact ⟨fun j _ => E.endowment_mem j, Empty.elim, (fun f => nomatch f), by simp⟩
  · intro j hj
    have hjh := Finset.mem_singleton.mp hj
    subst j
    exact hs.le

/-- Rule 1, p. 369: only the grand coalition can use production. -/
noncomputable def ruleOne : Finset H → F → ℝ := by
  classical
  exact fun S _ => if S = Finset.univ then 1 else 0

/-- Rule 2, p. 369: every coalition has access to every firm's full technology. -/
def ruleTwo : Finset H → F → ℝ := fun _ _ => 1

/-- Rule 3, p. 369: a coalition can use a firm only if it owns all shares. -/
noncomputable def ruleThree (E : Economy H F k) : Finset H → F → ℝ := fun S f =>
  if coalitionShare E S f = 1 then 1 else 0

/-- Rule 4, p. 369: a strict majority of shares gives control of the whole firm. -/
noncomputable def ruleFour (E : Economy H F k) : Finset H → F → ℝ := fun S f =>
  if 1 / 2 < coalitionShare E S f then 1 else 0

/-- Rule 5, p. 369: a coalition uses each technology scaled by its shareholding. -/
noncomputable def ruleFive (E : Economy H F k) : Finset H → F → ℝ := coalitionShare E

/-- Coalition shares are nonnegative. -/
theorem coalitionShare_nonneg (E : Economy H F k) (S : Finset H) (f : F) :
    0 ≤ coalitionShare E S f := Finset.sum_nonneg fun h _ => E.share_nonneg h f

/-- The grand coalition owns each entire firm. -/
theorem coalitionShare_univ (E : Economy H F k) (f : F) :
    coalitionShare E Finset.univ f = 1 := E.share_sum f

/-- **Proposition 15.9(a), rule 1:** profit income cannot decrease coalition purchasing power. -/
theorem proposition_15_9a_one {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) : InCore E ruleOne x := by
  apply equilibrium_inCore he hp hu
  · intro S f
    unfold ruleOne
    split_ifs <;> norm_num
  · intro S f
    unfold ruleOne
    split_ifs with hS
    · simp [hS, coalitionShare_univ]
    · simpa using mul_nonneg (coalitionShare_nonneg E S f) (equilibrium_profit_nonneg he (h0 f))

/-- **Proposition 15.9(a), rule 3:** full ownership permits exactly the profits already owned. -/
theorem proposition_15_9a_three {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) : InCore E (ruleThree E) x := by
  apply equilibrium_inCore he hp hu
  · intro S f
    unfold ruleThree
    split_ifs <;> norm_num
  · intro S f
    unfold ruleThree
    split_ifs with hS
    · simp [hS]
    · simpa using mul_nonneg (coalitionShare_nonneg E S f) (equilibrium_profit_nonneg he (h0 f))

/-- **Proposition 15.9(a), rule 5:** proportional production rights preserve core membership. -/
theorem proposition_15_9a_five {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    InCore E (ruleFive E) x :=
  equilibrium_inCore he hp hu (coalitionShare_nonneg E) (fun _ _ => le_rfl)

/-- Profit maximizers under constant returns and an available zero plan earn zero profit. -/
theorem crs_profit_zero {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f)
    (hcrs : ∀ y ∈ E.production f, ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hn := equilibrium_profit_nonneg he h0
  have htwo := he.firm_optimal f (2 • z f)
    (hcrs (z f) (he.production_mem f) 2 (by norm_num))
  rw [dotProduct_smul, smul_eq_mul] at htwo
  linarith

/-- **Proposition 15.9(b):** under constant returns, every nonnegative capacity rule
preserves core membership; in particular this covers all five printed rules. -/
theorem proposition_15_9b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f)
    (hcrs : ∀ f y, y ∈ E.production f → ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f)
    (capacity : Finset H → F → ℝ) (hc : ∀ S f, 0 ≤ capacity S f) :
    InCore E capacity x := by
  apply equilibrium_inCore he hp hu hc
  intro S f
  simp [crs_profit_zero he (h0 f) (hcrs f)]

/-- **Proposition 15.9(b), all five printed rules:** constant returns permits every rule
without an additional production-rights hypothesis. -/
theorem proposition_15_9b_all {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f)
    (hcrs : ∀ f y, y ∈ E.production f → ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f) :
    InCore E ruleOne x ∧ InCore E ruleTwo x ∧ InCore E (ruleThree E) x ∧
      InCore E (ruleFour E) x ∧ InCore E (ruleFive E) x := by
  refine ⟨proposition_15_9a_one he hp hu h0, ?_, proposition_15_9a_three he hp hu h0,
    ?_, proposition_15_9a_five he hp hu⟩
  · exact proposition_15_9b he hp hu h0 hcrs ruleTwo (fun _ _ => zero_le_one)
  · apply proposition_15_9b he hp hu h0 hcrs (ruleFour E)
    intro S f
    unfold ruleFour
    split_ifs <;> norm_num

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Replica economies and equal treatment

Kreps I, Proposition 15.10, pp. 371–372, and Problems 15.8–15.9, pp. 384–385.
The proof uses the coalition of worst-treated members and averages across each type.
Strict convexity suffices: continuity, monotonicity and local insatiability are not assumed.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand Kreps.EfficiencyAndCore.PreferenceProperties
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- The `N`-replica pure-exchange economy, with identical primitives for each type. -/
def replica (E : Economy H Empty k) (N : ℕ) : Economy (H × Fin N) Empty k where
  consumption := fun i => E.consumption i.1
  utility := fun i => E.utility i.1
  endowment := fun i => E.endowment i.1
  endowment_mem := fun i => E.endowment_mem i.1
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Equal treatment requires identical bundles for every copy of a consumer type. -/
def EqualTreatment {N : ℕ} (x : H × Fin N → Fin k → ℝ) : Prop :=
  ∀ h m n, x (h, m) = x (h, n)

/-- The allocation assigning the original type bundle to every replica. -/
def typeAllocation (x : H → Fin k → ℝ) (N : ℕ) : H × Fin N → Fin k → ℝ :=
  fun i => x i.1

omit [Fintype H] in
/-- Type allocations have the equal-treatment property by construction. -/
theorem typeAllocation_equalTreatment (x : H → Fin k → ℝ) (N : ℕ) :
    EqualTreatment (typeAllocation x N) := fun _ _ _ => rfl

/-- **Proposition 15.10:** every core allocation in a replica economy has equal treatment
when each type has strictly convex preferences on the orthant. -/
theorem proposition_15_10 (E : Economy H Empty k)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    {N : ℕ} {x : H × Fin N → Fin k → ℝ} (hx : ExchangeCore (replica E N) x) :
    EqualTreatment x := by
  classical
  intro h₀ m n
  by_contra hne
  have hxX : ∀ i, x i ∈ nonnegOrthant k := fun i => hX i.1 ▸ hx.1.1 i
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos m)
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨m, Finset.mem_univ m⟩
  have hcardN : ((Finset.univ : Finset (Fin N)).card : ℝ) = N := by simp
  have hworst : ∀ h, ∃ w : Fin N, ∀ j, E.utility h (x (h, w)) ≤ E.utility h (x (h, j)) := by
    intro h
    obtain ⟨w, _, hw⟩ := exists_worst ((representsOn_utilityPref (nonnegOrthant k) (E.utility
    h)).rationalOn)
      Finset.univ huniv (fun j => x (h, j)) (fun j _ => hxX (h, j))
    exact ⟨w, fun j => hw j (Finset.mem_univ j)⟩
  choose w hw using hworst
  let xhat : H → Fin k → ℝ := fun h => (N : ℝ)⁻¹ • ∑ j, x (h, j)
  have hweak : ∀ h, xhat h ∈ nonnegOrthant k ∧
      E.utility h (x (h, w h)) ≤ E.utility h (xhat h) := by
    intro h
    have hh := avg_pref (hsc h) (hxX (h, w h)) Finset.univ huniv (fun j => x (h, j))
      (fun j _ => ⟨hxX (h, j), hw h j⟩)
    simpa only [hcardN, xhat, utilityPref] using hh
  have hstrict : E.utility h₀ (x (h₀, w h₀)) < E.utility h₀ (xhat h₀) := by
    have hh := avg_strict (hsc h₀) (hxX (h₀, w h₀)) Finset.univ (fun j => x (h₀, j))
      (fun j _ => ⟨hxX (h₀, j), hw h₀ j⟩) (Finset.mem_univ m) (Finset.mem_univ n) hne
    exact lt_of_not_ge (by simpa only [hcardN, xhat, utilityPref] using hh.2)
  let e : H ↪ H × Fin N := ⟨fun h => (h, w h), fun a b hab => (Prod.ext_iff.mp hab).1⟩
  let S : Finset (H × Fin N) := Finset.univ.map e
  have hmem : ∀ h, (h, w h) ∈ S := fun h => Finset.mem_map_of_mem e (Finset.mem_univ h)
  have hS : ∀ i ∈ S, i = (i.1, w i.1) := by
    intro i hi
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hi
    rfl
  apply hx.2 S
  refine ⟨⟨(h₀, w h₀), hmem h₀⟩, (fun i => xhat i.1), ?_, ?_,
    (h₀, w h₀), hmem h₀, hstrict⟩
  · refine ⟨fun i _ => (hX i.1).symm ▸ (hweak i.1).1, Empty.elim,
      (fun f => nomatch f), fun i => ?_⟩
    simp only [S, Finset.sum_map, e, replica, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change (∑ h, xhat h i) ≤ ∑ h, E.endowment h i
    obtain ⟨z, _, hc⟩ := hx.1.2
    have htot : (∑ h, ∑ j, x (h, j) i) ≤ (N : ℝ) * ∑ h, E.endowment h i := by
      have hh := hc i
      simpa only [Fintype.sum_prod_type, replica, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] using hh
    have hb := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN.le)
    simpa only [xhat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum,
      ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] using hb
  · intro i hi
    rw [hS i hi]
    exact (hweak i.1).2

/-- **Problem 15.8:** strict convexity gives identical choices for identical consumers
at the same budget; the proof uses only their common budget and utility function. -/
theorem identical_budget_unique {u : (Fin k → ℝ) → ℝ}
    (hsc : PrefStrictlyConvex (nonnegOrthant k) (utilityPref u))
    {p a b : Fin k → ℝ} {w : ℝ} (ha : a ∈ nonnegOrthant k) (hb : b ∈ nonnegOrthant k)
    (hba : p ⬝ᵥ a ≤ w) (hbb : p ⬝ᵥ b ≤ w)
    (hoptA : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ w → u y ≤ u a)
    (hoptB : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ w → u y ≤ u b) : a = b := by
  by_contra hn
  have hmid := hsc a ha a ha b hb le_rfl (hoptB a ha hba) hn (1 / 2)
    (by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ∈ nonnegOrthant k :=
    convex_nonnegOrthant k ha hb (by norm_num) (by norm_num) (by norm_num)
  have hmBudget : p ⬝ᵥ ((1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b) ≤ w := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  exact hmid.2 (hoptA _ hm hmBudget)

/-- **Problem 15.8, replica form:** a Walrasian equilibrium has equal treatment without
invoking the core, local insatiability, or any other type's behavior. -/
theorem problem_15_8 (E : Economy H Empty k)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    {N : ℕ} {p x z} (he : WalrasianEquilibrium (replica E N) p x z) : EqualTreatment x := by
  intro h m n
  apply identical_budget_unique (hsc h)
    (hX h ▸ he.consumption_mem (h, m)) (hX h ▸ he.consumption_mem (h, n))
    (he.budget (h, m))
  · simpa only [wealth, replica] using he.budget (h, n)
  · intro y hy hb
    exact he.consumer_optimal (h, m) y ((hX h).symm ▸ hy) hb
  · intro y hy hb
    exact he.consumer_optimal (h, n) y ((hX h).symm ▸ hy) hb

/-- **Problem 15.9:** a nondecreasing strictly quasiconcave utility is strictly increasing
in the product order on the nonnegative orthant. -/
theorem problem_15_9 {u : (Fin k → ℝ) → ℝ}
    (hsc : PrefStrictlyConvex (nonnegOrthant k) (utilityPref u))
    (hm : MonotoneOn u (nonnegOrthant k)) {a b : Fin k → ℝ}
    (ha : a ∈ nonnegOrthant k) (hb : b ∈ nonnegOrthant k) (hab : a ≤ b) (hne : a ≠ b) :
    u a < u b := by
  have hs := hsc a ha a ha b hb le_rfl (hm ha hb hab) hne (1 / 2)
    (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ∈ nonnegOrthant k :=
    convex_nonnegOrthant k ha hb (by norm_num) (by norm_num) (by norm_num)
  have hle : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ≤ b := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hab i]
  exact (lt_of_not_ge hs.2).trans_le (hm hmid hb hle)

/-- Replicating an exchange equilibrium preserves prices and each type's consumption,
as asserted on p. 372. -/
theorem replica_equilibrium {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (N : ℕ) :
    WalrasianEquilibrium (replica E N) p (typeAllocation x N) Empty.elim := by
  refine ⟨fun i => he.consumption_mem i.1, ?_, ?_,
    (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro i
    simpa [wealth, replica, typeAllocation] using he.budget i.1
  · intro i y hy hb
    apply he.consumer_optimal i.1 y hy
    simpa [wealth, replica] using hb
  · intro i
    have hc := he.clearing i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    simpa only [Fintype.sum_prod_type, typeAllocation, replica, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hm

/-- A nonnegative-price equilibrium remains in every replica core under local
insatiability, p. 372. -/
theorem equilibrium_in_all_replica_cores {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (N : ℕ) :
    ExchangeCore (replica E N) (typeAllocation x N) :=
  proposition_15_8 (replica_equilibrium he N) hp (fun i => hu i.1)

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite-dimensional weak separation

Selected prerequisite proofs from MWG Chapter 3 `AppendixMG.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. These separation statements retain
nonempty-set and positive-dimension hypotheses and produce a nonzero normal vector.
-/

namespace Kreps.EfficiencyAndCore.SeparationSupport

variable {N : ℕ}

/-- Coordinate expansion of a continuous linear functional. -/
theorem duality_exists_dot_of_clm (f : (Fin N → ℝ) →L[ℝ] ℝ) :
    ∃ p : Fin N → ℝ, ∀ x, f x = p ⬝ᵥ x := by
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin N → ℝ) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- A nonzero vector of `ℝ^N` for `N ≥ 1`. -/
theorem appendixMG_exists_ne_zero_vec (hN : 0 < N) : ∃ p : Fin N → ℝ, p ≠ 0 :=
  ⟨Pi.single ⟨0, hN⟩ 1, fun h => by simpa using congrFun h ⟨0, hN⟩⟩

/-- **Theorem M.G.3 (supporting hyperplane theorem)** (MWG, p. 949), for `N ≥ 1`: if `B` is
convex and `x ∉ Int B`, there is `p ≠ 0` with `p·x ≥ p·y` for every `y ∈ B`. -/
theorem theorem_M_G_3 (hN : 0 < N) {B : Set (Fin N → ℝ)} (hB : Convex ℝ B) {x : Fin N → ℝ}
    (hx : x ∉ interior B) : ∃ p : Fin N → ℝ, p ≠ 0 ∧ ∀ y ∈ B, p ⬝ᵥ y ≤ p ⬝ᵥ x := by
  rcases B.eq_empty_or_nonempty with hB0 | ⟨y0, hy0⟩
  · obtain ⟨q, hq⟩ := appendixMG_exists_ne_zero_vec hN
    exact ⟨q, hq, fun y hy => by rw [hB0] at hy; exact absurd hy (Set.notMem_empty y)⟩
  by_cases hint : (interior B).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hB.interior isOpen_interior hx
    obtain ⟨p, hp⟩ := duality_exists_dot_of_clm f
    obtain ⟨a, ha⟩ := hint
    refine ⟨p, ?_, fun y hy => ?_⟩
    · rintro rfl
      have := hf a ha
      rw [hp, hp, zero_dotProduct, zero_dotProduct] at this
      exact lt_irrefl _ this
    · have hcl : y ∈ closure (interior B) := by
        rw [hB.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩]
        exact subset_closure hy
      have hsub : closure (interior B) ⊆ {z | p ⬝ᵥ z ≤ p ⬝ᵥ x} :=
        closure_minimal (fun z hz => by rw [Set.mem_ofPred_eq, ← hp, ← hp]; exact (hf z hz).le)
          (isClosed_le (by fun_prop) continuous_const)
      exact hsub hcl
  · have hspan : affineSpan ℝ B ≠ ⊤ := by
      intro h
      exact hint ((hB.interior_nonempty_iff_affineSpan_eq_top).mpr h)
    have hdir : (affineSpan ℝ B).direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨y0, subset_affineSpan ℝ B hy0⟩).mp h)
    obtain ⟨f, hf0, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
    obtain ⟨p, hp⟩ := duality_exists_dot_of_clm (LinearMap.toContinuousLinearMap f)
    have hp' : ∀ z, f z = p ⬝ᵥ z := fun z => hp z
    have hpne : p ≠ 0 := by
      rintro rfl
      exact hf0 (LinearMap.ext fun z => by rw [hp', zero_dotProduct, LinearMap.zero_apply])
    have hconst : ∀ y ∈ B, p ⬝ᵥ y = p ⬝ᵥ y0 := by
      intro y hy
      have hmem : y -ᵥ y0 ∈ (affineSpan ℝ B).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hy hy0
      have : f (y -ᵥ y0) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) hmem
        rw [hmap, Submodule.mem_bot] at this
        exact this
      rw [hp', vsub_eq_sub, dotProduct_sub, sub_eq_zero] at this
      exact this
    by_cases hsign : p ⬝ᵥ y0 ≤ p ⬝ᵥ x
    · exact ⟨p, hpne, fun y hy => (hconst y hy).trans_le hsign⟩
    · refine ⟨-p, neg_ne_zero.mpr hpne, fun y hy => ?_⟩
      rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff, hconst y hy]
      exact (not_le.mp hsign).le

open scoped Pointwise in
/-- **Theorem M.G.2** (MWG, p. 948), second part, for nonempty disjoint convex `A, B ⊆ ℝ^N`
(`N ≥ 1`): there are `p ≠ 0` and `c` with `p·x ≥ c` on `A` and `p·y ≤ c` on `B`. -/
theorem theorem_M_G_2_ii (hN : 0 < N) {A B : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ p : Fin N → ℝ, p ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ A, c ≤ p ⬝ᵥ x) ∧ ∀ y ∈ B, p ⬝ᵥ y ≤ c := by
  have hD : Convex ℝ (A - B) := hA.sub hB
  have h0 : (0 : Fin N → ℝ) ∉ interior (A - B) := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := interior_subset h
    exact Set.disjoint_left.mp hdisj ha (by rw [sub_eq_zero.mp hab]; exact hb)
  obtain ⟨p, hp, hsup⟩ := theorem_M_G_3 hN hD h0
  have hab : ∀ a ∈ A, ∀ b ∈ B, p ⬝ᵥ a ≤ p ⬝ᵥ b := by
    intro a ha b hb
    have := hsup (a - b) ⟨a, ha, b, hb, rfl⟩
    rw [dotProduct_zero, dotProduct_sub] at this
    linarith
  obtain ⟨b0, hb0⟩ := hBne
  refine ⟨-p, neg_ne_zero.mpr hp, sInf ((fun a => -p ⬝ᵥ a) '' A), fun x hx => ?_, fun y hy => ?_⟩
  · apply csInf_le
    · refine ⟨-p ⬝ᵥ b0, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      simp only [neg_dotProduct, neg_le_neg_iff]
      exact hab a ha b0 hb0
    · exact ⟨x, hx, rfl⟩
  · apply le_csInf (hAne.image _)
    rintro _ ⟨a, ha, rfl⟩
    simp only [neg_dotProduct, neg_le_neg_iff]
    exact hab a ha y hy

end Kreps.EfficiencyAndCore.SeparationSupport

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Integer approximation for replica coalitions

Two selected prerequisite proofs from MWG Chapter 18 `DebreuScarf.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. Used for Kreps I, pp. 375–377.
Rounding applies to arbitrary finitely many trade occurrences, not only consumer types;
this distinction permits nonconvex preferences in Proposition 15.12.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators
variable {L : ℕ}

/-- Rounding: given weights `a ≥ 0` with `∑ aₕ = 1`, vectors `zₕ` and `n ≪ 0`, there are `N ≥ 1`
and integers `kₕ = ⌊N aₕ⌋ ≤ N`, at least one of them positive, `kₕ > 0` only if `aₕ > 0`, such that
`N (∑ₕ aₕ zₕ - n) - ∑ₕ kₕ zₕ ≫ 0`. -/
theorem exists_rounding {H : Type*} [Fintype H] (a : H → ℝ) (z : H → Fin L → ℝ)
    (ha0 : ∀ h, 0 ≤ a h) (ha1 : ∑ h, a h = 1) {n : Fin L → ℝ} (hn : ∀ l, n l < 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ k : H → ℕ, (∀ h, k h ≤ N) ∧ (∀ h, 0 < k h → 0 < a h) ∧
      (∃ h₀, 0 < k h₀) ∧ ∀ l, 0 < ((N : ℝ) • (∑ h, a h • z h - n) - ∑ h, (k h : ℝ) • z h) l := by
  classical
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, 0 < a h₀ := by
    by_contra hall
    push Not at hall
    have : ∑ h, a h ≤ 0 := Finset.sum_nonpos fun h _ => hall h
    linarith
  -- a scale making `-N n` dominate the rounding errors, with `N a_{h₀} ≥ 1`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ l, ∑ h, |z h l| < (N₁ : ℝ) * -n l := by
    have hex : ∀ l, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∑ h, |z h l| < (m : ℝ) * -n l := by
      intro l
      obtain ⟨N, hN⟩ := exists_nat_gt ((∑ h, |z h l|) / -n l)
      refine ⟨N, fun m hm => ?_⟩
      have hm' : (∑ h, |z h l|) / -n l < m := lt_of_lt_of_le hN (by exact_mod_cast hm)
      rwa [div_lt_iff₀ (by linarith [hn l])] at hm'
    choose Nl hNl using hex
    exact ⟨Finset.univ.sup Nl, fun l => hNl l _ (Finset.le_sup (Finset.mem_univ l))⟩
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / a h₀)
  set N := max (max N₁ N₂) 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNN₁ : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hNN₂ : (N₂ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hale : ∀ h, a h ≤ 1 := fun h => by
    rw [← ha1]
    exact Finset.single_le_sum (fun h _ => ha0 h) (Finset.mem_univ h)
  refine ⟨N, hN1, fun h => ⌊(N : ℝ) * a h⌋₊, fun h => ?_, fun h hk => ?_, ⟨h₀, ?_⟩, fun l => ?_⟩
  · apply Nat.floor_le_of_le
    calc (N : ℝ) * a h ≤ N * 1 := mul_le_mul_of_nonneg_left (hale h) (Nat.cast_nonneg N)
      _ = N := mul_one _
  · rcases (ha0 h).lt_or_eq with hpos | hzero
    · exact hpos
    · have : a h = 0 := hzero.symm
      simp [this] at hk
  · apply Nat.floor_pos.mpr
    rw [div_lt_iff₀ hh₀] at hN₂
    nlinarith
  · have hterm : ∀ h, -|z h l| ≤ ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l := by
      intro h
      have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (ha0 h))
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * a h)
      have h3 : 0 ≤ (N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊ := by linarith
      have h4 : (N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊ ≤ 1 := by linarith
      have h5 := neg_abs_le (z h l)
      have h6 := le_abs_self (z h l)
      nlinarith [abs_nonneg (z h l)]
    have hsum : -∑ h, |z h l| ≤ ∑ h, ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun h _ => hterm h
    have heq : ((N : ℝ) • (∑ h, a h • z h - n) - ∑ h, (⌊(N : ℝ) * a h⌋₊ : ℝ) • z h) l =
        ∑ h, ((N : ℝ) * a h - ⌊(N : ℝ) * a h⌋₊) * z h l - N * n l := by
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
        Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      ring
    rw [heq]
    have := hN₁ l
    have : (N₁ : ℝ) * -n l ≤ N * -n l := mul_le_mul_of_nonneg_right hNN₁ (by linarith [hn l])
    linarith

/-- In the `N`-replica, the coalition with the first `kₕ ≤ N` members of every type `h`: summing
a function of the type over it gives `∑ₕ kₕ fₕ`. -/
theorem sum_replica_filter {H : Type*} [Fintype H] {N : ℕ} (k : H → ℕ) (hk : ∀ h, k h ≤ N)
    (f : H → Fin L → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : H × Fin N => (i.2 : ℕ) < k i.1), f i.1 =
      ∑ h, (k h : ℝ) • f h := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right (hk h),
    Nat.cast_smul_eq_nsmul]

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supporting prices for efficient allocations

Kreps I, Proposition 15.6, pp. 364–366. Convex production and convex preferences
separate feasible aggregates from strict Pareto improvements. Local insatiability extends
the supporting inequality to weak improvements. Redistribution is developed separately.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Aggregate bundles that strictly improve every consumer's utility, p. 364. -/
def StrictlyPreferredAggregates (E : Economy H F k) (x : H → Fin k → ℝ) :
    Set (Fin k → ℝ) :=
  {v | ∃ y : H → Fin k → ℝ, (∀ h, y h ∈ E.consumption h ∧
    E.utility h (x h) < E.utility h (y h)) ∧ v = ∑ h, y h}

/-- Convex preferences make strict upper contour sets convex, without continuity. -/
theorem convex_strict_contour {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hc : PrefConvex X (utilityPref u)) (t : ℝ) :
    Convex ℝ {y | y ∈ X ∧ t < u y} := by
  intro y hy z hz a b ha hb hab
  rcases le_total (u y) (u z) with h | h
  · have hm := hc y hy.1 ⟨hy.1, le_rfl⟩ ⟨hz.1, h⟩ ha hb hab
    exact ⟨hm.1, hy.2.trans_le hm.2⟩
  · have hm := hc z hz.1 ⟨hy.1, h⟩ ⟨hz.1, le_rfl⟩ ha hb hab
    exact ⟨hm.1, hz.2.trans_le hm.2⟩

/-- The strict Pareto-improvement aggregate set is convex under convex preferences. -/
theorem convex_strictlyPreferredAggregates (E : Economy H F k)
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h))) (x) :
    Convex ℝ (StrictlyPreferredAggregates E x) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  refine ⟨fun h => a • y h + b • z h,
    fun h => convex_strict_contour (hc h) _ (hy h) (hz h) ha hb hab, ?_⟩
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-- Convex individual technologies make the disposal-comprehensive aggregate set convex. -/
theorem convex_aggregateFeasible (E : Economy H F k)
    (hc : ∀ f, Convex ℝ (E.production f)) : Convex ℝ (AggregateFeasible E) := by
  rintro y ⟨z, hz, hy⟩ y' ⟨z', hz', hy'⟩ a b ha hb hab
  refine ⟨fun f => a • z f + b • z' f,
    fun f => hc f (hz f) (hz' f) ha hb hab, fun i => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hy i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy' i) hb
  have he : a * (∑ h, E.endowment h i) + b * (∑ h, E.endowment h i) =
      ∑ h, E.endowment h i := by rw [← add_mul, hab, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith

/-- Aggregate technological feasibility is comprehensive below, even for negative bundles. -/
theorem aggregateFeasible_downward {E : Economy H F k} {a b : Fin k → ℝ}
    (ha : a ∈ AggregateFeasible E) (hb : b ≤ a) : b ∈ AggregateFeasible E := by
  obtain ⟨z, hz, hc⟩ := ha
  exact ⟨z, hz, fun i => (hb i).trans (hc i)⟩

/-- Pareto efficiency separates strict improvements from aggregate feasible resources. -/
theorem efficient_disjoint_strictAggregates [Nonempty H] {E : Economy H F k} {x}
    (hx : ParetoEfficient E x) :
    Disjoint (StrictlyPreferredAggregates E x) (AggregateFeasible E) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hc⟩
  apply hx.2 y ⟨fun h => (hy h).1, z, hz, by simpa using hc⟩
  exact ⟨fun h => (hy h).2.le, Classical.arbitrary H, (hy _).2⟩

/-- Local insatiability extends a supporting inequality from strict to weak improvements.
The proof uses an open budget neighborhood in the finite product allocation space. -/
theorem support_on_weak_improvements {E : Economy H F k} {x : H → Fin k → ℝ}
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {p : Fin k → ℝ} {s : ℝ}
    (hs : ∀ v ∈ StrictlyPreferredAggregates E x, s ≤ p ⬝ᵥ v)
    {y : H → Fin k → ℝ} (hy : ∀ h, y h ∈ E.consumption h)
    (hbetter : ∀ h, E.utility h (x h) ≤ E.utility h (y h)) : s ≤ p ⬝ᵥ ∑ h, y h := by
  by_contra hn
  have hopen : IsOpen {v : H → Fin k → ℝ | p ⬝ᵥ (∑ h, v h) < s} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen y (lt_of_not_ge hn)
  have hex : ∀ h, ∃ z ∈ E.consumption h, dist z (y h) < ε ∧
      E.utility h (y h) < E.utility h z := fun h => hu h (y h) (hy h) ε hε
  choose z hz hd hi using hex
  have hball : dist z y < ε := (dist_pi_lt_iff hε).mpr hd
  have hval := hb hball
  have hsupport := hs (∑ h, z h) ⟨z, fun h => ⟨hz h, (hbetter h).trans_lt (hi h)⟩, rfl⟩
  exact (not_lt_of_ge hsupport) hval

/-- A nonzero weakly separating price supports an efficient allocation and each firm's plan.
This derives the supporting hyperplane from primitive convexity and local insatiability. -/
theorem efficient_supporting_prices [Nonempty H] {E : Economy H F k}
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hx : ParetoEfficient E x) :
    ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), p ≠ 0 ∧ 0 ≤ p ∧
      (∀ f, z f ∈ E.production f) ∧
      (∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i) ∧
      (∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f) ∧
      (∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
        p ⬝ᵥ x h ≤ p ⬝ᵥ y) ∧
      (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  classical
  obtain ⟨hxm, z, hz, hclear⟩ := hx.1
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      let h : H := Classical.arbitrary H
      obtain ⟨y, _, _, hb⟩ := hu h (x h) (hxm h) 1 zero_lt_one
      have heq : y = x h := funext fun i => i.elim0
      exact (lt_irrefl _ (heq ▸ hb)).elim
    · exact hk
  have hne : (StrictlyPreferredAggregates E x).Nonempty := by
    have hex := fun h => hu h (x h) (hxm h) 1 zero_lt_one
    choose y hym _ hyb using hex
    exact ⟨_, y, fun h => ⟨hym h, hyb h⟩, rfl⟩
  obtain ⟨p, hp, s, hsp, hsf⟩ := SeparationSupport.theorem_M_G_2_ii hk
    (convex_strictlyPreferredAggregates E hc x) (convex_aggregateFeasible E hY)
    hne ⟨_, sociallyFeasible_sum hx.1⟩ (efficient_disjoint_strictAggregates hx)
  have hstar : p ⬝ᵥ (∑ h, x h) = s := le_antisymm
    (hsf _ (sociallyFeasible_sum hx.1)) (support_on_weak_improvements hu hsp hxm (fun _ => le_rfl))
  have hp0 : 0 ≤ p := by
    intro i
    by_contra hn
    have hneg : p i < 0 := lt_of_not_ge hn
    have hbelow : (∑ h, x h) - Pi.single i 1 ≤ ∑ h, x h := by
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have hv := hsf _ (aggregateFeasible_downward (sociallyFeasible_sum hx.1) hbelow)
    rw [dotProduct_sub, dotProduct_single, mul_one, hstar] at hv
    linarith
  have havail : (∑ h, E.endowment h) + ∑ f, z f ∈ AggregateFeasible E :=
    ⟨z, hz, fun i => by simp⟩
  have htotal : p ⬝ᵥ ((∑ h, E.endowment h) + ∑ f, z f) = s := by
    refine le_antisymm (hsf _ havail) ?_
    rw [← hstar]
    apply dot_mono hp0
    intro i
    simpa using hclear i
  refine ⟨p, z, hp, hp0, hz, hclear, ?_, ?_, ?_⟩
  · intro f y hy
    have hmem : (∑ h, E.endowment h) + ∑ j, Function.update z f y j ∈
        AggregateFeasible E := by
      refine ⟨Function.update z f y, ?_, fun i => by simp⟩
      intro j
      by_cases hj : j = f
      · subst j; simpa using hy
      · rw [Function.update_of_ne hj]; exact hz j
    have hv := hsf _ hmem
    rw [← htotal, dotProduct_add, dotProduct_add] at hv
    simp only [dotProduct_sum] at hv
    rw [← Finset.add_sum_erase _ (fun j => p ⬝ᵥ Function.update z f y j) (Finset.mem_univ f),
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ z j) (Finset.mem_univ f)] at hv
    have hrest : (∑ j ∈ Finset.univ.erase f, p ⬝ᵥ Function.update z f y j) =
        ∑ j ∈ Finset.univ.erase f, p ⬝ᵥ z j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self] at hv
    linarith
  · intro h y hy hi
    have hv := support_on_weak_improvements hu hsp (y := Function.update x h y)
      (fun j => by
        by_cases hj : j = h
        · subst j; simpa using hy
        · rw [Function.update_of_ne hj]; exact hxm j)
      (fun j => by
        by_cases hj : j = h
        · subst j; simpa using hi.le
        · rw [Function.update_of_ne hj])
    rw [← hstar, dotProduct_sum, dotProduct_sum,
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ Function.update x h y j) (Finset.mem_univ h),
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ x j) (Finset.mem_univ h)] at hv
    have hrest : (∑ j ∈ Finset.univ.erase h, p ⬝ᵥ Function.update x h y j) =
        ∑ j ∈ Finset.univ.erase h, p ⬝ᵥ x j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self] at hv
    linarith
  · rw [← dotProduct_sum, hstar, ← htotal, dotProduct_add, dotProduct_sum, dotProduct_sum]

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Improving trades and replica coalitions

Kreps I, equations (15.3)–(15.4), pp. 373–377. Each occurrence in a finite convex
combination receives its own block of replica indices. A consumer type may therefore
occur repeatedly with different improving trades; no preference convexity is assumed.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- **Equation (15.3):** net trades from endowment that strictly improve the assigned bundle. -/
def ImprovingTrades (E : Economy H Empty k) (x : H → Fin k → ℝ) (h : H) :
    Set (Fin k → ℝ) :=
  {z | z + E.endowment h ∈ E.consumption h ∧
    E.utility h (x h) < E.utility h (z + E.endowment h)}

/-- **Equation (15.4):** convex hull of all types' improving net trades. -/
def ImprovingHull (E : Economy H Empty k) (x : H → Fin k → ℝ) : Set (Fin k → ℝ) :=
  convexHull ℝ (⋃ h, ImprovingTrades E x h)

/-- A negative convex combination yields a finite replica blocking coalition, even when
different trades in the combination belong to the same consumer type. -/
theorem replica_core_disjoint {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    Disjoint (ImprovingHull E x) {v | ∀ i, v i < 0} := by
  classical
  rw [Set.disjoint_left]
  intro v hv hn
  obtain ⟨K, hK, z, a, hz, _, ha, ha1, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  have htypes : ∀ j, ∃ h, z j ∈ ImprovingTrades E x h :=
    fun j => Set.mem_iUnion.mp (hz ⟨j, rfl⟩)
  choose typ htyp using htypes
  obtain ⟨N, hN, c, hcN, _, ⟨j₀, hj₀⟩, hneg⟩ :=
    exists_rounding a z (fun j => (ha j).le) ha1 hn
  have hsum : ∀ i, (∑ j, (c j : ℝ) • z j) i < 0 := by
    intro i
    simpa [hcomb] using hneg i
  let e : (K × Fin N) ↪ H × Fin (Fintype.card K * N) :=
    ⟨fun q => (typ q.1, finProdFinEquiv (Fintype.equivFin K q.1, q.2)), fun q r h => by
      have he := finProdFinEquiv.injective (congrArg Prod.snd h)
      exact Prod.ext ((Fintype.equivFin K).injective (Prod.ext_iff.mp he).1)
        (Prod.ext_iff.mp he).2⟩
  let T := Finset.univ.filter (fun q : K × Fin N => (q.2 : ℕ) < c q.1)
  let S := T.map e
  let jstar : K × Fin N := (j₀, ⟨0, hN⟩)
  have hjstar : jstar ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hS : e jstar ∈ S := Finset.mem_map_of_mem e hjstar
  let y : H × Fin (Fintype.card K * N) → Fin k → ℝ :=
    fun q => z ((Fintype.equivFin K).symm (finProdFinEquiv.symm q.2).1) + E.endowment q.1
  have hy : ∀ q, y (e q) = z q.1 + E.endowment (typ q.1) := by
    intro q
    change z ((Fintype.equivFin K).symm
      (finProdFinEquiv.symm (finProdFinEquiv (Fintype.equivFin K q.1, q.2))).1) + _ = _
    simp only [Equiv.symm_apply_apply]
    rfl
  have hKN : 1 ≤ Fintype.card K * N :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨j₀⟩) hN
  apply (hx (Fintype.card K * N) hKN).2 S
  refine ⟨⟨e jstar, hS⟩, y, ?_, ?_, e jstar, hS, ?_⟩
  · apply (exchangeCoalitionFeasible_iff _ _ _).mpr
    refine ⟨?_, fun i => ?_⟩
    · intro q hq
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
      rw [hy]
      exact (htyp q.1).1
    · simp only [S, Finset.sum_map, hy, Pi.add_apply, Finset.sum_add_distrib, replica, e]
      have hs := congrFun (sum_replica_filter c hcN z) i
      simp only [Finset.sum_apply] at hs
      change (∑ q ∈ T, z q.1 i) + (∑ q ∈ T, E.endowment (typ q.1) i) ≤
        ∑ q ∈ T, E.endowment (typ q.1) i
      have hle : (∑ q ∈ T, z q.1 i) < 0 := by
        rw [hs]
        simpa only [Finset.sum_apply] using hsum i
      linarith
  · intro q hq
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
    change E.utility (typ q.1) (x (typ q.1)) ≤ E.utility (typ q.1) (y (e q))
    rw [hy]
    exact (htyp q.1).2.le
  · change E.utility (typ jstar.1) (x (typ jstar.1)) <
      E.utility (typ jstar.1) (y (e jstar))
    rw [hy]
    exact (htyp jstar.1).2

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonconvex core convergence

Kreps I, Proposition 15.12 and Problem 15.10, pp. 377, 385. Separation is derived from
membership in every replica core. Neither convex preferences nor positive individual or
aggregate endowments are assumed. Continuity is used only for the final strict exclusion
at consumers with strictly positive assigned consumption, as in Assumption 15.1.

The elementary sign argument in `negative_orthant_bound` adapts part of MWG Chapter 18
`DebreuScarf.lean`, commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- The strict negative orthant is convex. -/
theorem convex_strictNegative : Convex ℝ {n : Fin k → ℝ | ∀ i, n i < 0} := by
  intro a ha b hb s t hs ht hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_neg_of_pos_of_neg hs' (ha i), mul_nonpos_of_nonneg_of_nonpos ht (hb i).le]
  · subst hs'
    have ht1 : t = 1 := by linarith
    subst ht1
    simpa using hb i

/-- A finite upper bound on the value of every strictly negative bundle forces nonnegative
prices and a nonnegative bound. -/
theorem negative_orthant_bound {p : Fin k → ℝ} {s : ℝ}
    (hs : ∀ n : Fin k → ℝ, (∀ i, n i < 0) → p ⬝ᵥ n ≤ s) : 0 ≤ p ∧ 0 ≤ s := by
  have hp : 0 ≤ p := by
    intro i
    by_contra hn
    have hneg : p i < 0 := lt_of_not_ge hn
    let t := max 0 ((s + ∑ j, p j) / -p i) + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [le_max_left 0 ((s + ∑ j, p j) / -p i)]
    have ht2 : (s + ∑ j, p j) / -p i ≤ t - 1 := by
      dsimp [t]; linarith [le_max_right 0 ((s + ∑ j, p j) / -p i)]
    have hmem : ∀ j, (-(Pi.single i t) - fun _ => (1 : ℝ) : Fin k → ℝ) j < 0 := by
      intro j
      by_cases hj : j = i
      · subst j; simp; linarith
      · simp [hj]
    have hv := hs _ hmem
    have hone : p ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ j, p j := by simp [dotProduct]
    rw [dotProduct_sub, dotProduct_neg, hone, dotProduct_single] at hv
    rw [div_le_iff₀ (by linarith : 0 < -p i)] at ht2
    nlinarith
  refine ⟨hp, ?_⟩
  by_contra hn
  have hsneg : s < 0 := lt_of_not_ge hn
  have hsum : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ => hp j
  let ε := -s / (∑ j, p j + 1)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hv := hs (fun _ => -ε) (fun _ => by linarith)
  have hdot : p ⬝ᵥ (fun _ => -ε) = -ε * ∑ j, p j := by
    simp [dotProduct, Finset.sum_mul, mul_comm]
  rw [hdot] at hv
  have heq : ε * (∑ j, p j + 1) = -s := div_mul_cancel₀ _ (by linarith)
  nlinarith

/-- The nonconvex Debreu–Scarf conclusion before the individual strict-exclusion clause.
Prices and supporting inequalities are obtained from all replica cores, not assumed. -/
theorem all_replica_cores_quasi [Nonempty H] {E : Economy H Empty k}
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hxf : SociallyFeasible E x)
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, 0 ≤ p ∧ QuasiEquilibrium E p x Empty.elim := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      let h : H := Classical.arbitrary H
      obtain ⟨y, _, _, hb⟩ := hu h (x h) (hxf.1 h) 1 zero_lt_one
      have heq : y = x h := funext fun i => i.elim0
      exact (lt_irrefl _ (heq ▸ hb)).elim
    · exact hk
  have hne : (ImprovingHull E x).Nonempty := by
    let h : H := Classical.arbitrary H
    obtain ⟨y, hy, _, hb⟩ := hu h (x h) (hxf.1 h) 1 zero_lt_one
    refine ⟨y - E.endowment h, subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨h, ?_⟩)⟩
    exact ⟨by simpa using hy, by simpa using hb⟩
  obtain ⟨p, hpne, s, hsp, hsn⟩ := SeparationSupport.theorem_M_G_2_ii hk
    (convex_convexHull ℝ _) convex_strictNegative hne
    ⟨fun _ => -1, fun _ => by norm_num⟩ (replica_core_disjoint hx)
  obtain ⟨hp, hs⟩ := negative_orthant_bound hsn
  have hsupport : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p Empty.elim h ≤ p ⬝ᵥ y := by
    intro h y hy hb
    have hmem : y - E.endowment h ∈ ImprovingHull E x :=
      subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨h,
        ⟨by simpa using hy, by simpa using hb⟩⟩)
    have hv := hsp _ hmem
    rw [dotProduct_sub] at hv
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linarith
  have hclear : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) +
      ∑ f : Empty, (Empty.elim f : Fin k → ℝ) i := by
    obtain ⟨z, _, hc⟩ := hxf.2
    simpa using hc
  exact ⟨p, hp, hpne, hxf.1, (fun f => nomatch f), (fun f => nomatch f),
    proposition_15_5b hxf.1 hu hsupport hp hclear, hsupport, hclear⟩

/-- A strictly positive bundle has positive value at any nonnegative nonzero price. -/
theorem positive_bundle_value {p y : Fin k → ℝ} (hp : 0 ≤ p) (hne : p ≠ 0)
    (hy : ∀ i, 0 < y i) : 0 < p ⬝ᵥ y := by
  have hex : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    exact hne (funext fun i => le_antisymm (hn i) (hp i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hy j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hy i)⟩

/-- **Proposition 15.12 / Problem 15.10:** all replica cores imply a nonnegative-price
quasi-equilibrium, with strict budget exclusion for every consumer assigned an interior bundle.
The orthant and continuity assumptions are those of Assumption 15.1. -/
theorem proposition_15_12 [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hxf : SociallyFeasible E x)
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, 0 ≤ p ∧ QuasiEquilibrium E p x Empty.elim ∧
      ∀ h, (∀ i, 0 < x h i) → ∀ y ∈ E.consumption h,
        E.utility h (x h) < E.utility h y → p ⬝ᵥ E.endowment h < p ⬝ᵥ y := by
  obtain ⟨p, hp, he⟩ := all_replica_cores_quasi hu hxf hx
  refine ⟨p, hp, he, fun h hpos y hy hb => ?_⟩
  have hw : 0 < wealth E p Empty.elim h :=
    (positive_bundle_value hp he.price_ne_zero hpos).trans_le (he.budget h)
  simpa [wealth] using proposition_15_4_individual he (hX h) (hc h) hw hy hb

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Debreu–Scarf with positive aggregate endowment

Kreps I, Proposition 15.11, pp. 373–377. Only the aggregate commodity endowment is
strictly positive. Individual endowments and equilibrium wealth may be zero. Positive
aggregate wealth supplies one consumer who rules out zero prices; full equilibrium for
all consumers then follows from strictly positive prices and continuity.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Feasibility in the one-replica economy is feasibility in the base economy. -/
theorem feasible_of_replica_one {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : SociallyFeasible (replica E 1) (typeAllocation x 1)) : SociallyFeasible E x := by
  refine ⟨fun h => hx.1 (h, 0), Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  obtain ⟨z, _, hc⟩ := hx.2
  simpa [replica, typeAllocation, Fintype.sum_prod_type] using hc i

/-- Strong product-order increase gives local insatiability when there is at least one good. -/
theorem product_increase_locally_insatiable (hk : 0 < k) {u : (Fin k → ℝ) → ℝ}
    (hm : ∀ a ∈ nonnegOrthant k, ∀ b ∈ nonnegOrthant k, a ≤ b → a ≠ b → u a < u b) :
    LocallyInsatiableOn (nonnegOrthant k) u := by
  intro x hx ε hε
  let y : Fin k → ℝ := fun i => x i + ε / 2
  have hy : y ∈ nonnegOrthant k := fun i => by dsimp [y]; linarith [hx i]
  refine ⟨y, hy, ?_, hm x hx y hy (fun i => by dsimp [y]; linarith) ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    simpa [y, Real.dist_eq, abs_of_pos hε] using half_lt_self hε
  · intro heq
    have hh := congrFun heq ⟨0, hk⟩
    dsimp [y] at hh
    linarith

/-- Positive social endowment ensures that some household has positive wealth, even if
other households have zero endowment. -/
theorem exists_positive_exchange_wealth {E : Economy H Empty k} {p : Fin k → ℝ}
    (hp : 0 ≤ p) (hne : p ≠ 0) (he : ∀ i, 0 < ∑ h, E.endowment h i) :
    ∃ h, 0 < wealth E p Empty.elim h := by
  have htotal : 0 < p ⬝ᵥ ∑ h, E.endowment h :=
    positive_bundle_value hp hne (by simpa only [Finset.sum_apply] using he)
  rw [dotProduct_sum] at htotal
  by_contra hn
  push Not at hn
  have hle : ∑ h, p ⬝ᵥ E.endowment h ≤ 0 :=
    Finset.sum_nonpos fun h _ => by simpa [wealth] using hn h
  linarith

/-- A zero-priced good contradicts quasi-equilibrium when one consumer has positive
wealth and strictly increasing continuous preferences. -/
theorem quasi_prices_positive {E : Economy H Empty k} {p x}
    (hq : QuasiEquilibrium E p x Empty.elim) (hp : 0 ≤ p)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h a, a ∈ nonnegOrthant k → ∀ b ∈ nonnegOrthant k,
      a ≤ b → a ≠ b → E.utility h a < E.utility h b)
    (he : ∀ i, 0 < ∑ h, E.endowment h i) : ∀ i, 0 < p i := by
  obtain ⟨h, hw⟩ := exists_positive_exchange_wealth hp hq.price_ne_zero he
  intro i
  by_contra hn
  have hi : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  have hxm : x h ∈ nonnegOrthant k := hX h ▸ hq.consumption_mem h
  have hym : x h + Pi.single i 1 ∈ nonnegOrthant k := by
    intro j
    by_cases hj : j = i
    · subst j; simp; linarith [hxm i]
    · simpa [hj] using hxm j
  have hle : x h ≤ x h + Pi.single i 1 := by
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  have hne : x h ≠ x h + Pi.single i 1 := by
    intro heq
    have hh := congrFun heq i
    simp at hh
  have hb := hm h (x h) hxm _ hym hle hne
  have hv := proposition_15_4_individual hq (hX h) (hc h) hw ((hX h).symm ▸ hym) hb
  rw [dotProduct_add, dotProduct_single, hi, zero_mul, add_zero] at hv
  exact (not_lt_of_ge (hq.budget h)) hv

/-- Strictly positive prices upgrade quasi-equilibrium for monotone continuous utilities,
including consumers with zero wealth. -/
theorem quasi_positive_prices_equilibrium {E : Economy H Empty k} {p x}
    (hq : QuasiEquilibrium E p x Empty.elim) (hp : ∀ i, 0 < p i)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k)) :
    WalrasianEquilibrium E p x Empty.elim := by
  refine ⟨hq.consumption_mem, hq.budget, ?_, hq.production_mem, hq.firm_optimal, hq.clearing⟩
  intro h y hy hbudget
  by_contra hn
  have hb : E.utility h (x h) < E.utility h y := lt_of_not_ge hn
  have hym : y ∈ nonnegOrthant k := hX h ▸ hy
  have hxm : x h ∈ nonnegOrthant k := hX h ▸ hq.consumption_mem h
  have hyne : y ≠ 0 := by
    intro heq
    have hv := hm h (fun _ => le_rfl) hxm hxm
    rw [heq] at hb
    exact (not_lt_of_ge hv) hb
  have hcost : 0 < p ⬝ᵥ y := by
    rw [dotProduct_comm]
    exact positive_bundle_value hym hyne hp
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX h ▸ hc h) hym hb
  have hmem : a • y ∈ E.consumption h := by
    rw [hX h]
    exact fun i => mul_nonneg ha0.le (hym i)
  have hv := hq.support h (a • y) hmem hau
  rw [dotProduct_smul, smul_eq_mul] at hv
  nlinarith

/-- **Proposition 15.11 (Debreu–Scarf):** continuous, nondecreasing strictly convex
preferences and strictly positive aggregate endowment give strictly positive equilibrium
prices for every allocation in all replica cores. Individual endowments may vanish. -/
theorem proposition_15_11 [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k))
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    (he : ∀ i, 0 < ∑ h, E.endowment h i) {x : H → Fin k → ℝ}
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧ WalrasianEquilibrium E p x Empty.elim := by
  have hxf := feasible_of_replica_one (hx 1 le_rfl).1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    refine ⟨0, (fun i => i.elim0), hxf.1, ?_, ?_,
      (fun f => nomatch f), (fun f => nomatch f), fun i => i.elim0⟩
    · intro h; simp [wealth]
    · intro h y hy hb
      have heq : y = x h := funext fun i => i.elim0
      rw [heq]
  · have hincr : ∀ h a, a ∈ nonnegOrthant k → ∀ b ∈ nonnegOrthant k,
        a ≤ b → a ≠ b → E.utility h a < E.utility h b :=
      fun h _ ha _ hb hab hne => problem_15_9 (hsc h) (hm h) ha hb hab hne
    have hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h) := by
      intro h
      rw [hX h]
      exact product_increase_locally_insatiable hk (hincr h)
    obtain ⟨p, hp, hq⟩ := all_replica_cores_quasi hu hxf hx
    have hpos := quasi_prices_positive hq hp hX hc hincr he
    exact ⟨p, hpos, quasi_positive_prices_equilibrium hq hpos hX hc hm⟩

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strict objections and replica nesting

Kreps I, Problem 15.6, p. 384, and the nesting assertion on p. 372.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- A strict objection improves every member of a nonempty coalition. -/
def StrictBlocks (E : Economy H Empty k) (S : Finset H) (x : H → Fin k → ℝ) : Prop :=
  S.Nonempty ∧ ∃ y, ExchangeCoalitionFeasible E S y ∧
    ∀ h ∈ S, E.utility h (x h) < E.utility h (y h)

/-- Strict objections are also objections under the book's weak-blocking convention. -/
theorem strictBlocks_blocks {E : Economy H Empty k} {S x} (hs : StrictBlocks E S x) :
    Blocks E (fun _ => Empty.elim) S x := by
  obtain ⟨hne, y, hy, hb⟩ := hs
  obtain ⟨h, hh⟩ := hne
  exact ⟨⟨h, hh⟩, y, (exchangeCoalitionFeasible_iff _ _ _).mpr hy,
    fun j hj => (hb j hj).le, h, hh, hb h hh⟩

/-- **Problem 15.6:** a weak objection with one strictly improved consumer receiving a
strictly positive bundle can be replaced by an objection strictly improving every member.
Continuity is needed only for that donor; local insatiability supplies the other gains. -/
theorem problem_15_6 {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {S : Finset H} {x y : H → Fin k → ℝ} (hy : ExchangeCoalitionFeasible E S y)
    (hw : ∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h))
    {j : H} (hj : j ∈ S) (hc : ContinuousOn (E.utility j) (E.consumption j))
    (hb : E.utility j (x j) < E.utility j (y j)) (hpos : ∀ i, 0 < y j i) :
    StrictBlocks E S x := by
  classical
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX j ▸ hc) (hX j ▸ hy.1 j hj) hb
  let v := Function.update y j (a • y j)
  have hvm : ∀ h ∈ S, v h ∈ E.consumption h := by
    intro h hh
    by_cases he : h = j
    · subst h
      simp only [v, Function.update_self]
      rw [hX j]
      exact fun i => mul_nonneg ha0.le (hpos i).le
    · simpa [v, he] using hy.1 h hh
  have hvw : ∀ h ∈ S, E.utility h (x h) ≤ E.utility h (v h) := by
    intro h hh
    by_cases he : h = j
    · subst h; simpa [v] using hau.le
    · simpa [v, he] using hw h hh
  have hslack : ∀ i, (∑ h ∈ S, v h i) < ∑ h ∈ S, E.endowment h i := by
    intro i
    have hvle : ∀ h ∈ S, v h i ≤ y h i := by
      intro h hh
      by_cases he : h = j
      · subst h; simp only [v, Function.update_self, Pi.smul_apply, smul_eq_mul]
        nlinarith [hpos i]
      · simp [v, he]
    have hlt : v j i < y j i := by
      simp only [v, Function.update_self, Pi.smul_apply, smul_eq_mul]
      nlinarith [hpos i]
    exact (Finset.sum_lt_sum hvle ⟨j, hj, hlt⟩).trans_le (hy.2 i)
  have hopen : IsOpen {w : H → Fin k → ℝ |
      ∀ i, (∑ h ∈ S, w h i) < ∑ h ∈ S, E.endowment h i} := by
    have heq : {w : H → Fin k → ℝ | ∀ i, (∑ h ∈ S, w h i) <
        ∑ h ∈ S, E.endowment h i} =
        ⋂ i, {w : H → Fin k → ℝ | (∑ h ∈ S, w h i) <
          ∑ h ∈ S, E.endowment h i} := by ext w; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v hslack
  have hex : ∀ h, ∃ w : Fin k → ℝ, dist w (v h) < ε ∧
      (h ∈ S → w ∈ E.consumption h ∧ E.utility h (v h) < E.utility h w) := by
    intro h
    by_cases hh : h ∈ S
    · obtain ⟨w, hwm, hd, hi⟩ := hu h (v h) (hvm h hh) ε hε
      exact ⟨w, hd, fun _ => ⟨hwm, hi⟩⟩
    · exact ⟨v h, by simpa using hε, fun hm => (hh hm).elim⟩
  choose w hd hw' using hex
  have hs := hball ((dist_pi_lt_iff hε).mpr hd)
  exact ⟨⟨j, hj⟩, w, ⟨fun h hh => (hw' h hh).1, fun i => (hs i).le⟩,
    fun h hh => (hvw h hh).trans_lt (hw' h hh).2⟩

/-- A blocking coalition embeds in any larger replica, with the same consumption and
endowments for every participating consumer. -/
theorem replica_blocking_mono {E : Economy H Empty k} {x : H → Fin k → ℝ}
    {N M : ℕ} (hNM : N ≤ M) {S : Finset (H × Fin N)}
    (hb : Blocks (replica E N) (fun _ => Empty.elim) S (typeAllocation x N)) :
    ∃ T, Blocks (replica E M) (fun _ => Empty.elim) T (typeAllocation x M) := by
  classical
  let e : (H × Fin N) ↪ H × Fin M :=
    ⟨fun q => (q.1, q.2.castLE hNM), fun q r h => Prod.ext (Prod.ext_iff.mp h).1
      (Fin.ext (congrArg (fun q : Fin M => q.val) (Prod.ext_iff.mp h).2))⟩
  obtain ⟨hne, y, hy, hw, j, hj, hstrict⟩ := hb
  have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
  let w := Function.extend e y (fun _ => (0 : Fin k → ℝ))
  have hwe : ∀ q, w (e q) = y q := e.injective.extend_apply _ _
  refine ⟨S.map e, ⟨e j, Finset.mem_map_of_mem e hj⟩, w, ?_, ?_,
    e j, Finset.mem_map_of_mem e hj, ?_⟩
  · apply (exchangeCoalitionFeasible_iff _ _ _).mpr
    refine ⟨?_, fun i => ?_⟩
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      rw [hwe]
      exact hy'.1 q' hq'
    · simp only [Finset.sum_map, hwe]
      exact hy'.2 i
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    change E.utility q'.1 (x q'.1) ≤ E.utility q'.1 (w (e q'))
    rw [hwe]
    exact hw q' hq'
  · change E.utility j.1 (x j.1) < E.utility j.1 (w (e j))
    rw [hwe]
    exact hstrict

/-- Replicating any feasible base allocation preserves feasibility, including zero copies. -/
theorem replica_feasible {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : SociallyFeasible E x) (N : ℕ) :
    SociallyFeasible (replica E N) (typeAllocation x N) := by
  refine ⟨fun i => hx.1 i.1, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  obtain ⟨z, _, hc⟩ := hx.2
  have hh : ∑ h, x h i ≤ ∑ h, E.endowment h i := by simpa using hc i
  have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  simpa only [Fintype.sum_prod_type, typeAllocation, replica, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hm

/-- The replica cores are nested on feasible base allocations, p. 372. -/
theorem replica_core_antitone {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hxf : SociallyFeasible E x) {N M : ℕ} (hNM : N ≤ M)
    (hx : ExchangeCore (replica E M) (typeAllocation x M)) :
    ExchangeCore (replica E N) (typeAllocation x N) := by
  refine ⟨replica_feasible hxf N, fun S hb => ?_⟩
  obtain ⟨T, hT⟩ := replica_blocking_mono hNM hb
  exact hx.2 T hT

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Geometry of the front-cover construction

Kreps I, Problem 15.12, p. 385; the author's public Chapter 15 student guide,
pp. SG15.8–9, identifies the translated improving-net-trade picture. These identities
explain the opposite net trades, their zero midpoint, and the supporting budget line.
-/

namespace Kreps.EfficiencyAndCore

variable {k : ℕ}

/-- In a two-person allocation without disposal, the two net-trade vectors are opposites. -/
theorem cover_opposite_trades {x e : Fin 2 → Fin k → ℝ}
    (hc : ∀ i, x 0 i + x 1 i = e 0 i + e 1 i) : x 0 - e 0 = -(x 1 - e 1) := by
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply]
  linarith [hc i]

/-- Their equal-weight average is the origin, the point used in the cover's separation picture. -/
theorem cover_zero_midpoint {x e : Fin 2 → Fin k → ℝ}
    (hc : ∀ i, x 0 i + x 1 i = e 0 i + e 1 i) :
    (1 / 2 : ℝ) • (x 0 - e 0) + (1 / 2 : ℝ) • (x 1 - e 1) = 0 := by
  rw [cover_opposite_trades hc]
  simp only [smul_neg, neg_add_cancel]

/-- Translating an exhausted budget by its endowment produces a hyperplane through zero. -/
theorem cover_budget_translation (p x e : Fin k → ℝ) :
    p ⬝ᵥ x = p ⬝ᵥ e ↔ p ⬝ᵥ (x - e) = 0 := by
  rw [dotProduct_sub, sub_eq_zero]

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prerequisites for the differential Debreu–Scarf proof

Three selected proofs from MWG Chapter 18 `DebreuScarfSpecial.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. Used for Kreps I, pp. 378–379.
-/

namespace Kreps.EfficiencyAndCore
open Kreps.EfficiencyAndCore.ConsumerChoice
open Filter Topology
variable {L : ℕ}

/-- **Section 18.B** (MWG, p. 658), the displayed identity. Let `x` be a feasible type allocation,
`∑ₕ xₕ = y + ∑ₕ ωₕ`, and consider the coalition with `N - 1` members of type `h₁` and `N` of every
other type, `cₕ` members of type `h`, `D = ∑ₕ cₕ = (N - 1) + N(H - 1)`; every member of type `h`
gets `x'ₕ = xₕ + (x_{h₁} - ω_{h₁}) / D`. Then `∑ₕ cₕ x'ₕ = N y + ∑ₕ cₕ ωₕ` (the book has
`y = 0`). -/
theorem special_coalition_identity {H : Type*} [Fintype H] [DecidableEq H] (h₁ : H) (N : ℕ)
    {x ω : H → Fin L → ℝ} {y : Fin L → ℝ} (hsum : ∑ h, x h = y + ∑ h, ω h)
    (hD : (N : ℝ) * Fintype.card H - 1 ≠ 0) :
    ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) •
        (x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x h₁ - ω h₁)) =
      (N : ℝ) • y + ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) • ω h := by
  have hc : ∑ h : H, ((N : ℝ) - if h = h₁ then 1 else 0) = (N : ℝ) * Fintype.card H - 1 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsplit : ∀ f : H → Fin L → ℝ,
      ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) • f h = (N : ℝ) • ∑ h, f h - f h₁ := by
    intro f
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, hc, smul_smul, mul_inv_cancel₀ hD, one_smul, hsplit x, hsplit ω, hsum,
    smul_add]
  abel

/-- **Section 18.B** (MWG, p. 658). If every `xₕ ≫ 0`, the consumptions
`x'ₕ = xₕ + (x_{h₁} - ω_{h₁}) / ((N - 1) + N(H - 1))` are nonnegative for all `N` large enough. -/
theorem special_nonneg_eventually {H : Type*} [Fintype H] (h₁ : H) {x ω : H → Fin L → ℝ}
    (hx : ∀ h l, 0 < x h l) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ h,
      x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x h₁ - ω h₁) ∈ nonnegOrthant L := by
  classical
  set v := x h₁ - ω h₁ with hv
  have hex : ∀ q : H × Fin L, ∃ M : ℕ, |v q.2| / x q.1 q.2 + 1 < M := fun q => exists_nat_gt _
  choose M hM using hex
  refine ⟨Finset.univ.sup M + 1, fun N hN h l => ?_⟩
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨h₁⟩
  have hMN : (M (h, l) : ℝ) + 1 ≤ N := by
    have : M (h, l) ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ (h, l))
    exact_mod_cast (show M (h, l) + 1 ≤ N by omega)
  have hD : (N : ℝ) - 1 ≤ (N : ℝ) * Fintype.card H - 1 := by
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hlt := hM (h, l)
  have hxl := hx h l
  have hDpos : |v l| / x h l + 1 < (N : ℝ) * Fintype.card H - 1 := by
    simp only at hlt
    linarith
  have hD0 : 0 < (N : ℝ) * Fintype.card H - 1 := by
    have := div_nonneg (abs_nonneg (v l)) hxl.le
    linarith
  have habs : |v l| < ((N : ℝ) * Fintype.card H - 1) * x h l := by
    rw [div_add_one hxl.ne', div_lt_iff₀ hxl] at hDpos
    nlinarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : -(((N : ℝ) * Fintype.card H - 1) * x h l) < v l := by
    linarith [neg_abs_le (v l)]
  have h2 : -x h l < ((N : ℝ) * Fintype.card H - 1)⁻¹ * v l := by
    rw [inv_mul_eq_div, lt_div_iff₀ hD0]
    linarith
  change 0 ≤ x h l + ((N : ℝ) * Fintype.card H - 1)⁻¹ * v l
  linarith

/-- **Exercise 18.B.4** (MWG, p. 685), Taylor's formula to first order: if `u` is differentiable at
`x` with derivative `u'` and `u'(v) = ∇u(x)·v > 0`, there is `ᾱ > 0` with `u(x + αv) > u(x)` for all
`0 < α < ᾱ`. -/
theorem exercise_18_B_4 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ} {x v : Fin L → ℝ}
    (hu : HasFDerivAt u u' x) (hv : 0 < u' v) :
    ∃ abar : ℝ, 0 < abar ∧ ∀ a : ℝ, 0 < a → a < abar → u x < u (x + a • v) := by
  have hl : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hu0 : HasFDerivAt u u' (x + (0 : ℝ) • v) := by simpa using hu
  have hg : HasDerivAt (fun a : ℝ => u (x + a • v)) (u' v) 0 := hu0.comp_hasDerivAt 0 hl
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < slope (fun a : ℝ => u (x + a • v)) 0 a :=
    ((hs.mono_left (nhdsWithin_mono 0 fun a (ha : 0 < a) => ha.ne')).eventually
      (lt_mem_nhds hv))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨b, hb, fun a ha hab => ?_⟩
  have := hsub ⟨ha, hab⟩
  change 0 < slope (fun a : ℝ => u (x + a • v)) 0 a at this
  simp only [slope_def_field, zero_smul, add_zero, sub_zero] at this
  have := (div_pos_iff_of_pos_right ha).mp this
  linarith

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Actual endowment and ownership redistribution

Kreps I, Proposition 15.6, pp. 364–366. Consumers receive proportional shares of the
aggregate commodity endowment and of every firm. If total supporting value is zero,
uniform weights work; otherwise the weights are each consumer's share of total expenditure.
The resulting economy is constructed explicitly, rather than assuming feasible transfers.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Nonnegative individual expenditures can be expressed as shares of their sum, including
the zero-total-value boundary; the latter uses equal shares. -/
theorem exists_balancing_weights [Nonempty H] (c : H → ℝ) (hc : ∀ h, 0 ≤ c h) :
    ∃ β : H → ℝ, (∀ h, 0 ≤ β h) ∧ (∑ h, β h) = 1 ∧
      ∀ h, β h * (∑ j, c j) = c h := by
  classical
  by_cases hzero : (∑ h, c h) = 0
  · have hn : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
    refine ⟨fun _ => (Fintype.card H : ℝ)⁻¹, fun _ => inv_nonneg.mpr hn.le, ?_, ?_⟩
    · simp
    · intro h
      have hle : c h ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ h)
      rw [hzero] at hle ⊢
      simp [le_antisymm hle (hc h)]
  · have hpos : 0 < ∑ h, c h :=
      lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hc h) (Ne.symm hzero)
    refine ⟨fun h => c h / (∑ j, c j), fun h => div_nonneg (hc h) hpos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hzero]
    · intro h
      exact div_mul_cancel₀ _ hzero

variable (E : Economy H F k) (hX : ∀ h, E.consumption h = nonnegOrthant k)
  (β : H → ℝ) (hβ : ∀ h, 0 ≤ β h) (hβsum : ∑ h, β h = 1)

/-- Proportional redistribution: unchanged utility, consumption sets and technologies,
with each consumer owning the same fraction of the social endowment and every firm. -/
noncomputable def proportionalEconomy : Economy H F k where
  consumption := E.consumption
  utility := E.utility
  endowment := fun h => β h • ∑ j, E.endowment j
  endowment_mem := by
    intro h
    rw [hX h]
    intro i
    change 0 ≤ β h * (∑ j, E.endowment j) i
    simp only [Finset.sum_apply]
    exact mul_nonneg (hβ h) (Finset.sum_nonneg fun j _ => (hX j ▸ E.endowment_mem j) i)
  production := E.production
  production_nonempty := E.production_nonempty
  share := fun h _ => β h
  share_nonneg := fun h _ => hβ h
  share_sum := fun _ => hβsum

/-- Proportional redistribution preserves every commodity of the social endowment. -/
theorem proportionalEconomy_total_endowment :
    (∑ h, (proportionalEconomy E hX β hβ hβsum).endowment h) = ∑ h, E.endowment h := by
  change (∑ h, β h • ∑ j, E.endowment j) = ∑ h, E.endowment h
  rw [← Finset.sum_smul, hβsum, one_smul]

/-- Endogenous wealth in the redistributed economy is the prescribed fraction of total value. -/
theorem proportionalEconomy_wealth (p : Fin k → ℝ) (z : F → Fin k → ℝ) (h : H) :
    wealth (proportionalEconomy E hX β hβ hβsum) p z h =
      β h * ((∑ j, p ⬝ᵥ E.endowment j) + ∑ f, p ⬝ᵥ z f) := by
  simp only [wealth, proportionalEconomy, dotProduct_smul, smul_eq_mul, dotProduct_sum,
    ← Finset.mul_sum, mul_add]

variable {E hX β hβ hβsum}

/-- **Proposition 15.6:** a Pareto optimum with convex technologies and convex locally
insatiable preferences is a Walrasian quasi-equilibrium after actual redistribution of
endowments and shares. The commodity total, preferences and production sets are unchanged. -/
theorem proposition_15_6 [Nonempty H] {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hx : ParetoEfficient E x) :
    ∃ E' : Economy H F k, E'.consumption = E.consumption ∧ E'.utility = E.utility ∧
      E'.production = E.production ∧ (∑ h, E'.endowment h) = (∑ h, E.endowment h) ∧
      ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), 0 ≤ p ∧ QuasiEquilibrium E' p x z := by
  obtain ⟨p, z, hp, hp0, hz, hclear, hfirm, hsupport, htotal⟩ :=
    efficient_supporting_prices hY hc hu hx
  have hcost : ∀ h, 0 ≤ p ⬝ᵥ x h := fun h =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) ((hX h ▸ hx.1.1 h) i)
  obtain ⟨β, hβ, hβsum, hβvalue⟩ := exists_balancing_weights (fun h => p ⬝ᵥ x h) hcost
  let E' := proportionalEconomy E hX β hβ hβsum
  have hsocial : (∑ h, E'.endowment h) = ∑ h, E.endowment h :=
    proportionalEconomy_total_endowment E hX β hβ hβsum
  have hwealth : ∀ h, wealth E' p z h = p ⬝ᵥ x h := by
    intro h
    rw [proportionalEconomy_wealth, ← htotal]
    exact hβvalue h
  refine ⟨E', rfl, rfl, rfl, hsocial, p, z, hp0, hp, hx.1.1, hz, hfirm, ?_, ?_, ?_⟩
  · intro h
    rw [hwealth]
  · intro h y hy hi
    rw [hwealth]
    exact hsupport h y hy hi
  · intro i
    have hcoord := congrFun hsocial i
    simp only [Finset.sum_apply] at hcoord
    rw [hcoord]
    exact hclear i

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The coalition in the differential alternative proof

Kreps I, pp. 378–379. Remove one copy of an overcompensated type and divide its net
trade equally among everyone remaining. Taylor's theorem supplies strict improvement
for sufficiently large replicas. Feasibility permits disposal, as in the main chapter.
The construction adapts MWG Chapter 18 `DebreuScarfSpecial.lean` at commit `1d3b13b`.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Exact coalition arithmetic: all copies except one type `j` consume their original
bundles plus an equal share of that excluded consumer's net trade. -/
theorem differential_coalition_blocks [DecidableEq H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k) (j : H) {N : ℕ} (hN : 1 ≤ N)
    (hD : (N : ℝ) * Fintype.card H - 1 ≠ 0) {x : H → Fin k → ℝ}
    (hx : SociallyFeasible E x)
    (hm : ∀ h, x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ •
      (x j - E.endowment j) ∈ nonnegOrthant k)
    (hg : ∀ h, E.utility h (x h) < E.utility h
      (x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x j - E.endowment j))) :
    Blocks (replica E N) (fun _ => Empty.elim) (Finset.univ.erase (j, ⟨0, hN⟩))
      (typeAllocation x N) := by
  classical
  let S := Finset.univ.erase ((j, ⟨0, hN⟩) : H × Fin N)
  have hcoal : ∀ f : H → Fin k → ℝ, (∑ i ∈ S, f i.1) =
      ∑ h, ((N : ℝ) - if h = j then 1 else 0) • f h := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ (fun i : H × Fin N => f i.1)
      (Finset.mem_univ (j, ⟨0, hN⟩))
    have h2 : ∑ i : H × Fin N, f i.1 = (N : ℝ) • ∑ h, f h := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← h2, ← h1]
    change (∑ i ∈ S, f i.1) = _
    abel
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hH : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨j⟩
    have hHN : 1 ≤ Fintype.card H * N := Nat.mul_pos hH hN
    by_contra hn
    have he : Fintype.card H * N = 1 := by omega
    have he' : (Fintype.card H : ℝ) * N = 1 := by exact_mod_cast he
    exact hD (by nlinarith)
  let y : H → Fin k → ℝ := fun h => x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ •
    (x j - E.endowment j)
  obtain ⟨i₀, hi₀⟩ := hSne
  refine ⟨⟨i₀, hi₀⟩, (fun i => y i.1), ?_, fun i _ => (hg i.1).le, i₀, hi₀, hg i₀.1⟩
  apply (exchangeCoalitionFeasible_iff _ _ _).mpr
  refine ⟨fun i _ => (hX i.1).symm ▸ hm i.1, fun l => ?_⟩
  have hid := special_coalition_identity j N (x := x) (ω := E.endowment)
    (y := (∑ h, x h) - ∑ h, E.endowment h) (by abel) hD
  rw [← hcoal, ← hcoal] at hid
  have hid' := congrFun hid l
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hid'
  obtain ⟨z, _, hc⟩ := hx.2
  have hle : ∑ h, x h l ≤ ∑ h, E.endowment h l := by simpa using hc l
  have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    (sub_nonpos.mpr hle)
  change (∑ i ∈ S, y i.1 l) ≤ ∑ i ∈ S, E.endowment i.1 l
  dsimp only [y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linarith

/-- The literal large-replica blocking construction of pp. 378–379, derived from positive
directional derivatives and interior consumption, with no assumed improvement conclusion. -/
theorem differential_large_replica [DecidableEq H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    {x : H → Fin k → ℝ} (hx : SociallyFeasible E x) (hpos : ∀ h i, 0 < x h i)
    (j : H) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h, 0 < u' h (x j - E.endowment j)) :
    ∃ N : ℕ, ∃ hN : 1 ≤ N,
      Blocks (replica E N) (fun _ => Empty.elim) (Finset.univ.erase (j, ⟨0, hN⟩))
        (typeAllocation x N) := by
  classical
  have hTay := fun h => exercise_18_B_4 (hd h) (hg h)
  choose abar habar hgt using hTay
  have hne : (Finset.univ : Finset H).Nonempty := ⟨j, Finset.mem_univ _⟩
  let A := Finset.univ.inf' hne abar
  have hA0 : 0 < A := (Finset.lt_inf'_iff hne).mpr fun h _ => habar h
  have hAle : ∀ h, A ≤ abar h := fun h => Finset.inf'_le _ (Finset.mem_univ h)
  obtain ⟨N₀, hN₀⟩ := special_nonneg_eventually (ω := E.endowment) j hpos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / A)
  let N := max (max N₀ 2) (M + 2)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNM : M + 2 ≤ N := le_max_right _ _
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hDge : (N : ℝ) - 1 ≤ (N : ℝ) * Fintype.card H - 1 := by
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hNM' : (M : ℝ) + 2 ≤ N := by exact_mod_cast hNM
  have hD0 : 0 < (N : ℝ) * Fintype.card H - 1 := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hDA : ((N : ℝ) * Fintype.card H - 1)⁻¹ < A := by
    rw [inv_lt_comm₀ hD0 hA0]
    have : 1 / A = A⁻¹ := one_div A
    linarith
  refine ⟨N, le_trans one_le_two hN2,
    differential_coalition_blocks hX j (le_trans one_le_two hN2) hD0.ne' hx
      (hN₀ N (le_trans (le_max_left _ _) (le_max_left _ _))) (fun h => ?_)⟩
  exact hgt h _ (inv_pos.mpr hD0) (hDA.trans_le (hAle h))

/-- Every fixed direction remains feasible for a short interval at an interior bundle. -/
theorem interior_direction_feasible {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) (v : Fin k → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → x + t • v ∈ nonnegOrthant k := by
  have ho : IsOpen {t : ℝ | ∀ i, 0 < (x + t • v) i} := by
    have he : {t : ℝ | ∀ i, 0 < (x + t • v) i} =
        ⋂ i, {t : ℝ | 0 < (x + t • v) i} := by ext t; simp
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using hx)
  refine ⟨δ, hδ, fun t ht htd i => (hb ?_ i).le⟩
  simpa [Real.dist_eq, abs_of_pos ht] using htd

/-- At an interior budget optimum, the utility derivative annihilates every zero-cost direction. -/
theorem optimal_derivative_kernel {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) →L[ℝ] ℝ}
    {x p : Fin k → ℝ} (hd : HasFDerivAt u g x) (hx : ∀ i, 0 < x i)
    (ho : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x)
    {v : Fin k → ℝ} (hv : p ⬝ᵥ v = 0) : g v = 0 := by
  have hnonpos : ∀ w : Fin k → ℝ, p ⬝ᵥ w = 0 → g w ≤ 0 := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha, hgain⟩ := exercise_18_B_4 hd (lt_of_not_ge hn)
    obtain ⟨b, hb, hfeas⟩ := interior_direction_feasible hx w
    let t := min a b / 2
    have ht : 0 < t := half_pos (lt_min ha hb)
    have hta : t < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
    have htb : t < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
    have hcost : p ⬝ᵥ (x + t • w) ≤ p ⬝ᵥ x := by
      simp [dotProduct_add, dotProduct_smul, hw]
    exact (not_lt_of_ge (ho _ (hfeas t ht htb) hcost)) (hgain t ht hta)
  have h1 := hnonpos v hv
  have h2 := hnonpos (-v) (by simp [hv])
  rw [map_neg] at h2
  linarith

/-- Strictly positive marginal utilities force positive prices and the common-price
first-order condition at an interior optimum. No multiplier conclusion is assumed. -/
theorem interior_optimal_marginals {u : (Fin k → ℝ) → ℝ}
    {g : (Fin k → ℝ) →L[ℝ] ℝ} {x p : Fin k → ℝ} (j : Fin k)
    (hd : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hp : 0 ≤ p)
    (hg : ∀ i, 0 < g (Pi.single i 1))
    (ho : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    (∀ i, 0 < p i) ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ v, g v = μ * (p ⬝ᵥ v) := by
  have hpos : ∀ i, 0 < p i := by
    intro i
    by_contra hn
    have hi : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
    have hh := optimal_derivative_kernel hd hx ho (v := Pi.single i 1) (by simp [hi])
    linarith [hg i]
  refine ⟨hpos, g (Pi.single j 1) / p j, div_pos (hg j) (hpos j), fun v => ?_⟩
  have hz : p ⬝ᵥ (v - (p ⬝ᵥ v / p j) • Pi.single j 1) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      div_mul_cancel₀ _ (hpos j).ne', sub_self]
  have hh := optimal_derivative_kernel hd hx ho hz
  rw [map_sub, map_smul, smul_eq_mul] at hh
  calc g v = (p ⬝ᵥ v / p j) * g (Pi.single j 1) := sub_eq_zero.mp hh
    _ = (g (Pi.single j 1) / p j) * (p ⬝ᵥ v) := by ring

/-- Pareto efficiency, convex preferences and the chapter's regularity assumptions derive
common marginal-utility prices at an interior allocation. Multipliers and prices are outputs. -/
theorem efficient_common_marginals [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hconv : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hpe : ParetoEfficient E x) (hpos : ∀ h i, 0 < x h i)
    (j : Fin k) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h i, 0 < u' h (Pi.single i 1)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧
      (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) ∧
      (∀ h y, y ∈ E.consumption h → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
        E.utility h y ≤ E.utility h (x h)) ∧
      ∃ μ : H → ℝ, (∀ h, 0 < μ h) ∧ ∀ h v, u' h v = μ h * (p ⬝ᵥ v) := by
  obtain ⟨p, z, hpne, hp, _, _, _, hs, htotal⟩ :=
    efficient_supporting_prices (E := E) (fun f => nomatch f) hconv hu hpe
  have ho : ∀ h y, y ∈ E.consumption h → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
      E.utility h y ≤ E.utility h (x h) := by
    intro h y hy hb
    by_contra hn
    have hbetter : E.utility h (x h) < E.utility h y := lt_of_not_ge hn
    obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX h ▸ hc h) (hX h ▸ hy) hbetter
    have ham : a • y ∈ E.consumption h := by
      rw [hX h]
      exact fun i => mul_nonneg ha0.le ((hX h ▸ hy) i)
    have hv := hs h (a • y) ham hau
    have hcost := positive_bundle_value hp hpne (hpos h)
    rw [dotProduct_smul, smul_eq_mul] at hv
    nlinarith
  have hmarg : ∀ h, (∀ i, 0 < p i) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ v, u' h v = μ * (p ⬝ᵥ v) := by
    intro h
    exact interior_optimal_marginals j (hd h) (hpos h) hp (hg h)
      (fun y hy hb => ho h y ((hX h).symm ▸ hy) hb)
  have hprices := (hmarg (Classical.arbitrary H)).1
  choose μ hμ hrep using fun h => (hmarg h).2
  exact ⟨p, hprices, by simpa using htotal, ho, μ, hμ, hrep⟩

/-- **Differential alternative proof, pp. 378–379:** at an interior efficient allocation,
strictly positive marginal utilities and all replica-core constraints force the common
marginal-utility prices to support the original endowments. The excluded-consumer coalition
is constructed by `differential_large_replica`, not assumed. -/
theorem differential_core_convergence [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hconv : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hpe : ParetoEfficient E x) (hpos : ∀ h i, 0 < x h i)
    (j : Fin k) (u' : H → (Fin k → ℝ) →L[ℝ] ℝ)
    (hd : ∀ h, HasFDerivAt (E.utility h) (u' h) (x h))
    (hg : ∀ h i, 0 < u' h (Pi.single i 1))
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧ WalrasianEquilibrium E p x Empty.elim := by
  classical
  obtain ⟨p, hp, htotal, ho, μ, hμ, hrep⟩ :=
    efficient_common_marginals hX hc hconv hu hpe hpos j u' hd hg
  have hbud : ∀ h, p ⬝ᵥ x h ≤ p ⬝ᵥ E.endowment h := by
    intro h
    by_contra hn
    have hfav : 0 < p ⬝ᵥ (x h - E.endowment h) := by
      rw [dotProduct_sub]
      linarith
    have hgain : ∀ h', 0 < u' h' (x h - E.endowment h) := by
      intro h'
      rw [hrep]
      exact mul_pos (hμ h') hfav
    obtain ⟨N, hN, hb⟩ := differential_large_replica hX hpe.1 hpos h u' hd hgain
    exact (hx N hN).2 _ hb
  have hrev : ∀ h, p ⬝ᵥ E.endowment h ≤ p ⬝ᵥ x h :=
    budgets_of_aggregate hbud htotal.ge
  refine ⟨p, hp, hpe.1.1, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    simpa [wealth] using hbud h
  · intro h y hy hb
    apply ho h y hy
    exact (by simpa [wealth] using hb : p ⬝ᵥ y ≤ p ⬝ᵥ E.endowment h).trans (hrev h)
  · obtain ⟨z, _, hclear⟩ := hpe.1.2
    simpa using hclear

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An efficient allocation that no redistribution makes Walrasian

Kreps I, Problem 15.4, p. 384, and the qualification on p. 366. The two-good, two-consumer
exchange example has utilities `sqrt(x₁) + x₂` and `x₁`, total endowment `(1,1)` and
allocation `((0,1),(1,0))`. The construction follows MWG Figure 16.D.2 as previously
formalized in `QuasiExample.lean` at commit `1d3b13b`; proofs are adapted to Kreps's
inequality feasibility and arbitrary private endowment redistribution.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand

/-- The first consumer has an infinite right marginal utility for the first good at zero. -/
noncomputable def boundaryUtility (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0) + x 1

/-- A two-person pure-exchange economy with social endowment `(1,1)`. -/
noncomputable def quasiOnlyEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := ![boundaryUtility, fun x => x 0]
  endowment := ![![0, 1], ![1, 0]]
  endowment_mem := by intro h i; fin_cases h <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The Pareto-efficient boundary allocation under consideration. -/
def quasiOnlyAllocation : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

/-- The example satisfies the orthant, continuity and technology standing assumptions. -/
theorem quasiOnly_standing : Standing quasiOnlyEconomy := by
  refine ⟨fun _ => rfl, ?_, fun f => nomatch f⟩
  intro h
  fin_cases h
  · exact ((continuous_apply 0).sqrt.add (continuous_apply 1)).continuousOn
  · exact (continuous_apply 0).continuousOn

/-- Concavity of square roots on the nonnegative axis, proved directly by the square identity. -/
theorem sqrt_mixture_bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
  have hleft : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
  have hright := Real.sqrt_nonneg (a * x + b * y)
  have hr := Real.sq_sqrt (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hid : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 +
      a * b * (Real.sqrt x - Real.sqrt y) ^ 2 =
        (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) := by ring
  rw [hab, one_mul, Real.sq_sqrt hx, Real.sq_sqrt hy] at hid
  have hnonneg : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  have hsquare : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤
      (Real.sqrt (a * x + b * y)) ^ 2 := by linarith
  exact (sq_le_sq₀ hleft hright).mp hsquare

/-- Both consumers have concave, hence convex-represented preferences. -/
theorem quasiOnly_concave : ∀ h,
    ConcaveOn ℝ (nonnegOrthant 2) (quasiOnlyEconomy.utility h) := by
  intro h
  fin_cases h
  · refine ⟨convex_nonnegOrthant 2, ?_⟩
    intro x hx y hy a b ha hb hab
    have hs := sqrt_mixture_bound (hx 0) (hy 0) ha hb hab
    change a * (Real.sqrt (x 0) + x 1) + b * (Real.sqrt (y 0) + y 1) ≤
      Real.sqrt (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
    linarith
  · refine ⟨convex_nonnegOrthant 2, ?_⟩
    intro x hx y hy a b ha hb hab
    exact le_rfl

/-- Primitive convex preferences for the counterexample, matching Proposition 15.6. -/
theorem quasiOnly_convex_preferences : ∀ h,
    PrefConvex (quasiOnlyEconomy.consumption h) (utilityPref (quasiOnlyEconomy.utility h)) := by
  intro h x hx
  exact (quasiOnly_concave h).quasiconcaveOn (quasiOnlyEconomy.utility h x)

/-- Strictly increasing utility in one coordinate implies metric local insatiability. -/
theorem locallyInsatiable_of_coordinate {k : ℕ} {u : (Fin k → ℝ) → ℝ} (j : Fin k)
    (hu : ∀ x ∈ nonnegOrthant k, ∀ c : ℝ, 0 < c → u x < u (x + Pi.single j c)) :
    LocallyInsatiableOn (nonnegOrthant k) u := by
  intro x hx ε hε
  refine ⟨x + Pi.single j (ε / 2), ?_, ?_, hu x hx _ (half_pos hε)⟩
  · intro i
    by_cases hi : i = j
    · subst i; simp; linarith [hx j]
    · simpa [hi] using hx i
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε
    · simpa [hi] using hε

/-- Both consumers in the example are locally insatiable, including at the boundary. -/
theorem quasiOnly_locally_insatiable : ∀ h,
    LocallyInsatiableOn (quasiOnlyEconomy.consumption h) (quasiOnlyEconomy.utility h) := by
  intro h
  fin_cases h
  · apply locallyInsatiable_of_coordinate 1
    intro x hx c hc
    simp [quasiOnlyEconomy, boundaryUtility]
    linarith
  · apply locallyInsatiable_of_coordinate 0
    intro x hx c hc
    simpa [quasiOnlyEconomy] using hc

/-- The boundary allocation constructed for Problem 15.4 is feasible. -/
theorem quasiOnly_feasible : SociallyFeasible quasiOnlyEconomy quasiOnlyAllocation := by
  refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation]
  · intro i
    fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation, Fin.sum_univ_two]

/-- The boundary allocation is Pareto efficient: preserving the second consumer's first
good leaves no first good for the first consumer, who already has all the second good. -/
theorem quasiOnly_pareto : ParetoEfficient quasiOnlyEconomy quasiOnlyAllocation := by
  refine ⟨quasiOnly_feasible, fun y hy hd => ?_⟩
  obtain ⟨hym, z, hz, hc⟩ := hy
  obtain ⟨hw, h, hh⟩ := hd
  have hc0 := hc 0
  have hc1 := hc 1
  norm_num [quasiOnlyEconomy, Fin.sum_univ_two] at hc0 hc1
  have h10 : 1 ≤ y 1 0 := by simpa [quasiOnlyEconomy, quasiOnlyAllocation] using hw 1
  have h00 : y 0 0 = 0 := by linarith [hym 0 0]
  fin_cases h
  · simp [quasiOnlyEconomy, quasiOnlyAllocation, boundaryUtility, h00] at hh
    linarith [hym 1 1]
  · simp [quasiOnlyEconomy, quasiOnlyAllocation] at hh
    linarith [hym 0 0]

/-- Prices `(1,0)` support a genuine quasi-equilibrium at the boundary allocation. -/
theorem quasiOnly_quasi :
    QuasiEquilibrium quasiOnlyEconomy ![1, 0] quasiOnlyAllocation Empty.elim := by
  refine ⟨?_, quasiOnly_feasible.1, (fun f => nomatch f), (fun f => nomatch f), ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h 0
    norm_num at hh
  · intro h
    fin_cases h <;>
      norm_num [wealth, quasiOnlyEconomy, quasiOnlyAllocation, dotProduct, Fin.sum_univ_two]
  · intro h y hy hi
    fin_cases h
    · simpa [wealth, quasiOnlyEconomy, dotProduct, Fin.sum_univ_two] using hy 0
    · have hbetter : 1 < y 0 := by simpa [quasiOnlyEconomy, quasiOnlyAllocation] using hi
      simpa [wealth, quasiOnlyEconomy, dotProduct, Fin.sum_univ_two] using hbetter.le
  · intro i
    fin_cases i <;> norm_num [quasiOnlyEconomy, quasiOnlyAllocation, Fin.sum_univ_two]

/-- For every real price vector, a bundle better than `(0,1)` costs no more than `(0,1)`.
This is the obstruction that cannot be repaired by any redistribution of endowments. -/
theorem boundary_better_affordable (p : Fin 2 → ℝ) :
    ∃ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ ![0, 1] ∧
      boundaryUtility ![0, 1] < boundaryUtility y := by
  by_cases hp : p 1 ≤ 0
  · refine ⟨![0, 2], (fun i => by fin_cases i <;> norm_num), ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_two]
      linarith
    · norm_num [boundaryUtility]
  · have hp1 : 0 < p 1 := lt_of_not_ge hp
    let t := min 1 (p 1 / (4 * (|p 0| + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos hp1 (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htbound : t ≤ p 1 / (4 * (|p 0| + 1)) := min_le_right _ _
    have hprod : p 0 * t < p 1 / 2 := by
      calc p 0 * t ≤ |p 0| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
        _ ≤ |p 0| * (p 1 / (4 * (|p 0| + 1))) :=
          mul_le_mul_of_nonneg_left htbound (abs_nonneg _)
        _ < p 1 / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg (p 0)]
    refine ⟨![t ^ 2, 1 - t / 2], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ t ^ 2; positivity
      · change 0 ≤ 1 - t / 2; linarith
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hm := mul_lt_mul_of_pos_right hprod ht0
      nlinarith
    · simp only [boundaryUtility, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_zero]
      rw [Real.sqrt_sq ht0.le]
      linarith

/-- **Problem 15.4:** no redistribution of endowments can make this efficient allocation
Walrasian; the conclusion even allows arbitrary new wealth and arbitrary real prices. -/
theorem problem_15_4_no_redistribution (E' : Economy (Fin 2) Empty 2)
    (hX : E'.consumption = quasiOnlyEconomy.consumption)
    (hu : E'.utility = quasiOnlyEconomy.utility) (p : Fin 2 → ℝ) (z : Empty → Fin 2 → ℝ) :
    ¬ WalrasianEquilibrium E' p quasiOnlyAllocation z := by
  intro he
  obtain ⟨y, hy, hcost, hbetter⟩ := boundary_better_affordable p
  have hmem : y ∈ E'.consumption 0 := by rw [hX]; exact hy
  have hb : p ⬝ᵥ y ≤ wealth E' p z 0 := hcost.trans (he.budget 0)
  have ho := he.consumer_optimal 0 y hmem hb
  rw [hu] at ho
  exact (not_lt_of_ge ho) hbetter

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-consumer core in an Edgeworth box

Kreps I, pp. 367, 370, interpreting Figure 14.2(b). For nondecreasing preferences,
the core is exactly the efficient set between the two endowment indifference curves.
The figure supplies no numerical utility formula, so the criterion is stated generally.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

variable {k : ℕ}

/-- Singleton coalitions cannot block an individually rational allocation when disposal
cannot improve on their own endowment. -/
theorem singleton_not_blocks {E : Economy (Fin 2) Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k))
    {x : Fin 2 → Fin k → ℝ} (hir : ∀ h, E.utility h (E.endowment h) ≤ E.utility h (x h))
    (h : Fin 2) : ¬ Blocks E (fun _ => Empty.elim) {h} x := by
  rintro ⟨_, y, hy, _, j, hj, hb⟩
  have heq : j = h := Finset.mem_singleton.mp hj
  subst j
  have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
  have hle : y h ≤ E.endowment h := by intro i; simpa using hy'.2 i
  have hv := hm h (hX h ▸ hy'.1 h (by simp)) (hX h ▸ E.endowment_mem h) hle
  exact (not_lt_of_ge (hv.trans (hir h))) hb

/-- The exact mathematical content of the shaded core segment in Figure 14.2(b):
efficiency plus both endowment utility lower bounds, under nondecreasing preferences. -/
theorem twoConsumer_core_iff {E : Economy (Fin 2) Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k)) (x : Fin 2 → Fin k → ℝ) :
    ExchangeCore E x ↔ ParetoEfficient E x ∧
      ∀ h, E.utility h (E.endowment h) ≤ E.utility h (x h) := by
  constructor
  · intro hx
    exact ⟨exchangeCore_pareto hx, exchangeCore_individuallyRational hx⟩
  · rintro ⟨hpe, hir⟩
    refine ⟨hpe.1, fun S hb => ?_⟩
    have hS : S = Finset.univ ∨ S = {0} ∨ S = {1} := by
      obtain ⟨j, hj⟩ := hb.1
      fin_cases j
      · change 0 ∈ S at hj
        by_cases h1 : 1 ∈ S
        · left; ext h; fin_cases h <;> simp [hj, h1]
        · right; left; ext h; fin_cases h <;> simp [hj, h1]
      · change 1 ∈ S at hj
        by_cases h0 : 0 ∈ S
        · left; ext h; fin_cases h <;> simp [hj, h0]
        · right; right; ext h; fin_cases h <;> simp [hj, h0]
    rcases hS with rfl | rfl | rfl
    · obtain ⟨_, y, hy, hw, j, hj, hs⟩ := hb
      have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
      apply hpe.2 y ⟨fun h => hy'.1 h (Finset.mem_univ _), Empty.elim,
        (fun f => nomatch f), by simpa using hy'.2⟩
      exact ⟨fun h => hw h (Finset.mem_univ _), j, hs⟩
    · exact singleton_not_blocks hX hm hir 0 hb
    · exact singleton_not_blocks hX hm hir 1 hb

/-- The boundary example has nondecreasing preferences for both consumers. -/
theorem quasiOnly_monotone : ∀ h,
    MonotoneOn (quasiOnlyEconomy.utility h) (nonnegOrthant 2) := by
  intro h a ha b hb hab
  fin_cases h
  · exact add_le_add (Real.sqrt_le_sqrt (hab 0)) (hab 1)
  · exact hab 0

/-- An explicit non-equilibrium core point, validating the strict distinction made on p. 370. -/
theorem core_need_not_be_walrasian :
    ExchangeCore quasiOnlyEconomy quasiOnlyAllocation ∧
      ∀ p : Fin 2 → ℝ, ¬ WalrasianEquilibrium quasiOnlyEconomy p
        quasiOnlyAllocation Empty.elim := by
  refine ⟨(twoConsumer_core_iff (fun _ => rfl) quasiOnly_monotone _).mpr
    ⟨quasiOnly_pareto, fun h => le_rfl⟩, fun p => ?_⟩
  exact problem_15_4_no_redistribution quasiOnlyEconomy rfl rfl p Empty.elim

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lindahl equilibrium with consumption externalities

Kreps I, Section 15.5 and Proposition 15.13, pp. 380–383.
Each consumer chooses the entire activity plan. The printed budget evaluates firm profits
and transfer receipts at that candidate plan. Summing these budgets cancels all transfers.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- A full activity plan records everyone's consumption and every firm's production. -/
abbrev ActivityPlan (H F : Type*) (k : ℕ) := (H → Fin k → ℝ) × (F → Fin k → ℝ)

/-- Individual consumption and technological feasibility, before aggregate market clearing. -/
def AdmissiblePlan (E : Economy H F k) : Set (ActivityPlan H F k) :=
  {v | (∀ h, v.1 h ∈ E.consumption h) ∧ ∀ f, v.2 f ∈ E.production f}

/-- A socially feasible activity plan additionally respects the aggregate resource inequality. -/
def FeasiblePlan (E : Economy H F k) (v : ActivityPlan H F k) : Prop :=
  v ∈ AdmissiblePlan E ∧
    ∀ i, ∑ h, v.1 h i ≤ (∑ h, E.endowment h i) + ∑ f, v.2 f i

/-- A firm's profit net of its transfer payments to consumers, p. 381. -/
noncomputable def lindahlProfit (p : Fin k → ℝ) (q : F → H → Fin k → ℝ)
    (f : F) (z : Fin k → ℝ) : ℝ := p ⬝ᵥ z - ∑ h, q f h ⬝ᵥ z

/-- Consumer `h`'s printed Lindahl budget, moved to the left-hand side. Nonpositive
balance means affordability. Self-transfers are excluded as in the book. -/
noncomputable def lindahlBalance (E : Economy H F k) (p : Fin k → ℝ)
    (q : F → H → Fin k → ℝ) (r : H → H → Fin k → ℝ)
    (h : H) (v : ActivityPlan H F k) : ℝ := by
  classical
  exact p ⬝ᵥ v.1 h + (∑ j, if j = h then 0 else r h j ⬝ᵥ v.1 h) -
    p ⬝ᵥ E.endowment h - (∑ f, E.share h f * lindahlProfit p q f (v.2 f)) -
      (∑ f, q f h ⬝ᵥ v.2 f) - ∑ j, if j = h then 0 else r j h ⬝ᵥ v.1 j

variable (E : Economy H F k) (u : H → ActivityPlan H F k → ℝ) (p : Fin k → ℝ)
  (q : F → H → Fin k → ℝ) (r : H → H → Fin k → ℝ) (v : ActivityPlan H F k)

/-- Lindahl equilibrium: consumers agree on their optimal full activity plan, firms maximize
net profits, and physical markets clear with disposal, p. 382. -/
structure LindahlEquilibrium : Prop where
  /-- Agreed consumption and production plans are admissible and jointly feasible. -/
  feasible : FeasiblePlan E v
  /-- Each consumer can afford the agreed full activity plan. -/
  budget : ∀ h, lindahlBalance E p q r h v ≤ 0
  /-- Each consumer chooses the full vector, rather than only her own consumption. -/
  optimal : ∀ h w, w ∈ AdmissiblePlan E → lindahlBalance E p q r h w ≤ 0 → u h w ≤ u h v
  /-- Each firm maximizes its profit net of transfers. -/
  firm_optimal : ∀ f z, z ∈ E.production f →
    lindahlProfit p q f z ≤ lindahlProfit p q f (v.2 f)

variable {E u p q r v}

/-- Local insatiability of utilities on the full individually admissible activity space. -/
def PlanLocallyInsatiable (E : Economy H F k) (u : ActivityPlan H F k → ℝ) : Prop :=
  ∀ v ∈ AdmissiblePlan E, ∀ ε > 0, ∃ w ∈ AdmissiblePlan E, dist w v < ε ∧ u v < u w

/-- All transfer-budget balances are continuous affine functions of the full activity plan. -/
theorem continuous_lindahlBalance (E : Economy H F k) (p q r) (h : H) :
    Continuous (lindahlBalance E p q r h) := by
  classical
  have hout : Continuous (fun v : ActivityPlan H F k =>
      ∑ j, if j = h then (0 : ℝ) else r h j ⬝ᵥ v.1 h) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j = h <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  have hin : Continuous (fun v : ActivityPlan H F k =>
      ∑ j, if j = h then (0 : ℝ) else r j h ⬝ᵥ v.1 j) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j = h <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  unfold lindahlBalance lindahlProfit
  fun_prop

/-- Bilateral consumer transfers cancel on summation, even with arbitrary signed prices. -/
theorem lindahl_consumer_transfers_cancel [DecidableEq H] (r : H → H → Fin k → ℝ) (x : H → Fin k
    → ℝ) :
    (∑ h, ∑ j, if j = h then 0 else r h j ⬝ᵥ x h) =
      ∑ h, ∑ j, if j = h then 0 else r j h ⬝ᵥ x j := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : h = j
  · simp [hj]
  · simp [hj, Ne.symm hj]

/-- The aggregate Lindahl budget reduces exactly to the physical resource-value deficit. -/
theorem sum_lindahlBalance (E : Economy H F k) (p q r) (v : ActivityPlan H F k) :
    (∑ h, lindahlBalance E p q r h v) =
      (∑ h, p ⬝ᵥ v.1 h) - (∑ h, p ⬝ᵥ E.endowment h) - ∑ f, p ⬝ᵥ v.2 f := by
  classical
  have hshare : (∑ h, ∑ f, E.share h f * lindahlProfit p q f (v.2 f)) =
      ∑ f, lindahlProfit p q f (v.2 f) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul, E.share_sum, one_mul]
  simp only [lindahlBalance, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hshare, lindahl_consumer_transfers_cancel]
  simp only [lindahlProfit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun h f => q f h ⬝ᵥ v.2 f)]
  ring

/-- A plan weakly preferred by a locally insatiable consumer has nonnegative budget balance. -/
theorem lindahl_weakly_preferred_balance {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) {h : H}
    (hu : PlanLocallyInsatiable E (u h)) {w : ActivityPlan H F k}
    (hw : w ∈ AdmissiblePlan E) (hworse : u h v ≤ u h w) :
    0 ≤ lindahlBalance E p q r h w := by
  by_contra hn
  have ho : IsOpen {a | lindahlBalance E p q r h a < 0} :=
    isOpen_lt (continuous_lindahlBalance E p q r h) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho w (lt_of_not_ge hn)
  obtain ⟨a, ha, hd, hi⟩ := hu w hw ε hε
  exact (not_lt_of_ge (he.optimal h a ha (hb hd).le)) (hworse.trans_lt hi)

/-- A strictly preferred full activity plan is strictly unaffordable. -/
theorem lindahl_strictly_preferred_balance {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) {h : H} {w : ActivityPlan H F k}
    (hw : w ∈ AdmissiblePlan E) (hi : u h v < u h w) :
    0 < lindahlBalance E p q r h w := by
  by_contra hn
  exact (not_lt_of_ge (he.optimal h w hw (le_of_not_gt hn))) hi

/-- **Proposition 15.13:** nonnegative-price Lindahl equilibrium is Pareto efficient among
all socially feasible activity plans, even when utility depends on everyone else's activities. -/
theorem proposition_15_13 {E : Economy H F k} {u p q r v}
    (he : LindahlEquilibrium E u p q r v) (hp : 0 ≤ p)
    (hu : ∀ h, PlanLocallyInsatiable E (u h)) :
    FeasiblePlan E v ∧ ∀ w, FeasiblePlan E w →
      ¬ ((∀ h, u h v ≤ u h w) ∧ ∃ h, u h v < u h w) := by
  refine ⟨he.feasible, fun w hw hd => ?_⟩
  obtain ⟨hworse, h, hbetter⟩ := hd
  have hsum : 0 < ∑ h, lindahlBalance E p q r h w := by
    exact Finset.sum_pos' (fun h _ => lindahl_weakly_preferred_balance he (hu h) hw.1
      (hworse h)) ⟨h, Finset.mem_univ h, lindahl_strictly_preferred_balance he hw.1 hbetter⟩
  rw [sum_lindahlBalance] at hsum
  have hphysical : (∑ h, w.1 h) ≤ (∑ h, E.endowment h) + ∑ f, w.2 f := by
    intro i
    simpa using hw.2 i
  have hvalue := dot_mono hp hphysical
  simp only [dotProduct_add, dotProduct_sum] at hvalue
  linarith

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supporting inequalities for logarithmic utilities

Elementary analytic prerequisites for the literal externality economy of Kreps I,
Problem 15.11, p. 385. The inequalities include boundary consumption at zero.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators

/-- The tangent-line bound for logarithmic utility, at arbitrary positive arguments. -/
theorem log_tangent_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- Logarithmic utility is strictly below its tangent except at the point of tangency. -/
theorem log_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    Real.log b - Real.log a < (b - a) / a := by
  have hdiv : b / a ≠ 1 := by intro he; exact hne ((div_eq_one_iff_eq ha.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- A nonpositive gradient value is sufficient for maximizing a weighted logarithmic sum. -/
theorem weighted_log_support {I : Type*} [Fintype I] (w a b : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hlin : ∑ i, (w i / a i) * (b i - a i) ≤ 0) :
    (∑ i, w i * Real.log (b i)) ≤ ∑ i, w i * Real.log (a i) := by
  have hbound : ∑ i, w i * (Real.log (b i) - Real.log (a i)) ≤
      ∑ i, (w i / a i) * (b i - a i) := by
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (log_tangent_bound (ha i) (hb i)) (hw i) using 1
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hbound hlin
  linarith

/-- If a positive-weight argument changes, the weighted logarithmic support is strict. -/
theorem weighted_log_support_strict {I : Type*} [Fintype I] (w a b : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hlin : ∑ i, (w i / a i) * (b i - a i) ≤ 0)
    (hne : ∃ i, 0 < w i ∧ b i ≠ a i) :
    (∑ i, w i * Real.log (b i)) < ∑ i, w i * Real.log (a i) := by
  obtain ⟨j, hwj, hj⟩ := hne
  have hbound : ∑ i, w i * (Real.log (b i) - Real.log (a i)) <
      ∑ i, (w i / a i) * (b i - a i) := by
    apply Finset.sum_lt_sum
    · intro i _
      convert mul_le_mul_of_nonneg_left (log_tangent_bound (ha i) (hb i)) (hw i) using 1
      ring
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      convert mul_lt_mul_of_pos_left (log_tangent_strict (ha j) (hb j) hj) hwj using 1
      ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hbound hlin
  linarith

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal logarithmic externality economy

Kreps I, Problem 15.11, p. 385. Alice owns `(4,0)`, Bob owns `(0,4)`, and Bob receives
the additional utility `0.5 log(1 + Alice's first-good consumption)`.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Own-consumption logarithmic utility, common to Alice and Bob. -/
noncomputable def ownUtility (x : Fin 2 → ℝ) : ℝ :=
  Real.log (x 0 + 1) + Real.log (x 1 + 1)

/-- The exchange primitives; the external term is specified separately on full activity plans. -/
noncomputable def economy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := fun _ => ownUtility
  endowment := ![![4, 0], ![0, 4]]
  endowment_mem := by intro h i; fin_cases h <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The exact full-allocation utility functions in the exercise. -/
noncomputable def utility (h : Fin 2) (x : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ownUtility (x h) + if h = 1 then (1 / 2) * Real.log (x 0 0 + 1) else 0

/-- Full activity-plan utility, in the chapter's Lindahl interface. -/
noncomputable def planUtility (h : Fin 2) (v : ActivityPlan (Fin 2) Empty 2) : ℝ :=
  utility h v.1

/-- The only economically relevant consumer transfer: Alice pays Bob `r` per unit of good 1. -/
def transfers (r : ℝ) (h j : Fin 2) : Fin 2 → ℝ :=
  if h = 0 ∧ j = 1 then ![r, 0] else 0

/-- Alice's literal Lindahl budget, with the first ordinary price normalized to one. -/
theorem alice_balance (p r : ℝ) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim (transfers r) 0 v =
      (1 + r) * v.1 0 0 + p * v.1 0 1 - 4 := by
  simp [lindahlBalance, economy, transfers, dotProduct, Fin.sum_univ_two]
  ring

/-- Bob's literal Lindahl budget; the transfer is evaluated at his proposed Alice consumption. -/
theorem bob_balance (p r : ℝ) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim (transfers r) 1 v =
      v.1 1 0 + p * v.1 1 1 - 4 * p - r * v.1 0 0 := by
  simp [lindahlBalance, economy, transfers, dotProduct, Fin.sum_univ_two]
  ring

/-- An allocation with no disposal is specified by Alice's two coordinates. -/
def splitAllocation (a b : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![a, b], ![4 - a, 4 - b]]

/-- The split allocation is feasible exactly on the Edgeworth box `[0,4]²`. -/
theorem split_feasible {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 4)
    (hb : b ∈ Set.Icc (0 : ℝ) 4) :
    FeasiblePlan economy (splitAllocation a b, Empty.elim) := by
  refine ⟨⟨?_, fun f => nomatch f⟩, ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> simp [splitAllocation] <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro i
    fin_cases i <;> simp [economy, splitAllocation, Fin.sum_univ_two]

/-- Taking the other consumer's bundle as fixed cancels Bob's external utility term. -/
theorem own_choice_comparison (h : Fin 2) (x : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    utility h (Function.update x h y) ≤ utility h x ↔ ownUtility y ≤ ownUtility (x h) := by
  fin_cases h <;> simp [utility]

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Boundary-inclusive logarithmic planning

The one-dimensional maximization used twice in Kreps I, Problem 15.11(a), p. 385.
Clipping the unconstrained optimum records all boundary cases exactly.
-/

namespace Kreps.EfficiencyAndCore

/-- Allocate four units between two agents with logarithmic welfare weights `A` and `B`. -/
noncomputable def logPlanner (A B : ℝ) : ℝ := max 0 (min 4 ((5 * A - B) / (A + B)))

/-- Every clipped planner coordinate belongs to the closed resource interval. -/
theorem logPlanner_bounds (A B : ℝ) : logPlanner A B ∈ Set.Icc (0 : ℝ) 4 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The planner's gradient points outside the interval at a boundary and vanishes inside. -/
theorem logPlanner_support {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    (A / (logPlanner A B + 1) - B / (5 - logPlanner A B)) *
      (s - logPlanner A B) ≤ 0 := by
  let t := (5 * A - B) / (A + B)
  have ht : t * (A + B) = 5 * A - B := div_mul_cancel₀ _ hAB.ne'
  by_cases hlo : t ≤ 0
  · have he : logPlanner A B = 0 := max_eq_left ((min_le_right _ _).trans hlo)
    rw [he]
    have hh : 5 * A ≤ B := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hlo hAB.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num; linarith) (by linarith [hs.1])
  by_cases hhi : 4 ≤ t
  · have he : logPlanner A B = 4 := by
      unfold logPlanner
      rw [min_eq_left hhi, max_eq_right (by norm_num)]
    rw [he]
    have hh : 5 * B ≤ A := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num; linarith) (by linarith [hs.2])
  · have ht0 : 0 < t := lt_of_not_ge hlo
    have ht4 : t < 4 := lt_of_not_ge hhi
    have he : logPlanner A B = t := by
      unfold logPlanner
      rw [min_eq_right ht4.le, max_eq_right ht0.le]
    rw [he]
    have hg : A / (t + 1) - B / (5 - t) = 0 := by
      have h1 : t + 1 ≠ 0 := by linarith
      have h2 : 5 - t ≠ 0 := by linarith
      field_simp
      nlinarith
    rw [hg, zero_mul]

/-- Every feasible coordinate has no higher logarithmic weighted welfare. -/
theorem logPlanner_max {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    A * Real.log (s + 1) + B * Real.log (5 - s) ≤
      A * Real.log (logPlanner A B + 1) + B * Real.log (5 - logPlanner A B) := by
  have ht := logPlanner_bounds A B
  have hh := weighted_log_support (I := Fin 2) ![A, B]
    ![logPlanner A B + 1, 5 - logPlanner A B] ![s + 1, 5 - s]
    (by intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> assumption)
    (by intro i; fin_cases i <;> simp <;> linarith [ht.1, ht.2])
    (by intro i; fin_cases i <;> simp <;> linarith [hs.1, hs.2])
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [logPlanner_support hA hB hAB hs])
  simpa [Fin.sum_univ_two] using hh

/-- The optimum is unique, including when exactly one welfare weight is zero. -/
theorem logPlanner_strict {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) (hne : s ≠ logPlanner A B) :
    A * Real.log (s + 1) + B * Real.log (5 - s) <
      A * Real.log (logPlanner A B + 1) + B * Real.log (5 - logPlanner A B) := by
  have ht := logPlanner_bounds A B
  have hh := weighted_log_support_strict (I := Fin 2) ![A, B]
    ![logPlanner A B + 1, 5 - logPlanner A B] ![s + 1, 5 - s]
    (by intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> assumption)
    (by intro i; fin_cases i <;> simp <;> linarith [ht.1, ht.2])
    (by intro i; fin_cases i <;> simp <;> linarith [hs.1, hs.2])
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [logPlanner_support hA hB hAB hs])
    (by
      by_cases hp : 0 < A
      · exact ⟨0, hp, by simpa using hne⟩
      · refine ⟨1, (show 0 < B by linarith), ?_⟩
        simpa using hne)
  simpa [Fin.sum_univ_two] using hh

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supporting welfare weights

Selected proofs adapted from Chapter 8 ParetoSeparation, itself attributed to MWG
Chapter 16 at commit 1d3b13b. Chapter 8 source revision:
`5fcb2da8a5aa77fa9ddbe703e49a407ff5e3c55d`. Used for Problem 15.11, p. 385.
-/

namespace Kreps.EfficiencyAndCore.UtilitySeparation

variable {ι : Type*} [Fintype ι]

/-- **Section 16.E** (MWG, p. 559). The Pareto frontier `UP`: the points of `U` not weakly
dominated, with a strict improvement, by another point of `U`. -/
def paretoFrontier (U : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {v | v ∈ U ∧ ¬ ∃ v' ∈ U, (∀ i, v i ≤ v' i) ∧ ∃ i, v i < v' i}

/-- **Proposition 16.E.2** (MWG, p. 560), first part. If `u*` maximizes `λ·u` on `U` for some
`λ ≫ 0`, then `u* ∈ UP`. -/
theorem proposition_16_E_2_i {U : Set (ι → ℝ)} {lam us : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hus : us ∈ U) (hmax : ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * us i) :
    us ∈ paretoFrontier U := by
  refine ⟨hus, ?_⟩
  rintro ⟨v, hv, hle, i, hlt⟩
  have := Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (hlam k).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hlam i)⟩
  linarith [hmax v hv]

/-- A continuous linear functional on `ℝ^I` is a weighted sum of the coordinates. -/
theorem strongDual_apply_eq_sum [DecidableEq ι] (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A feasible utility vector with no strict improvement for every household admits
nonnegative nonzero supporting weights. Adapted from MWG Proposition 16.E.2's proof. -/
theorem weak_frontier_support {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    (hdown : ∀ v ∈ U, ∀ w, w ≤ v → w ∈ U) {ub : ι → ℝ} (hub : ub ∈ U)
    (hweak : ¬∃ v ∈ U, ∀ i, ub i < v i) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * ub i := by
  classical
  set O : Set (ι → ℝ) := {v | ∀ i, ub i < v i} with hO
  have hOopen : IsOpen O := by
    have : O = ⋂ i, {v : ι → ℝ | ub i < v i} := by ext v; simp [hO]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hOconv : Convex ℝ O := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx i; have h2 := hy i
    have : ub i = a * ub i + b * ub i := by rw [← add_mul, hab, one_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using h2
  have hdisj : Disjoint O U := by
    rw [Set.disjoint_left]
    intro v hvO hvU
    exact hweak ⟨v, hvU, hvO⟩
  obtain ⟨f, s, hfO, hfU⟩ := geometric_hahn_banach_open hOconv hOopen hU hdisj
  set lam : ι → ℝ := fun i => -f (Pi.single i 1) with hlam
  have hf : ∀ v, f v = -∑ i, lam i * v i := fun v => by
    rw [strongDual_apply_eq_sum]
    simp [hlam, Finset.sum_neg_distrib]
  -- `λ·v ≤ -s` on `U` and `λ·ū ≥ -s`
  have hU' : ∀ v ∈ U, ∑ i, lam i * v i ≤ -s := fun v hv => by
    have := hfU v hv
    rw [hf] at this
    linarith
  have hub' : -s ≤ ∑ i, lam i * ub i := by
    by_contra hlt
    push Not at hlt
    set S := ∑ i, |lam i| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    set ε := (-s - ∑ i, lam i * ub i) / (S + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem : (fun i => ub i + ε) ∈ O := fun i => by simp; linarith
    have h1 := hfO _ hmem
    rw [hf] at h1
    have h2 : ∑ i, lam i * (ub i + ε) ≤ ∑ i, lam i * ub i + ε * S := by
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := le_abs_self (lam i)
      nlinarith
    have h3 : ε * S < -s - ∑ i, lam i * ub i := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨lam, fun i => ?_, ?_, fun v hv => (hU' v hv).trans hub'⟩
  · by_contra hneg
    push Not at hneg
    have hmem := hdown ub hub (ub - (Pi.single i 1 : ι → ℝ)) (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk])
    have := hU' _ hmem
    have hcalc : ∑ k, lam k * (ub - (Pi.single i 1 : ι → ℝ)) k = ∑ k, lam k * ub k - lam i := by
      simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hcalc] at this
    linarith
  · intro h0
    have := hfU ub hub
    have h2 := hfO (fun i => ub i + 1) (fun i => by simp)
    rw [hf] at this h2
    simp [h0] at this h2
    linarith

/-- **Proposition 16.E.2** (MWG, p. 560), supporting weights for every Pareto frontier point. -/
theorem proposition_16_E_2_ii [Nonempty ι] {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    (hdown : ∀ v ∈ U, ∀ w, w ≤ v → w ∈ U) {ub : ι → ℝ} (hub : ub ∈ paretoFrontier U) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * ub i := by
  apply weak_frontier_support hU hdown hub.1
  rintro ⟨v, hv, hstrict⟩
  exact hub.2 ⟨v, hv, fun i => (hstrict i).le, Classical.arbitrary ι, hstrict _⟩

end Kreps.EfficiencyAndCore.UtilitySeparation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The complete efficient set of the logarithmic externality economy

Kreps I, Problem 15.11(a), p. 385. Welfare weights include both endpoints. The supporting
weights argument adapts Chapter 8 Proposition 8.10; clipped rational formulas give allocations.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open scoped BigOperators

/-- Full allocation feasibility in the literal two-person exchange economy. -/
def feasibleSet : Set (Fin 2 → Fin 2 → ℝ) :=
  {x | FeasiblePlan economy (x, Empty.elim)}

/-- Pareto efficiency evaluates each person's entire-allocation utility. -/
def Efficient (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  x ∈ feasibleSet ∧ ∀ y ∈ feasibleSet,
    ¬ ((∀ h, utility h x ≤ utility h y) ∧ ∃ h, utility h x < utility h y)

/-- The exchange resource set is convex, including possible disposal. -/
theorem feasible_convex : Convex ℝ feasibleSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨?_, fun f => nomatch f⟩, ?_⟩
  · intro h i
    exact add_nonneg (mul_nonneg ha (hx.1.1 h i)) (mul_nonneg hb (hy.1.1 h i))
  · intro i
    have hxi := hx.2 i
    have hyi := hy.2 i
    fin_cases i <;> simp [economy, Fin.sum_univ_two] at hxi hyi ⊢ <;>
      nlinarith [mul_le_mul_of_nonneg_left hxi ha, mul_le_mul_of_nonneg_left hyi hb]

/-- Concavity of `log(1+x)` on the nonnegative half-line, in scalar coordinates. -/
theorem log_mix {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log (x + 1) + b * Real.log (y + 1) ≤ Real.log (a * x + b * y + 1) := by
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show 0 < x + 1 by linarith) (show 0 < y + 1 by linarith) ha hb hab
  have he : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by nlinarith
  simpa only [smul_eq_mul, he] using hh

/-- Both literal utilities are concave on the full feasible set. -/
theorem utility_concave (h : Fin 2) : ConcaveOn ℝ feasibleSet (utility h) := by
  refine ⟨feasible_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have h00 := log_mix (hx.1.1 0 0) (hy.1.1 0 0) ha hb hab
  have h01 := log_mix (hx.1.1 0 1) (hy.1.1 0 1) ha hb hab
  have h10 := log_mix (hx.1.1 1 0) (hy.1.1 1 0) ha hb hab
  have h11 := log_mix (hx.1.1 1 1) (hy.1.1 1 1) ha hb hab
  fin_cases h <;> simp [utility, ownUtility] <;> nlinarith

/-- Every efficient allocation admits nonnegative nonzero supporting welfare weights.
This is the Chapter 8 supporting-weights proof specialized to the literal externalities. -/
theorem efficient_weights {x : Fin 2 → Fin 2 → ℝ} (hx : Efficient x) :
    ∃ w : Fin 2 → ℝ, (∀ h, 0 ≤ w h) ∧ w ≠ 0 ∧
      ∀ y ∈ feasibleSet, ∑ h, w h * utility h y ≤ ∑ h, w h * utility h x := by
  let U : Set (Fin 2 → ℝ) := {v | ∃ y ∈ feasibleSet, ∀ h, v h ≤ utility h y}
  have hU : Convex ℝ U := by
    rintro v ⟨y, hy, hv⟩ w ⟨z, hz, hw⟩ a b ha hb hab
    refine ⟨a • y + b • z, feasible_convex hy hz ha hb hab, fun i => ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv i) ha)
      (mul_le_mul_of_nonneg_left (hw i) hb)).trans ((utility_concave i).2 hy hz ha hb hab)
  have hfront : (fun h => utility h x) ∈ UtilitySeparation.paretoFrontier U := by
    refine ⟨⟨x, hx.1, fun _ => le_rfl⟩, ?_⟩
    rintro ⟨v, ⟨y, hy, hv⟩, hw, h, hh⟩
    exact hx.2 y hy ⟨fun i => (hw i).trans (hv i), h, hh.trans_le (hv h)⟩
  obtain ⟨w, hw, hne, hmax⟩ := UtilitySeparation.proposition_16_E_2_ii hU
    (by rintro v ⟨y, hy, hv⟩ z hz; exact ⟨y, hy, fun i => (hz i).trans (hv i)⟩) hfront
  exact ⟨w, hw, hne, fun y hy => hmax _ ⟨y, hy, fun _ => le_rfl⟩⟩

/-- Alice's two planner coordinates, including every zero-weight boundary case. -/
noncomputable def plannerAllocation (A B : ℝ) : Fin 2 → Fin 2 → ℝ :=
  splitAllocation (logPlanner (A + B / 2) B) (logPlanner A B)

/-- The two-person planner formula is always physically feasible. -/
theorem planner_feasible (A B : ℝ) : plannerAllocation A B ∈ feasibleSet :=
  split_feasible (logPlanner_bounds _ _) (logPlanner_bounds _ _)

/-- A feasible allocation's first consumer coordinates belong to the Edgeworth box. -/
theorem feasible_alice_bounds {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) :
    x 0 0 ∈ Set.Icc (0 : ℝ) 4 ∧ x 0 1 ∈ Set.Icc (0 : ℝ) 4 := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1
  exact ⟨⟨hx.1.1 0 0, by linarith [hx.1.1 1 0]⟩,
    ⟨hx.1.1 0 1, by linarith [hx.1.1 1 1]⟩⟩

/-- Filling Bob's unused resources weakly raises his utility and leaves Alice unchanged. -/
theorem fill_disposal {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) (h : Fin 2) :
    utility h x ≤ utility h (splitAllocation (x 0 0) (x 0 1)) := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1
  have hl0 := Real.log_le_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
    (show x 1 0 + 1 ≤ 4 - x 0 0 + 1 by linarith)
  have hl1 := Real.log_le_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
    (show x 1 1 + 1 ≤ 4 - x 0 1 + 1 by linarith)
  fin_cases h <;> simp [utility, ownUtility, splitAllocation]
  linarith

/-- Welfare on a split allocation separates into the two scalar planning problems. -/
theorem split_welfare (A B a b : ℝ) :
    A * utility 0 (splitAllocation a b) + B * utility 1 (splitAllocation a b) =
      ((A + B / 2) * Real.log (a + 1) + B * Real.log (5 - a)) +
        (A * Real.log (b + 1) + B * Real.log (5 - b)) := by
  have ha : 4 - a + 1 = 5 - a := by ring
  have hb : 4 - b + 1 = 5 - b := by ring
  simp [utility, ownUtility, splitAllocation, ha, hb]
  ring

/-- The clipped planner maximizes every nonnegative nonzero weighted welfare sum. -/
theorem planner_max {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) :
    A * utility 0 x + B * utility 1 x ≤
      A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) := by
  have hs := feasible_alice_bounds hx
  have h0 := logPlanner_max (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < (A + B / 2) + B by linarith) hs.1
  have h1 := logPlanner_max hA hB hAB hs.2
  calc
    _ ≤ A * utility 0 (splitAllocation (x 0 0) (x 0 1)) +
        B * utility 1 (splitAllocation (x 0 0) (x 0 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (fill_disposal hx 0) hA)
        (mul_le_mul_of_nonneg_left (fill_disposal hx 1) hB)
    _ ≤ _ := by rw [split_welfare]; unfold plannerAllocation; rw [split_welfare]; linarith

/-- Changing either of Alice's planner coordinates strictly lowers weighted welfare. -/
theorem planner_strict_alice {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet)
    (hne : x 0 0 ≠ logPlanner (A + B / 2) B ∨ x 0 1 ≠ logPlanner A B) :
    A * utility 0 x + B * utility 1 x <
      A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) := by
  have hs := feasible_alice_bounds hx
  have hAp : 0 ≤ A + B / 2 := by positivity
  have hApB : 0 < (A + B / 2) + B := by linarith
  have h0 := logPlanner_max hAp hB hApB hs.1
  have h1 := logPlanner_max hA hB hAB hs.2
  have hf := add_le_add (mul_le_mul_of_nonneg_left (fill_disposal hx 0) hA)
    (mul_le_mul_of_nonneg_left (fill_disposal hx 1) hB)
  rw [split_welfare] at hf
  unfold plannerAllocation
  rw [split_welfare]
  rcases hne with hn | hn
  · have hh := logPlanner_strict hAp hB hApB hs.1 hn
    linarith
  · have hh := logPlanner_strict hA hB hAB hs.2 hn
    linarith

/-- The planner is the unique maximizer even at zero welfare weights. -/
theorem planner_unique {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet)
    (hmax : A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) ≤
      A * utility 0 x + B * utility 1 x) : x = plannerAllocation A B := by
  have he0 : x 0 0 = logPlanner (A + B / 2) B := by
    by_contra hn
    exact (not_lt_of_ge hmax) (planner_strict_alice hA hB hAB hx (Or.inl hn))
  have he1 : x 0 1 = logPlanner A B := by
    by_contra hn
    exact (not_lt_of_ge hmax) (planner_strict_alice hA hB hAB hx (Or.inr hn))
  have hc0 := hx.2 0
  have hc1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at hc0 hc1
  have hu0 : utility 0 x = utility 0 (plannerAllocation A B) := by
    simp [utility, ownUtility, plannerAllocation, splitAllocation, he0, he1]
  have h10 : x 1 0 = 4 - x 0 0 ∧ x 1 1 = 4 - x 0 1 := by
    by_cases hBp : 0 < B
    · have hutil : utility 1 (plannerAllocation A B) ≤ utility 1 x := by
        rw [hu0] at hmax
        nlinarith
      have hlog0 := Real.log_le_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
        (show x 1 0 + 1 ≤ 4 - x 0 0 + 1 by linarith)
      have hlog1 := Real.log_le_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
        (show x 1 1 + 1 ≤ 4 - x 0 1 + 1 by linarith)
      have hs : utility 1 (plannerAllocation A B) =
          utility 1 (splitAllocation (x 0 0) (x 0 1)) := by rw [he0, he1]; rfl
      rw [hs] at hutil
      simp only [utility, ownUtility, splitAllocation, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ite_true] at hutil
      constructor
      · by_contra hn
        have hh := Real.log_lt_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
          (show x 1 0 + 1 < 4 - x 0 0 + 1 by
            rcases lt_or_eq_of_le (show x 1 0 ≤ 4 - x 0 0 by linarith) with hl | he
            · linarith
            · exact False.elim (hn he))
        linarith
      · by_contra hn
        have hh := Real.log_lt_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
          (show x 1 1 + 1 < 4 - x 0 1 + 1 by
            rcases lt_or_eq_of_le (show x 1 1 ≤ 4 - x 0 1 by linarith) with hl | he
            · linarith
            · exact False.elim (hn he))
        linarith
    · have hB0 : B = 0 := by linarith
      have hApos : 0 < A := by linarith
      have hp : logPlanner A 0 = 4 := by
        simp only [logPlanner, add_zero, sub_zero]
        rw [mul_div_cancel_right₀ _ hApos.ne']
        norm_num
      rw [hB0, zero_div, add_zero, hp] at he0
      rw [hB0, hp] at he1
      constructor <;> linarith [hx.1.1 1 0, hx.1.1 1 1]
  funext h i
  fin_cases h <;> fin_cases i <;> simp [plannerAllocation, splitAllocation, ← he0, ← he1,
    h10.1, h10.2]

/-- Every member of the clipped planner family is efficient, including its endpoint cases. -/
theorem planner_efficient {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    Efficient (plannerAllocation A B) := by
  refine ⟨planner_feasible A B, ?_⟩
  rintro y hy ⟨hw, h, hh⟩
  have he := planner_unique hA hB hAB hy
    (add_le_add (mul_le_mul_of_nonneg_left (hw 0) hA)
      (mul_le_mul_of_nonneg_left (hw 1) hB))
  rw [he] at hh
  exact lt_irrefl _ hh

/-- **Problem 15.11(a):** the entire efficient set, in exact boundary-inclusive formulas. -/
theorem problem_15_11a (x : Fin 2 → Fin 2 → ℝ) :
    Efficient x ↔ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < A + B ∧ x = plannerAllocation A B := by
  constructor
  · intro hx
    obtain ⟨w, hw, hne, hmax⟩ := efficient_weights hx
    have hpos : 0 < w 0 + w 1 := by
      by_contra hn
      apply hne
      funext i
      fin_cases i <;> simp <;> linarith [hw 0, hw 1]
    refine ⟨w 0, w 1, hw 0, hw 1, hpos, planner_unique (hw 0) (hw 1) hpos hx.1 ?_⟩
    simpa [Fin.sum_univ_two] using hmax _ (planner_feasible (w 0) (w 1))
  · rintro ⟨A, B, hA, hB, hAB, rfl⟩
    exact planner_efficient hA hB hAB

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exact Lindahl prices for the logarithmic example

Kreps I, Problem 15.11(c), p. 385. The normalization is `p₁ = 1`; the only nonzero
externality transfer is Alice to Bob for Alice's first good. All constants are exact.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- The positive root of the equilibrium budget equation `12α² - 10α - 7 = 0`. -/
noncomputable def lindahlWeight : ℝ := (5 + Real.sqrt 109) / 12

/-- Alice's first-good allocation in the interior planner family. -/
noncomputable def plannerA (α : ℝ) : ℝ := (10 * α + 3) / (2 * α + 3)

/-- Alice's second-good allocation in the interior planner family. -/
noncomputable def plannerB (α : ℝ) : ℝ := (5 * α - 1) / (α + 1)

/-- The relative ordinary price of good two. -/
noncomputable def relativePrice (α : ℝ) : ℝ := 2 * (α + 1) / (2 * α + 3)

/-- The subsidy paid by Bob to Alice per unit of Alice's first good. -/
noncomputable def subsidy (α : ℝ) : ℝ := -1 / (2 * α + 1)

/-- Exact root and bounds, placing the equilibrium strictly inside all consumption boundaries. -/
theorem lindahlWeight_facts :
    1 < lindahlWeight ∧ lindahlWeight < 4 / 3 ∧
      12 * lindahlWeight ^ 2 - 10 * lindahlWeight - 7 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 109 by norm_num)
  have hp := Real.sqrt_nonneg (109 : ℝ)
  dsimp [lindahlWeight]
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The interior formulas lie in the two-good Edgeworth box at the equilibrium weight. -/
theorem lindahl_allocation_bounds :
    plannerA lindahlWeight ∈ Set.Ioo (0 : ℝ) 4 ∧
      plannerB lindahlWeight ∈ Set.Ioo (0 : ℝ) 4 := by
  obtain ⟨hl, hh, _⟩ := lindahlWeight_facts
  have hD : 0 < 2 * lindahlWeight + 3 := by linarith
  have hE : 0 < lindahlWeight + 1 := by linarith
  refine ⟨⟨div_pos (by linarith) hD, ?_⟩, ⟨div_pos (by linarith) hE, ?_⟩⟩
  · change (10 * lindahlWeight + 3) / (2 * lindahlWeight + 3) < 4
    rw [div_lt_iff₀ hD]
    linarith
  · change (5 * lindahlWeight - 1) / (lindahlWeight + 1) < 4
    rw [div_lt_iff₀ hE]
    linarith

/-- Rational identities for both consumers' marginal utilities at an interior planner point. -/
theorem marginal_identities {α : ℝ} (hα : 0 < α) :
    (1 / (plannerA α + 1) = ((2 * α + 3) / (12 * α)) * (1 + subsidy α)) ∧
    (1 / (plannerB α + 1) = ((2 * α + 3) / (12 * α)) * relativePrice α) ∧
    (1 / (5 - plannerA α) = (2 * α + 3) / 12) ∧
    (1 / (5 - plannerB α) = ((2 * α + 3) / 12) * relativePrice α) ∧
    ((1 / 2) / (plannerA α + 1) = ((2 * α + 3) / 12) * (-subsidy α)) := by
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : 2 * α + 1 ≠ 0 := by positivity
  have h3 : 2 * α + 3 ≠ 0 := by positivity
  dsimp [plannerA, plannerB, relativePrice, subsidy]
  constructor
  · field_simp [hα.ne']; ring
  constructor
  · field_simp [hα.ne']
    field_simp
    have he : α * 5 - 1 + (α + 1) = α * 6 := by ring
    rw [he]
    field_simp
    norm_num
  constructor
  · field_simp [hα.ne']; ring
  constructor <;> field_simp [hα.ne'] <;> ring

/-- At the exact algebraic weight both consumers' Lindahl budgets bind. -/
theorem lindahl_budgets :
    (1 + subsidy lindahlWeight) * plannerA lindahlWeight +
      relativePrice lindahlWeight * plannerB lindahlWeight = 4 := by
  obtain ⟨hl, _, he⟩ := lindahlWeight_facts
  have h2 : 2 * lindahlWeight + 1 ≠ 0 := by positivity
  have h3 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  dsimp [subsidy, plannerA, plannerB, relativePrice]
  field_simp
  nlinarith

/-- **Problem 15.11(c):** an exact full-plan Lindahl equilibrium for the literal economy. -/
theorem problem_15_11c_lindahl :
    LindahlEquilibrium economy planUtility ![1, relativePrice lindahlWeight] Empty.elim
      (transfers (subsidy lindahlWeight))
      (splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight), Empty.elim) := by
  let α := lindahlWeight
  let a := plannerA α
  let b := plannerB α
  let p := relativePrice α
  let r := subsidy α
  have hα : 0 < α := lt_trans zero_lt_one lindahlWeight_facts.1
  have ha := lindahl_allocation_bounds.1
  have hb := lindahl_allocation_bounds.2
  have ha0 : 0 < a := ha.1
  have ha4 : a < 4 := ha.2
  have hb0 : 0 < b := hb.1
  have hb4 : b < 4 := hb.2
  have hbudget : (1 + r) * a + p * b = 4 := lindahl_budgets
  obtain ⟨hA0, hA1, hB0, hB1, hBA⟩ := marginal_identities hα
  have hLamA : 0 < (2 * α + 3) / (12 * α) := div_pos (by positivity) (by positivity)
  have hLamB : 0 < (2 * α + 3) / 12 := div_pos (by positivity) (by norm_num)
  refine ⟨split_feasible ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩, ?_, ?_,
    fun f => nomatch f⟩
  · intro h
    fin_cases h
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 0
        (splitAllocation a b, Empty.elim) ≤ 0
      rw [alice_balance]
      change (1 + r) * a + p * b - 4 ≤ 0
      linarith
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 1
        (splitAllocation a b, Empty.elim) ≤ 0
      rw [bob_balance]
      change (4 - a) + p * (4 - b) - 4 * p - r * a ≤ 0
      nlinarith
  · intro h w hw hwbudget
    have hwm : ∀ h i, 0 ≤ w.1 h i := hw.1
    fin_cases h
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 0 w ≤ 0 at hwbudget
      rw [alice_balance] at hwbudget
      have hlin : (1 / (a + 1)) * ((w.1 0 0 + 1) - (a + 1)) +
          (1 / (b + 1)) * ((w.1 0 1 + 1) - (b + 1)) ≤ 0 := by
        rw [hA0, hA1]
        have hh := mul_nonpos_of_nonneg_of_nonpos hLamA.le hwbudget
        have hbc := congrArg (fun z : ℝ => ((2 * α + 3) / (12 * α)) * z) hbudget
        change ((2 * α + 3) / (12 * α)) * (1 + r) * _ +
          ((2 * α + 3) / (12 * α)) * p * _ ≤ 0
        nlinarith
      have hs := weighted_log_support (I := Fin 2) ![1, 1] ![a + 1, b + 1]
        ![w.1 0 0 + 1, w.1 0 1 + 1]
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> simp
            <;> linarith [ha0, hb0])
        (by intro i; fin_cases i <;> simp
            <;> linarith [hwm 0 0, hwm 0 1])
        (by simpa [Fin.sum_univ_two] using hlin)
      simpa [planUtility, utility, ownUtility, splitAllocation, Fin.sum_univ_two, a, b, α] using hs
    · change lindahlBalance economy ![1, p] Empty.elim (transfers r) 1 w ≤ 0 at hwbudget
      rw [bob_balance] at hwbudget
      have hlin : (1 / (5 - a)) * ((w.1 1 0 + 1) - (5 - a)) +
          (1 / (5 - b)) * ((w.1 1 1 + 1) - (5 - b)) +
          ((1 / 2) / (a + 1)) * ((w.1 0 0 + 1) - (a + 1)) ≤ 0 := by
        rw [hB0, hB1, hBA]
        have hh := mul_nonpos_of_nonneg_of_nonpos hLamB.le hwbudget
        have hbc := congrArg (fun z : ℝ => ((2 * α + 3) / 12) * z) hbudget
        change ((2 * α + 3) / 12) * _ + ((2 * α + 3) / 12) * p * _ +
          ((2 * α + 3) / 12) * (-r) * _ ≤ 0
        nlinarith
      have hs := weighted_log_support (I := Fin 3) ![1, 1, 1 / 2]
        ![5 - a, 5 - b, a + 1] ![w.1 1 0 + 1, w.1 1 1 + 1, w.1 0 0 + 1]
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> simp <;> linarith [ha0, ha4, hb4])
        (by intro i; fin_cases i <;> simp <;> linarith [hwm 0 0, hwm 1 0, hwm 1 1])
        (by simpa [Fin.sum_univ_three] using hlin)
      have he1 : 4 - a + 1 = 5 - a := by ring
      have he2 : 4 - b + 1 = 5 - b := by ring
      simpa [planUtility, utility, ownUtility, splitAllocation, Fin.sum_univ_three,
        ← he1, ← he2, a, b, α] using hs

/-- The exact Lindahl allocation is a member of the complete efficient planner family. -/
theorem lindahl_planner :
    splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) =
      plannerAllocation lindahlWeight 1 := by
  have ha := lindahl_allocation_bounds.1
  have hb := lindahl_allocation_bounds.2
  have hα : 0 < lindahlWeight := lt_trans zero_lt_one lindahlWeight_facts.1
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  have h2 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  have h3 : lindahlWeight + 1 / 2 + 1 ≠ 0 := by positivity
  have he : (5 * (lindahlWeight + 1 / 2) - 1) / (lindahlWeight + 1 / 2 + 1) =
      plannerA lindahlWeight := by
    unfold plannerA
    field_simp
    ring
  unfold plannerAllocation logPlanner
  rw [he, min_eq_right ha.2.le, max_eq_right ha.1.le]
  change splitAllocation _ (plannerB lindahlWeight) =
    splitAllocation _ (max 0 (min 4 (plannerB lindahlWeight)))
  rw [min_eq_right hb.2.le, max_eq_right hb.1.le]

/-- **Problem 15.11(c):** the exact Lindahl allocation is Pareto efficient. -/
theorem problem_15_11c_efficient :
    Efficient (splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight)) := by
  rw [lindahl_planner]
  exact planner_efficient (le_trans zero_le_one lindahlWeight_facts.1.le) zero_le_one
    (by linarith [lindahlWeight_facts.1])

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Boundary exclusion for the logarithmic Lindahl example

Intermediate algebra for Problem 15.11(c). The multipliers here are the first-order
conditions to be derived from full-plan optimization; this lemma alone is not uniqueness.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Positive prices, feasibility, exhausted budgets and logarithmic optimality conditions
exclude every consumption boundary in the literal Lindahl economy. -/
theorem lindahl_kkt_interior {a b c d p s L M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hclear0 : a + c = 4) (hclear1 : b + d = 4)
    (hs : 0 < s) (hs1 : s < 1) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : 0 < a → L * (1 - s) * (a + 1) = 1)
    (hA1 : 0 < b → L * p * (b + 1) = 1)
    (hB0 : 1 ≤ M * (c + 1)) (hB1 : 1 ≤ M * p * (d + 1))
    (hBA : 1 / 2 ≤ M * s * (a + 1))
    (hB0e : 0 < c → M * (c + 1) = 1)
    (hB1e : 0 < d → M * p * (d + 1) = 1)
    (hBAe : 0 < a → M * s * (a + 1) = 1 / 2) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have ha' : 0 < a := by
    by_contra hn
    have haz : a = 0 := by linarith
    have hcz : c = 4 := by linarith
    have hh := hB0e (by linarith)
    rw [hcz] at hh
    rw [haz] at hBA
    norm_num at hh hBA
    have hm : M = 1 / 5 := by linarith
    rw [hm] at hBA
    linarith
  have hb' : 0 < b := by
    by_contra hn
    have hbz : b = 0 := by linarith
    rw [hbz] at hbudget
    nlinarith [mul_pos hs ha']
  have hAe0 := hA0 ha'
  have hAe1 := hA1 hb'
  have hAeB := hBAe ha'
  have hc' : 0 < c := by
    by_contra hn
    have hcz : c = 0 := by linarith
    have haz : a = 4 := by linarith
    rw [hcz] at hB0
    rw [haz] at hAe0 hAeB hbudget
    have hMs : M * s = 1 / 10 := by nlinarith only [hAeB]
    have hsbound : s ≤ 1 / 10 := by nlinarith only [hMs, hB0, hs]
    have hpb : p * b = 4 * s := by nlinarith only [hbudget]
    have hd' : 0 < d := by
      by_contra hdn
      have hdz : d = 0 := by linarith
      have hbz : b = 4 := by linarith
      rw [hbz] at hAe1 hpb
      have hps : p = s := by linarith
      have hpone : p = 1 - s := by
        apply (mul_left_cancel₀ hL.ne')
        nlinarith
      linarith
    have hDe := hB1e hd'
    have hMpb : M * p * b = 4 / 10 := by
      nlinarith only [hMs, congrArg (fun z : ℝ => M * z) hpb]
    have hMp : M * p = 7 / 25 := by
      nlinarith only [hDe, hMpb, congrArg (fun z : ℝ => M * p * z) hclear1]
    have hbval : b = 10 / 7 := by nlinarith only [hMp, hMpb]
    have hpbound : p ≤ 7 / 25 := by nlinarith only [hMp, hB0, hM]
    have hLbound : L ≤ 2 / 9 := by nlinarith only [hAe0, hsbound, hL]
    have hLp : L * p = 7 / 17 := by rw [hbval] at hAe1; nlinarith only [hAe1]
    nlinarith only [hLp, hLbound, mul_nonneg hL.le (sub_nonneg.mpr hpbound)]
  have hCe := hB0e hc'
  have hd' : 0 < d := by
    by_contra hn
    have hdz : d = 0 := by linarith
    have hbz : b = 4 := by linarith
    rw [hdz] at hB1
    rw [hbz] at hAe1
    have hpc : c + 1 ≤ p := by nlinarith only [hB1, hCe, hM]
    have hleft : (1 - s) * (a + 1) = 5 * p := by
      apply mul_left_cancel₀ hL.ne'
      nlinarith only [hAe0, hAe1]
    have hright : s * (a + 1) = (c + 1) / 2 := by
      apply mul_left_cancel₀ hM.ne'
      nlinarith only [hCe, hAeB]
    nlinarith only [hleft, hright, hpc, hclear0, hc]
  exact ⟨ha', hb', hc', hd'⟩

/-- Eliminating the positive multipliers leaves one quadratic and three affine identities. -/
theorem lindahl_interior_invariants {a b c d p s L M : ℝ}
    (hclear0 : a + c = 4) (hclear1 : b + d = 4) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : L * (1 - s) * (a + 1) = 1) (hA1 : L * p * (b + 1) = 1)
    (hB0 : M * (c + 1) = 1) (hB1 : M * p * (d + 1) = 1)
    (hBA : M * s * (a + 1) = 1 / 2) :
    35 * a ^ 2 - 74 * a - 73 = 0 ∧ 12 * p = a + 7 ∧
      12 * (p * b) = 17 * a - 25 ∧ 2 * s * (a + 1) = 5 - a := by
  have hr0 : (1 - s) * (a + 1) = p * (b + 1) := by
    apply mul_left_cancel₀ hL.ne'
    nlinarith only [hA0, hA1]
  have hr1 : p * (d + 1) = c + 1 := by
    apply mul_left_cancel₀ hM.ne'
    nlinarith only [hB0, hB1]
  have hrs : 2 * s * (a + 1) = c + 1 := by
    apply mul_left_cancel₀ hM.ne'
    nlinarith only [hB0, hBA]
  have hprice : 12 * p = a + 7 := by
    nlinarith only [hr0, hr1, hrs, hclear0,
      congrArg (fun z : ℝ => p * z) hclear1]
  have hspend : 12 * (p * b) = 17 * a - 25 := by
    nlinarith only [hr0, hrs, hclear0, hprice]
  have hsub : 2 * s * (a + 1) = 5 - a := by linarith only [hrs, hclear0]
  refine ⟨?_, hprice, hspend, hsub⟩
  nlinarith only [congrArg (fun z : ℝ => 12 * (a + 1) * z) hbudget,
    congrArg (fun z : ℝ => 6 * a * z) hsub,
    congrArg (fun z : ℝ => (a + 1) * z) hspend]

/-- The quadratic obtained from the equilibrium budgets has at most one positive root. -/
theorem lindahl_positive_root_unique {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (he : 35 * a ^ 2 - 74 * a - 73 = 0)
    (he' : 35 * a' ^ 2 - 74 * a' - 73 = 0) : a = a' := by
  have hh : (a - a') * (35 * (a + a') - 74) = 0 := by nlinarith only [he, he']
  rcases mul_eq_zero.mp hh with h | h
  · linarith
  · nlinarith only [he, h, mul_pos ha ha']

/-- The constructed exact equilibrium satisfies the four eliminated equations. -/
theorem lindahl_exact_invariants :
    35 * plannerA lindahlWeight ^ 2 - 74 * plannerA lindahlWeight - 73 = 0 ∧
      12 * relativePrice lindahlWeight = plannerA lindahlWeight + 7 ∧
      12 * (relativePrice lindahlWeight * plannerB lindahlWeight) =
        17 * plannerA lindahlWeight - 25 ∧
      2 * (-subsidy lindahlWeight) * (plannerA lindahlWeight + 1) =
        5 - plannerA lindahlWeight := by
  obtain ⟨hl, _, he⟩ := lindahlWeight_facts
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  have h2 : 2 * lindahlWeight + 1 ≠ 0 := by positivity
  have h3 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  dsimp [plannerA, plannerB, relativePrice, subsidy]
  constructor
  · field_simp
    nlinarith only [he]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Positive interior first-order conditions and the actual budgets determine all
normalized prices and consumption coordinates uniquely. -/
theorem lindahl_interior_unique {a b c d p s L M : ℝ} (ha : 0 < a)
    (hclear0 : a + c = 4) (hclear1 : b + d = 4) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : L * (1 - s) * (a + 1) = 1) (hA1 : L * p * (b + 1) = 1)
    (hB0 : M * (c + 1) = 1) (hB1 : M * p * (d + 1) = 1)
    (hBA : M * s * (a + 1) = 1 / 2) :
    a = plannerA lindahlWeight ∧ b = plannerB lindahlWeight ∧
      c = 4 - plannerA lindahlWeight ∧ d = 4 - plannerB lindahlWeight ∧
      p = relativePrice lindahlWeight ∧ s = -subsidy lindahlWeight := by
  obtain ⟨hpoly, hprice, hspend, hsub⟩ := lindahl_interior_invariants
    hclear0 hclear1 hL hM hbudget hA0 hA1 hB0 hB1 hBA
  obtain ⟨hepoly, heprice, hespend, hesub⟩ := lindahl_exact_invariants
  have hae := lindahl_positive_root_unique ha lindahl_allocation_bounds.1.1 hpoly hepoly
  have hpe : p = relativePrice lindahlWeight := by linarith only [hprice, heprice, hae]
  have hp : 0 < relativePrice lindahlWeight := by
    unfold relativePrice
    have hh := lindahlWeight_facts.1
    positivity
  have hbe : b = plannerB lindahlWeight := by
    rw [hae, hpe] at hspend
    nlinarith only [hspend, hespend, hp]
  have hse : s = -subsidy lindahlWeight := by
    rw [hae] at hsub
    nlinarith only [hsub, hesub, lindahl_allocation_bounds.1.1]
  exact ⟨hae, hbe, by linarith only [hclear0, hae],
    by linarith only [hclear1, hbe], hpe, hse⟩

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ordinary competitive equilibrium with the literal externality

Kreps I, Problem 15.11(b), p. 385. Each consumer takes the other's bundle as fixed.
The external utility term therefore cancels in own-consumption comparisons.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Own logarithmic utility strictly increases when either coordinate increases. -/
theorem own_increase {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (i : Fin 2) {c : ℝ} (hc : 0 < c) : ownUtility x < ownUtility (x + Pi.single i c) := by
  have hl := Real.log_lt_log (show 0 < x i + 1 by linarith [hx i])
    (show x i + 1 < x i + c + 1 by linarith)
  fin_cases i <;> simpa [ownUtility] using hl

/-- Both own-consumption preferences are locally insatiable even at the boundary. -/
theorem own_lns : LocallyInsatiableOn (nonnegOrthant 2) ownUtility := by
  apply locallyInsatiable_of_coordinate 0
  intro x hx c hc
  exact own_increase hx 0 hc

/-- Every ordinary equilibrium price is strictly positive. -/
theorem ordinary_prices_positive {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ i, 0 < p i := by
  intro i
  by_contra hn
  have hp : p i ≤ 0 := le_of_not_gt hn
  have hx : x 0 ∈ nonnegOrthant 2 := he.consumption_mem 0
  have hy : x 0 + Pi.single i 1 ∈ economy.consumption 0 := by
    intro j
    exact add_nonneg (hx j) (by by_cases hj : j = i <;> simp [hj])
  have hb : p ⬝ᵥ (x 0 + Pi.single i 1) ≤ wealth economy p Empty.elim 0 := by
    simp only [dotProduct_add, dotProduct_single, mul_one]
    linarith [he.budget 0]
  exact (not_lt_of_ge (he.consumer_optimal 0 _ hy hb)) (own_increase hx i zero_lt_one)

/-- At any ordinary equilibrium both consumers spend all their endowment wealth. -/
theorem ordinary_budget_eq {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ h, p 0 * x h 0 + p 1 * x h 1 = if h = 0 then 4 * p 0 else 4 * p 1 := by
  intro h
  have hh := proposition_14_4b (h := h) he own_lns
  fin_cases h <;> simpa [economy, wealth, dotProduct, Fin.sum_univ_two, mul_comm] using hh

/-- Positive prices and exhausted budgets imply exact physical clearing in both goods. -/
theorem ordinary_clearing_eq {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ i, x 0 i + x 1 i = 4 := by
  have hp := ordinary_prices_positive he
  have h0 := ordinary_budget_eq he 0
  have h1 := ordinary_budget_eq he 1
  have hc0 := he.clearing 0
  have hc1 := he.clearing 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1 hc0 hc1
  intro i
  fin_cases i
  · change x 0 0 + x 1 0 = 4
    have hz : p 0 * (4 - (x 0 0 + x 1 0)) = 0 := by
      nlinarith [mul_nonneg (hp 0).le (show 0 ≤ 4 - (x 0 0 + x 1 0) by linarith),
        mul_nonneg (hp 1).le (show 0 ≤ 4 - (x 0 1 + x 1 1) by linarith)]
    have hh := (mul_eq_zero.mp hz).resolve_left (hp 0).ne'
    linarith
  · change x 0 1 + x 1 1 = 4
    have hz : p 1 * (4 - (x 0 1 + x 1 1)) = 0 := by
      nlinarith [mul_nonneg (hp 0).le (show 0 ≤ 4 - (x 0 0 + x 1 0) by linarith),
        mul_nonneg (hp 1).le (show 0 ≤ 4 - (x 0 1 + x 1 1) by linarith)]
    have hh := (mul_eq_zero.mp hz).resolve_left (hp 1).ne'
    linarith

/-- A positive scalar derivative produces a strict gain at all sufficiently small positive steps. -/
theorem positive_derivative_gain {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hp : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t < a → f 0 < f t := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < slope f 0 t :=
    ((hs.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).eventually
      (lt_mem_nhds hp))
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨a, ha, fun t ht hta => ?_⟩
  have hh := hsub ⟨ht, hta⟩
  change 0 < slope f 0 t at hh
  simp only [slope_def_field, sub_zero] at hh
  have := (div_pos_iff_of_pos_right ht).mp hh
  linarith

/-- A consumer with positive wealth buys strictly less of the strictly more expensive good.
The proof uses a feasible small trade, including possible zero consumption of the cheaper good. -/
theorem expensive_good_less {p x : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hx : x ∈ nonnegOrthant 2) (hw : 0 < p ⬝ᵥ x)
    (ho : ∀ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ x → ownUtility y ≤ ownUtility x)
    (hprice : p 1 < p 0) : x 0 < x 1 := by
  by_contra hn
  have horder : x 1 ≤ x 0 := le_of_not_gt hn
  have hx0 : 0 < x 0 := by
    by_contra hnn
    have he0 : x 0 = 0 := le_antisymm (le_of_not_gt hnn) (hx 0)
    have he1 : x 1 = 0 := le_antisymm (he0 ▸ horder) (hx 1)
    simp [dotProduct, Fin.sum_univ_two, he0, he1] at hw
  let f : ℝ → ℝ := fun t => Real.log (x 0 - p 1 * t + 1) +
    Real.log (x 1 + p 0 * t + 1)
  have hd : HasDerivAt f (-p 1 / (x 0 + 1) + p 0 / (x 1 + 1)) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (p 1)).const_sub (x 0)).add_const 1
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (p 0)).const_add (x 1)).add_const 1
    convert! (h0.log (by simp only [id_eq, mul_zero, sub_zero]; linarith [hx 0])).add
      (h1.log (by simp only [id_eq, mul_zero, add_zero]; linarith [hx 1])) using 1
    simp
  have hdpos : 0 < -p 1 / (x 0 + 1) + p 0 / (x 1 + 1) := by
    have h0 : 0 < x 0 + 1 := by linarith
    have h1 : 0 < x 1 + 1 := by linarith [hx 1]
    have hdiv : p 1 / (x 0 + 1) < p 0 / (x 1 + 1) := by
      rw [div_lt_div_iff₀ h0 h1]
      nlinarith [hp 1, mul_nonneg (hp 0).le (sub_nonneg.mpr horder)]
    rw [neg_div]
    linarith
  obtain ⟨a, ha, hgain⟩ := positive_derivative_gain hd hdpos
  let t := min a (x 0 / p 1) / 2
  have ht : 0 < t := half_pos (lt_min ha (div_pos hx0 (hp 1)))
  have hta : t < a := (half_lt_self (lt_min ha (div_pos hx0 (hp 1)))).trans_le
    (min_le_left _ _)
  have htx : t < x 0 / p 1 := (half_lt_self (lt_min ha (div_pos hx0 (hp 1)))).trans_le
    (min_le_right _ _)
  have hym : ![x 0 - p 1 * t, x 1 + p 0 * t] ∈ nonnegOrthant 2 := by
    intro i
    have htt := (lt_div_iff₀ (hp 1)).mp htx
    fin_cases i <;> simp <;> nlinarith [hx 1, mul_pos (hp 0) ht]
  have hyb : p ⬝ᵥ ![x 0 - p 1 * t, x 1 + p 0 * t] ≤ p ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hh := ho _ hym hyb
  have hg := hgain t ht hta
  simp [ownUtility, f] at hh hg
  linarith

/-- The same demand comparison after interchanging the commodity labels. -/
theorem expensive_good_less_swapped {p x : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hx : x ∈ nonnegOrthant 2) (hw : 0 < p ⬝ᵥ x)
    (ho : ∀ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ x → ownUtility y ≤ ownUtility x)
    (hprice : p 0 < p 1) : x 1 < x 0 := by
  apply expensive_good_less (p := ![p 1, p 0]) (x := ![x 1, x 0])
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hp _
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hx _
  · simpa [dotProduct, Fin.sum_univ_two, add_comm] using hw
  · intro y hy hb
    have hym : ![y 1, y 0] ∈ nonnegOrthant 2 := by
      intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hy _
    have hhb : p ⬝ᵥ ![y 1, y 0] ≤ p ⬝ᵥ x := by
      simpa [dotProduct, Fin.sum_univ_two, add_comm] using hb
    simpa [ownUtility, add_comm] using ho _ hym hhb
  · exact hprice

/-- Market clearing forces the two ordinary commodity prices to coincide. -/
theorem ordinary_prices_equal {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    p 0 = p 1 := by
  have hp := ordinary_prices_positive he
  have hwealth : ∀ h, 0 < p ⬝ᵥ x h := by
    intro h
    have hh := ordinary_budget_eq he h
    fin_cases h
    · simp only [dotProduct, Fin.sum_univ_two]
      change 0 < p 0 * x 0 0 + p 1 * x 0 1
      norm_num at hh
      rw [hh]
      exact mul_pos (by norm_num) (hp _)
    · simp only [dotProduct, Fin.sum_univ_two]
      change 0 < p 0 * x 1 0 + p 1 * x 1 1
      norm_num at hh
      rw [hh]
      exact mul_pos (by norm_num) (hp _)
  have ho : ∀ h y, y ∈ nonnegOrthant 2 → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
      ownUtility y ≤ ownUtility (x h) := by
    intro h y hy hb
    exact he.consumer_optimal h y hy (hb.trans (he.budget h))
  have hc := ordinary_clearing_eq he
  rcases lt_trichotomy (p 0) (p 1) with hl | heq | hr
  · have h0 := expensive_good_less_swapped hp (he.consumption_mem 0) (hwealth 0) (ho 0) hl
    have h1 := expensive_good_less_swapped hp (he.consumption_mem 1) (hwealth 1) (ho 1) hl
    linarith [hc 0, hc 1]
  · exact heq
  · have h0 := expensive_good_less hp (he.consumption_mem 0) (hwealth 0) (ho 0) hr
    have h1 := expensive_good_less hp (he.consumption_mem 1) (hwealth 1) (ho 1) hr
    linarith [hc 0, hc 1]

/-- Equal prices and a four-unit budget make the balanced bundle optimal. -/
theorem balanced_max {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) (hb : x 0 + x 1 ≤ 4) :
    ownUtility x ≤ ownUtility ![2, 2] := by
  have hh := weighted_log_support (I := Fin 2) (fun _ => 1) (fun _ => 3)
    (fun i => x i + 1) (by intro i; norm_num) (by intro i; norm_num)
    (by intro i; linarith [hx i]) (by simp only [Fin.sum_univ_two]; linarith)
  norm_num [ownUtility, Fin.sum_univ_two] at hh ⊢
  linarith

/-- Every other affordable bundle gives strictly lower own utility at equal prices. -/
theorem balanced_strict {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) (hb : x 0 + x 1 ≤ 4)
    (hne : ∃ i, x i ≠ 2) : ownUtility x < ownUtility ![2, 2] := by
  obtain ⟨i, hi⟩ := hne
  have hh := weighted_log_support_strict (I := Fin 2) (fun _ => 1) (fun _ => 3)
    (fun i => x i + 1) (by intro j; norm_num) (by intro j; norm_num)
    (by intro j; linarith [hx j]) (by simp only [Fin.sum_univ_two]; linarith)
    ⟨i, zero_lt_one, by intro he; apply hi; linarith⟩
  norm_num [ownUtility, Fin.sum_univ_two] at hh ⊢
  linarith

/-- The unique ordinary allocation gives each consumer two units of each commodity. -/
theorem ordinary_allocation {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    x = splitAllocation 2 2 := by
  have hp := ordinary_prices_positive he
  have hpeq := ordinary_prices_equal he
  have heach : ∀ h i, x h i = 2 := by
    intro h i
    have hb := ordinary_budget_eq he h
    rw [hpeq] at hb
    have hsum : x h 0 + x h 1 = 4 := by
      split_ifs at hb <;> nlinarith [hp 1]
    have hcandidate : p ⬝ᵥ ![2, 2] ≤ wealth economy p Empty.elim h := by
      have hb' := he.budget h
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hb' ⊢
      rw [hpeq] at hb' ⊢
      have hh := congrArg (fun v : ℝ => p 1 * v) hsum
      nlinarith
    have hmax := he.consumer_optimal h ![2, 2] (by intro j; fin_cases j <;> norm_num)
      hcandidate
    by_contra hn
    exact (not_lt_of_ge hmax) (balanced_strict (he.consumption_mem h) hsum.le ⟨i, hn⟩)
  funext h i
  fin_cases h <;> fin_cases i <;> norm_num [splitAllocation, heach]

/-- The balanced allocation and any common strictly positive price are an ordinary equilibrium. -/
theorem ordinary_equilibrium {c : ℝ} (hc : 0 < c) :
    WalrasianEquilibrium economy ![c, c] (splitAllocation 2 2) Empty.elim := by
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h i; fin_cases h <;> fin_cases i <;> norm_num [economy, splitAllocation]
  · intro h; fin_cases h <;>
      simp [economy, wealth, dotProduct, Fin.sum_univ_two, splitAllocation] <;> ring_nf <;>
      exact le_rfl
  · intro h y hy hb
    have hsum : y 0 + y 1 ≤ 4 := by
      fin_cases h <;> simp [economy, wealth, dotProduct, Fin.sum_univ_two] at hb <;> nlinarith
    have hh := balanced_max hy hsum
    fin_cases h <;> simpa [economy, splitAllocation, show (4 : ℝ) - 2 = 2 by norm_num] using hh
  · intro i; fin_cases i <;> norm_num [economy, splitAllocation, Fin.sum_univ_two]

/-- **Problem 15.11(b):** all ordinary equilibria, with the full price-scale freedom. -/
theorem problem_15_11b_equilibria (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    WalrasianEquilibrium economy p x Empty.elim ↔
      ∃ c : ℝ, 0 < c ∧ p = ![c, c] ∧ x = splitAllocation 2 2 := by
  constructor
  · intro he
    refine ⟨p 0, ordinary_prices_positive he 0, ?_, ordinary_allocation he⟩
    funext i
    fin_cases i <;> simp [ordinary_prices_equal he]
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ordinary_equilibrium hc

/-- **Problem 15.11(b):** the ordinary equilibrium fails Pareto efficiency. -/
theorem problem_15_11b_inefficient : ¬ Efficient (splitAllocation 2 2) := by
  intro he
  obtain ⟨A, B, hA, hB, hAB, heq⟩ := (problem_15_11a _).mp he
  have ha := congrFun (congrFun heq 0) 0
  have hb := congrFun (congrFun heq 0) 1
  change 2 = logPlanner (A + B / 2) B at ha
  change 2 = logPlanner A B at hb
  have h0 := logPlanner_support hA hB hAB (s := 0) (by norm_num)
  have h1 := logPlanner_support hA hB hAB (s := 4) (by norm_num)
  have h2 := logPlanner_support (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < A + B / 2 + B by linarith) (s := 0) (by norm_num)
  have h3 := logPlanner_support (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < A + B / 2 + B by linarith) (s := 4) (by norm_num)
  rw [← hb] at h0 h1
  rw [← ha] at h2 h3
  norm_num at h0 h1 h2 h3
  linarith

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Primitive logarithmic budget optimality conditions

Analytic prerequisites for the uniqueness assertion in Kreps I, Problem 15.11(c).
The multipliers are derived from global utility maximization, including boundary choices.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators

variable {n : ℕ}

/-- A separable weighted logarithmic objective with unit shifts in each coordinate. -/
noncomputable def weightedLog (w x : Fin n → ℝ) : ℝ := ∑ i, w i * Real.log (x i + 1)

/-- Its derivative along any straight line, evaluated at a nonnegative bundle. -/
theorem weightedLog_line_derivative {w x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => weightedLog w (x + t • v))
      (∑ i, (w i / (x i + 1)) * v i) 0 := by
  have hi : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ => w i * Real.log (x i + t * v i + 1))
      ((w i / (x i + 1)) * v i) 0 := by
    intro i
    have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).add_const 1
    convert! (hd.log (by simp only [id_eq, zero_mul, add_zero]; linarith [hx i])).const_mul
      (w i) using 1
    simp
    ring
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i) using 1

/-- Increasing one coordinate strictly raises a positive-weight logarithmic objective. -/
theorem weightedLog_increase {w x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : Fin n) (hw : 0 < w j) {t : ℝ} (ht : 0 < t) :
    weightedLog w x < weightedLog w (x + Pi.single j t) := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hij : i = j
    · subst i
      apply mul_le_mul_of_nonneg_left _ hw.le
      simp only [Pi.add_apply, Pi.single_eq_same]
      apply Real.log_le_log (by linarith [hx j])
      linarith
    · simp [hij]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ hw
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact Real.log_lt_log (by linarith [hx j]) (by linarith)

/-- An optimizer at strictly positive prices exhausts its logarithmic budget. -/
theorem weightedLog_budget_eq {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : 0 < w j) (hq : 0 < q j) (hx : ∀ i, 0 ≤ x i)
    (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W := by
  by_contra hn
  have hslack : 0 < W - q ⬝ᵥ x := sub_pos.mpr (lt_of_le_of_ne hb hn)
  let t := (W - q ⬝ᵥ x) / (2 * q j)
  have ht : 0 < t := div_pos hslack (mul_pos (by norm_num) hq)
  have hy : ∀ i, 0 ≤ (x + Pi.single j t : Fin n → ℝ) i := by
    intro i
    by_cases hij : i = j
    · subst i; simp; linarith [hx j]
    · simpa [Pi.single_apply, hij] using hx i
  have hcost : q ⬝ᵥ (x + Pi.single j t) ≤ W := by
    rw [dotProduct_add, dotProduct_single]
    have he : t * (2 * q j) = W - q ⬝ᵥ x := div_mul_cancel₀ _ (mul_pos (by norm_num) hq).ne'
    nlinarith only [he, hb]
  exact (not_lt_of_ge (ho _ hy hcost)) (weightedLog_increase hx j hw ht)

/-- A small expenditure-neutral transfer away from a positive coordinate gives the
one-sided marginal-value inequality, without assuming the other coordinate is interior. -/
theorem weightedLog_exchange_inequality {w q x : Fin n → ℝ} {W : ℝ}
    (i j : Fin n) (hqi : 0 < q i) (hqj : 0 < q j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x)
    (hj : 0 < x j) :
    (w i / (x i + 1)) * q j ≤ (w j / (x j + 1)) * q i := by
  by_cases hij : i = j
  · subst i; rfl
  by_contra hn
  let v : Fin n → ℝ := Pi.single i (q j) - Pi.single j (q i)
  have hder := weightedLog_line_derivative (w := w) hx v
  have hdir : 0 < ∑ k, (w k / (x k + 1)) * v k := by
    simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    linarith
  obtain ⟨a, ha, hgain⟩ := ExternalityExample.positive_derivative_gain hder hdir
  let t := min a (x j / q i) / 2
  have ht : 0 < t := half_pos (lt_min ha (div_pos hj hqi))
  have hta : t < a := (half_lt_self (lt_min ha (div_pos hj hqi))).trans_le
    (min_le_left _ _)
  have htj : t < x j / q i := (half_lt_self (lt_min ha (div_pos hj hqi))).trans_le
    (min_le_right _ _)
  have hxt : ∀ k, 0 ≤ (x + t • v) k := by
    intro k
    have htt := (lt_div_iff₀ hqi).mp htj
    by_cases hki : k = i
    · subst k
      simp [v, hij]
      nlinarith only [hx i, mul_pos ht hqj]
    by_cases hkj : k = j
    · subst k
      simp [v, Ne.symm hij]
      nlinarith only [htt]
    · simpa [v, Pi.single_apply, hki, hkj] using hx k
  have hcost : q ⬝ᵥ (x + t • v) ≤ W := by
    have hz : q ⬝ᵥ v = 0 := by simp [v, dotProduct_sub, dotProduct_single, mul_comm]
    simpa [dotProduct_add, dotProduct_smul, hz] using hb
  have hh := ho _ hxt hcost
  have hg := hgain t ht hta
  simp only [zero_smul, add_zero] at hg
  exact (not_lt_of_ge hh) hg

/-- Global logarithmic maximization yields an exhausted budget and a strictly positive
multiplier, with marginal inequalities at zeros and equalities at positive coordinates. -/
theorem weightedLog_budget_kkt {w q x : Fin n → ℝ} {W : ℝ} (j₀ : Fin n)
    (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) (hx : ∀ i, 0 ≤ x i)
    (hW : 0 < W) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W ∧ ∃ L : ℝ, 0 < L ∧ ∀ i,
      w i ≤ L * q i * (x i + 1) ∧ (0 < x i → L * q i * (x i + 1) = w i) := by
  have hbe := weightedLog_budget_eq j₀ (hw j₀) (hq j₀) hx hb ho
  have hex : ∃ j, 0 < x j := by
    by_contra hn
    push Not at hn
    have hz : x = 0 := by funext i; exact le_antisymm (hn i) (hx i)
    simp only [hz, dotProduct_zero] at hbe
    linarith
  obtain ⟨j, hj⟩ := hex
  let g : Fin n → ℝ := fun i => w i / (x i + 1)
  let L := g j / q j
  have hL : 0 < L := div_pos (div_pos (hw j) (by linarith)) (hq j)
  have hLg : L * q j = g j := div_mul_cancel₀ _ (hq j).ne'
  have hineq : ∀ i, g i ≤ L * q i := by
    intro i
    apply (mul_le_mul_iff_left₀ (hq j)).mp
    calc
      g i * q j ≤ g j * q i := weightedLog_exchange_inequality i j (hq i) (hq j) hx hb ho hj
      _ = (L * q i) * q j := by rw [← hLg]; ring
  refine ⟨hbe, L, hL, fun i => ⟨?_, ?_⟩⟩
  · exact (div_le_iff₀ (show 0 < x i + 1 by linarith [hx i])).mp (hineq i)
  · intro hi
    have he : g i = L * q i := by
      apply le_antisymm (hineq i)
      apply (mul_le_mul_iff_left₀ (hq j)).mp
      calc
        (L * q i) * q j = g j * q i := by rw [← hLg]; ring
        _ ≤ g i * q j := weightedLog_exchange_inequality j i (hq j) (hq i) hx hb ho hi
    exact ((div_eq_iff (show x i + 1 ≠ 0 by linarith [hx i])).mp he).symm

/-- Nonnegative logarithmic weights make the objective nondecreasing on the orthant. -/
theorem weightedLog_monotone {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) : weightedLog w x ≤ weightedLog w y := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact Real.log_le_log (by linarith [hx i]) (by linarith [hxy i])

/-- Existence of an optimum rules out negative prices even for ignored coordinates,
and rules out zero prices for every positively weighted coordinate. -/
theorem weightedLog_price_signs {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hwj : 0 < w j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    (∀ i, 0 ≤ q i) ∧ ∀ i, 0 < w i → 0 < q i := by
  have hnonneg : ∀ i, 0 ≤ q i := by
    intro i
    by_contra hn
    have hqi : q i < 0 := lt_of_not_ge hn
    let t := (max (q j) 0 + 1) / (-q i)
    have ht : 0 < t := div_pos (by linarith [le_max_right (q j) 0]) (by linarith)
    let y := x + Pi.single i t
    have hxy : x ≤ y := by
      intro k
      by_cases hki : k = i
      · subst k; simp [y]; linarith
      · simp [y, hki]
    have hy : ∀ k, 0 ≤ y k := fun k => (hx k).trans (hxy k)
    have hz : ∀ k, 0 ≤ (y + Pi.single j 1 : Fin n → ℝ) k := by
      intro k
      by_cases hkj : k = j
      · subst k; simp; linarith [hy j]
      · simpa [Pi.single_apply, hkj] using hy k
    have hcost : q ⬝ᵥ (y + Pi.single j 1) ≤ W := by
      simp only [y, dotProduct_add, dotProduct_single, mul_one]
      have he : t * (-q i) = max (q j) 0 + 1 := div_mul_cancel₀ _ (by linarith)
      nlinarith only [he, hb, le_max_left (q j) 0]
    have hgain := (weightedLog_monotone hw hx hxy).trans_lt
      (weightedLog_increase hy j hwj zero_lt_one)
    exact (not_lt_of_ge (ho _ hz hcost)) hgain
  refine ⟨hnonneg, fun i hwi => ?_⟩
  by_contra hn
  have hqi : q i = 0 := le_antisymm (le_of_not_gt hn) (hnonneg i)
  have hy : ∀ k, 0 ≤ (x + Pi.single i 1 : Fin n → ℝ) k := by
    intro k
    by_cases hki : k = i
    · subst k; simp; linarith [hx i]
    · simpa [Pi.single_apply, hki] using hx k
  have hcost : q ⬝ᵥ (x + Pi.single i 1) ≤ W := by
    simpa [dotProduct_add, dotProduct_single, hqi] using hb
  exact (not_lt_of_ge (ho _ hy hcost)) (weightedLog_increase hx i hwi zero_lt_one)

/-- An ignored coordinate has zero expenditure at any optimum. -/
theorem weightedLog_ignored_expenditure {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hwj : 0 < w j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x)
    (i : Fin n) (hwi : w i = 0) : q i * x i = 0 := by
  have hq := weightedLog_price_signs j hw hwj hx hb ho
  have he := weightedLog_budget_eq j hwj (hq.2 j hwj) hx hb ho
  let y := Function.update x i 0
  have hy : ∀ k, 0 ≤ y k := by
    intro k
    by_cases hki : k = i <;> simp [y, hki, hx k]
  have hsub : y = x - Pi.single i (x i) := by
    funext k
    by_cases hki : k = i <;> simp [y, hki]
  have hvalue : q ⬝ᵥ y = q ⬝ᵥ x - q i * x i := by
    rw [hsub, dotProduct_sub, dotProduct_single]
  have hyb : q ⬝ᵥ y ≤ W := by
    rw [hvalue]
    linarith [mul_nonneg (hq.1 i) (hx i)]
  have hu : weightedLog w y = weightedLog w x := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k; simp [hwi]
    · simp [y, hki]
  have hyo : ∀ z, (∀ k, 0 ≤ z k) → q ⬝ᵥ z ≤ W → weightedLog w z ≤ weightedLog w y := by
    intro z hz hzb
    rw [hu]
    exact ho z hz hzb
  have hey := weightedLog_budget_eq j hwj (hq.2 j hwj) hy hyb hyo
  linarith only [hey, hvalue, he]

/-- Boundary-inclusive KKT conditions with arbitrary initially signed prices and ignored
coordinates. Price signs, zero expenditure on ignored coordinates and budget exhaustion
follow from global optimization, rather than being additional economic assumptions. -/
theorem weightedLog_mixed_budget_kkt {w q x : Fin n → ℝ} {W : ℝ} (j₀ : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hw₀ : 0 < w j₀) (hx : ∀ i, 0 ≤ x i)
    (hW : 0 < W) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W ∧ ∃ L : ℝ, 0 < L ∧ ∀ i,
      w i ≤ L * q i * (x i + 1) ∧ (0 < x i → L * q i * (x i + 1) = w i) := by
  have hq := weightedLog_price_signs j₀ hw hw₀ hx hb ho
  have hbe := weightedLog_budget_eq j₀ hw₀ (hq.2 j₀ hw₀) hx hb ho
  have hex : ∃ j, 0 < w j ∧ 0 < x j := by
    by_contra hn
    have hz : ∀ i, q i * x i = 0 := by
      intro i
      rcases (hw i).eq_or_lt with hwz | hwp
      · exact weightedLog_ignored_expenditure j₀ hw hw₀ hx hb ho i hwz.symm
      · have hxi : x i = 0 := by
          apply le_antisymm _ (hx i)
          by_contra hnn
          exact hn ⟨i, hwp, lt_of_not_ge hnn⟩
        rw [hxi, mul_zero]
    have hzero : q ⬝ᵥ x = 0 := Finset.sum_eq_zero (fun i _ => hz i)
    linarith only [hbe, hzero, hW]
  obtain ⟨j, hwj, hj⟩ := hex
  let g : Fin n → ℝ := fun i => w i / (x i + 1)
  let L := g j / q j
  have hL : 0 < L := div_pos (div_pos hwj (by linarith)) (hq.2 j hwj)
  have hLg : L * q j = g j := div_mul_cancel₀ _ (hq.2 j hwj).ne'
  refine ⟨hbe, L, hL, fun i => ?_⟩
  rcases (hw i).eq_or_lt with hwz | hwi
  · have hzero := weightedLog_ignored_expenditure j₀ hw hw₀ hx hb ho i hwz.symm
    refine ⟨?_, fun hi => ?_⟩
    · rw [← hwz]
      exact mul_nonneg (mul_nonneg hL.le (hq.1 i)) (by linarith [hx i])
    · have hqi : q i = 0 := (mul_eq_zero.mp hzero).resolve_right hi.ne'
      simp [hqi, ← hwz]
  · have hineq : g i ≤ L * q i := by
      apply (mul_le_mul_iff_left₀ (hq.2 j hwj)).mp
      calc
        g i * q j ≤ g j * q i :=
          weightedLog_exchange_inequality i j (hq.2 i hwi) (hq.2 j hwj) hx hb ho hj
        _ = (L * q i) * q j := by rw [← hLg]; ring
    refine ⟨(div_le_iff₀ (show 0 < x i + 1 by linarith [hx i])).mp hineq, ?_⟩
    intro hi
    have he : g i = L * q i := by
      apply le_antisymm hineq
      apply (mul_le_mul_iff_left₀ (hq.2 j hwj)).mp
      calc
        (L * q i) * q j = g j * q i := by rw [← hLg]; ring
        _ ≤ g i * q j :=
          weightedLog_exchange_inequality j i (hq.2 j hwj) (hq.2 i hwi) hx hb ho hi
    exact ((div_eq_iff (show x i + 1 ≠ 0 by linarith [hx i])).mp he).symm

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Arbitrary transfer prices in the literal Lindahl economy

Kreps I, Problem 15.11(c). Both consumers choose all four consumption coordinates.
No sign restrictions or zero irrelevant transfers are assumed in these budget reductions.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Put the full allocation in the order Alice good 1, Alice good 2, Bob good 1, Bob good 2. -/
def flatten (x : Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ := ![x 0 0, x 0 1, x 1 0, x 1 1]

/-- Reconstruct the full allocation from its four consumption coordinates. -/
def unflatten (y : Fin 4 → ℝ) : Fin 2 → Fin 2 → ℝ := ![![y 0, y 1], ![y 2, y 3]]

/-- Alice ignores both coordinates of Bob's bundle. -/
def aliceWeights : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Bob's additional half-weight falls on Alice's first good only. -/
noncomputable def bobWeights : Fin 4 → ℝ := ![1 / 2, 0, 1, 1]

/-- Alice's four effective prices at normalized ordinary prices `(1,p)`. -/
def alicePrices (p : ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![1 + r 0 1 0, p + r 0 1 1, -r 1 0 0, -r 1 0 1]

/-- Bob's effective prices include his proposed transfers from Alice. -/
def bobPrices (p : ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![-r 0 1 0, -r 0 1 1, 1 + r 1 0 0, p + r 1 0 1]

/-- Flattening and then reconstructing a plan changes nothing. -/
theorem unflatten_flatten (x : Fin 2 → Fin 2 → ℝ) : unflatten (flatten x) = x := by
  funext h i
  fin_cases h <;> fin_cases i <;> rfl

/-- The inverse coordinate conversion preserves all four entries. -/
theorem flatten_unflatten (y : Fin 4 → ℝ) : flatten (unflatten y) = y := by
  funext i
  fin_cases i <;> rfl

/-- Alice's literal utility is the four-coordinate logarithmic objective with zero Bob weights. -/
theorem alice_weightedLog (x : Fin 2 → Fin 2 → ℝ) :
    weightedLog aliceWeights (flatten x) = utility 0 x := by
  simp [weightedLog, aliceWeights, flatten, utility, ownUtility, Fin.sum_univ_succ]

/-- Bob's literal utility is the same objective with the printed externality half-weight. -/
theorem bob_weightedLog (x : Fin 2 → Fin 2 → ℝ) :
    weightedLog bobWeights (flatten x) = utility 1 x := by
  simp [weightedLog, bobWeights, flatten, utility, ownUtility, Fin.sum_univ_succ]
  ring

/-- Alice's full printed budget with arbitrary bilateral transfer prices. -/
theorem alice_general_balance (p r) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim r 0 v = alicePrices p r ⬝ᵥ flatten v.1 - 4 := by
  simp [lindahlBalance, economy, alicePrices, flatten, dotProduct, Fin.sum_univ_succ]
  ring

/-- Bob's full printed budget with arbitrary bilateral transfer prices. -/
theorem bob_general_balance (p r) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy ![1, p] Empty.elim r 1 v = bobPrices p r ⬝ᵥ flatten v.1 - 4 * p := by
  simp [lindahlBalance, economy, bobPrices, flatten, dotProduct, Fin.sum_univ_succ]
  ring

/-- Every nonnegative vector corresponds to an individually admissible full activity plan. -/
theorem unflatten_admissible {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (unflatten y, Empty.elim) ∈ AdmissiblePlan economy := by
  refine ⟨?_, fun f => nomatch f⟩
  intro h i
  fin_cases h <;> fin_cases i <;> exact hy _

/-- Equilibrium full-plan optimality gives two genuine four-coordinate logarithmic problems. -/
theorem lindahl_log_optimization {p r x}
    (he : LindahlEquilibrium economy planUtility ![1, p] Empty.elim r (x, Empty.elim)) :
    (∀ i, 0 ≤ flatten x i) ∧
      (alicePrices p r ⬝ᵥ flatten x ≤ 4) ∧
      (bobPrices p r ⬝ᵥ flatten x ≤ 4 * p) ∧
      (∀ y, (∀ i, 0 ≤ y i) → alicePrices p r ⬝ᵥ y ≤ 4 →
        weightedLog aliceWeights y ≤ weightedLog aliceWeights (flatten x)) ∧
      (∀ y, (∀ i, 0 ≤ y i) → bobPrices p r ⬝ᵥ y ≤ 4 * p →
        weightedLog bobWeights y ≤ weightedLog bobWeights (flatten x)) := by
  have hA := he.budget 0
  have hB := he.budget 1
  rw [alice_general_balance] at hA
  rw [bob_general_balance] at hB
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · intro i; fin_cases i <;> exact he.feasible.1.1 _ _
  · intro y hy hb
    have hh := he.optimal 0 (unflatten y, Empty.elim) (unflatten_admissible hy)
      (by rw [alice_general_balance, flatten_unflatten]; linarith)
    change utility 0 (unflatten y) ≤ utility 0 x at hh
    rw [← alice_weightedLog, ← alice_weightedLog, flatten_unflatten] at hh
    exact hh
  · intro y hy hb
    have hh := he.optimal 1 (unflatten y, Empty.elim) (unflatten_admissible hy)
      (by rw [bob_general_balance, flatten_unflatten]; linarith)
    change utility 1 (unflatten y) ≤ utility 1 x at hh
    rw [← bob_weightedLog, ← bob_weightedLog, flatten_unflatten] at hh
    exact hh

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Global uniqueness of the literal Lindahl equilibrium

Kreps I, Problem 15.11(c). Normalized ordinary prices retain arbitrary signed bilateral
transfer prices initially. Global optimization derives their signs and excludes boundaries.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- **Problem 15.11(c), uniqueness:** at first ordinary price one, every equilibrium has
the exact constructed allocation and all its economically relevant transfer prices. -/
theorem normalized_lindahl_unique {p r x}
    (he : LindahlEquilibrium economy planUtility ![1, p] Empty.elim r (x, Empty.elim)) :
    x = splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) ∧
      p = relativePrice lindahlWeight ∧ r 0 1 0 = subsidy lindahlWeight ∧
      r 0 1 1 = 0 ∧ r 1 0 0 = 0 ∧ r 1 0 1 = 0 := by
  obtain ⟨hx, hbA, hbB, hoA, hoB⟩ := lindahl_log_optimization he
  have hwA : ∀ i, 0 ≤ aliceWeights i := by intro i; fin_cases i <;> norm_num [aliceWeights]
  have hwB : ∀ i, 0 ≤ bobWeights i := by intro i; fin_cases i <;> norm_num [bobWeights]
  have hqA := weightedLog_price_signs 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
  have hqB := weightedLog_price_signs 2 hwB (by norm_num [bobWeights]) hx hbB hoB
  have hAp0 := hqA.2 0 (by norm_num [aliceWeights])
  have hAp1 := hqA.2 1 (by norm_num [aliceWeights])
  have hBp0 := hqB.2 0 (by norm_num [bobWeights])
  have hBn1 := hqB.1 1
  have hAn2 := hqA.1 2
  have hAn3 := hqA.1 3
  norm_num [alicePrices, bobPrices] at hAp0 hAp1 hBp0 hBn1 hAn2 hAn3
  have hp : 0 < p := by linarith only [hAp1, hBn1]
  have hs : 0 < -r 0 1 0 := by linarith only [hBp0]
  have hs1 : -r 0 1 0 < 1 := by linarith only [hAp0]
  obtain ⟨hAe, L, hL, hLA⟩ := weightedLog_mixed_budget_kkt 0 hwA
    (by norm_num [aliceWeights]) hx (by norm_num) hbA hoA
  obtain ⟨hBe, M, hM, hMB⟩ := weightedLog_mixed_budget_kkt 2 hwB
    (by norm_num [bobWeights]) hx (mul_pos (by norm_num) hp) hbB hoB
  have hAz2 := weightedLog_ignored_expenditure 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
    2 (by norm_num [aliceWeights])
  have hAz3 := weightedLog_ignored_expenditure 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
    3 (by norm_num [aliceWeights])
  have hBz1 := weightedLog_ignored_expenditure 2 hwB (by norm_num [bobWeights]) hx hbB hoB
    1 (by norm_num [bobWeights])
  change (-r 1 0 0) * x 1 0 = 0 at hAz2
  change (-r 1 0 1) * x 1 1 = 0 at hAz3
  change (-r 0 1 1) * x 0 1 = 0 at hBz1
  have hLA0 := hLA 0
  have hLA1 := hLA 1
  have hMB0 := hMB 0
  have hMB2 := hMB 2
  have hMB3 := hMB 3
  norm_num [aliceWeights, bobWeights, alicePrices, bobPrices,
    flatten] at hLA0 hLA1 hMB0 hMB2 hMB3
  have ha : 0 ≤ x 0 0 := he.feasible.1.1 0 0
  have hb : 0 ≤ x 0 1 := he.feasible.1.1 0 1
  have hc : 0 ≤ x 1 0 := he.feasible.1.1 1 0
  have hd : 0 ≤ x 1 1 := he.feasible.1.1 1 1
  have hc0 := he.feasible.2 0
  have hc1 := he.feasible.2 1
  norm_num [economy, Fin.sum_univ_two] at hc0 hc1
  replace hAe : (1 + r 0 1 0) * x 0 0 + ((p + r 0 1 1) * x 0 1 +
      ((-r 1 0 0) * x 1 0 + (-r 1 0 1) * x 1 1)) = 4 := by
    simpa [alicePrices, flatten, dotProduct, Fin.sum_univ_succ] using hAe
  replace hBe : (-r 0 1 0) * x 0 0 + ((-r 0 1 1) * x 0 1 +
      ((1 + r 1 0 0) * x 1 0 + (p + r 1 0 1) * x 1 1)) = 4 * p := by
    simpa [bobPrices, flatten, dotProduct, Fin.sum_univ_succ] using hBe
  have hval : x 0 0 + x 1 0 + p * (x 0 1 + x 1 1) = 4 + 4 * p := by
    nlinarith only [hAe, hBe]
  have hclear0 : x 0 0 + x 1 0 = 4 := by
    nlinarith only [hval, hc0, mul_nonneg hp.le (sub_nonneg.mpr hc1)]
  have hclear1 : x 0 1 + x 1 1 = 4 := by
    nlinarith only [hval, hclear0, hp]
  have hbudget : (1 - (-r 0 1 0)) * x 0 0 + p * x 0 1 = 4 := by
    nlinarith only [hAe, hAz2, hAz3, hBz1]
  have hA0 : 0 < x 0 0 → L * (1 - (-r 0 1 0)) * (x 0 0 + 1) = 1 := by
    simpa using hLA0.2
  have hA1 : 0 < x 0 1 → L * p * (x 0 1 + 1) = 1 := by
    intro hi
    have hr : r 0 1 1 = 0 := by nlinarith only [hBz1, hi]
    simpa [hr] using hLA1.2 hi
  have hB0 : 1 ≤ M * (x 1 0 + 1) := by
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hM.le (show 0 ≤ x 1 0 + 1 by linarith)) (show r 1 0 0 ≤ 0 by linarith)
    nlinarith only [hMB2.1, hn]
  have hB1 : 1 ≤ M * p * (x 1 1 + 1) := by
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hM.le (show 0 ≤ x 1 1 + 1 by linarith)) (show r 1 0 1 ≤ 0 by linarith)
    nlinarith only [hMB3.1, hn]
  have hB0e : 0 < x 1 0 → M * (x 1 0 + 1) = 1 := by
    intro hi
    have hr : r 1 0 0 = 0 := by nlinarith only [hAz2, hi]
    simpa [hr] using hMB2.2 hi
  have hB1e : 0 < x 1 1 → M * p * (x 1 1 + 1) = 1 := by
    intro hi
    have hr : r 1 0 1 = 0 := by nlinarith only [hAz3, hi]
    simpa [hr] using hMB3.2 hi
  have hBA : 1 / 2 ≤ M * (-r 0 1 0) * (x 0 0 + 1) := by simpa using hMB0.1
  have hBAe : 0 < x 0 0 → M * (-r 0 1 0) * (x 0 0 + 1) = 1 / 2 := by
    simpa using hMB0.2
  obtain ⟨ha', hb', hc', hd'⟩ := lindahl_kkt_interior ha hb hc hd hclear0 hclear1
    hs hs1 hL hM hbudget hA0 hA1 hB0 hB1 hBA hB0e hB1e hBAe
  obtain ⟨hea, heb, hec, hed, hep, hes⟩ := lindahl_interior_unique ha' hclear0 hclear1 hL hM
    hbudget (hA0 ha') (hA1 hb') (hB0e hc') (hB1e hd') (hBAe ha')
  refine ⟨?_, hep, by linarith only [hes], by nlinarith only [hBz1, hb'],
    by nlinarith only [hAz2, hc'], by nlinarith only [hAz3, hd']⟩
  funext h i
  fin_cases h <;> fin_cases i <;> simp [splitAllocation, hea, heb, hec, hed]

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unrestricted-price uniqueness in the literal Lindahl economy

Kreps I, Problem 15.11(c). The first ordinary price is derived to be positive before
normalizing it. Self-transfers remain irrelevant, as excluded in the book's budgets.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Every Lindahl equilibrium has a strictly positive first ordinary price because
both consumers strictly value Alice's consumption of the first good. -/
theorem lindahl_first_price_positive {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim)) : 0 < p 0 := by
  let y : Fin 2 → Fin 2 → ℝ := ![![x 0 0 + 1, x 0 1], x 1]
  have hym : (y, Empty.elim) ∈ AdmissiblePlan economy := by
    refine ⟨?_, fun f => nomatch f⟩
    intro h i
    fin_cases h <;> fin_cases i <;> simp [y] <;> linarith [he.feasible.1.1 0 0,
      he.feasible.1.1 0 1, he.feasible.1.1 1 0, he.feasible.1.1 1 1]
  have hlog := Real.log_lt_log
    (show 0 < x 0 0 + 1 by linarith [he.feasible.1.1 0 0])
    (show x 0 0 + 1 < x 0 0 + 1 + 1 by linarith)
  have hgainA : planUtility 0 (x, Empty.elim) < planUtility 0 (y, Empty.elim) := by
    simpa [planUtility, utility, ownUtility, y] using hlog
  have hgainB : planUtility 1 (x, Empty.elim) < planUtility 1 (y, Empty.elim) := by
    simp only [planUtility, utility, ownUtility, y, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_true]
    linarith only [hlog]
  have hAchange : lindahlBalance economy p Empty.elim r 0 (y, Empty.elim) =
      lindahlBalance economy p Empty.elim r 0 (x, Empty.elim) + (p 0 + r 0 1 0) := by
    simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two, y]
    ring
  have hBchange : lindahlBalance economy p Empty.elim r 1 (y, Empty.elim) =
      lindahlBalance economy p Empty.elim r 1 (x, Empty.elim) - r 0 1 0 := by
    simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two, y]
    ring
  have hApos : 0 < p 0 + r 0 1 0 := by
    by_contra hn
    have hb : lindahlBalance economy p Empty.elim r 0 (y, Empty.elim) ≤ 0 := by
      linarith only [hAchange, he.budget 0, le_of_not_gt hn]
    exact (not_lt_of_ge (he.optimal 0 _ hym hb)) hgainA
  have hBpos : 0 < -r 0 1 0 := by
    by_contra hn
    have hb : lindahlBalance economy p Empty.elim r 1 (y, Empty.elim) ≤ 0 := by
      linarith only [hBchange, he.budget 1, le_of_not_gt hn]
    exact (not_lt_of_ge (he.optimal 1 _ hym hb)) hgainB
  linarith only [hApos, hBpos]

/-- Scaling all ordinary and transfer prices scales each printed budget balance. -/
theorem lindahl_balance_scale (c : ℝ) (p r) (h : Fin 2) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy (c • p) Empty.elim (fun h j => c • r h j) h v =
      c * lindahlBalance economy p Empty.elim r h v := by
  fin_cases h <;> simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two] <;> ring

/-- Common positive rescaling of every relevant price preserves full-plan equilibrium. -/
theorem lindahl_scale {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim))
    {c : ℝ} (hc : 0 < c) :
    LindahlEquilibrium economy planUtility (c • p) Empty.elim
      (fun h j => c • r h j) (x, Empty.elim) := by
  refine ⟨he.feasible, ?_, ?_, fun f => nomatch f⟩
  · intro h
    rw [lindahl_balance_scale]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (he.budget h)
  · intro h v hv hb
    rw [lindahl_balance_scale] at hb
    exact he.optimal h v hv (by nlinarith only [hb, hc])

/-- **Problem 15.11(c):** global uniqueness up to common positive price scaling and
the irrelevant self-transfers. No boundary or transfer-sign hypothesis is imposed. -/
theorem problem_15_11c_unique {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim)) :
    ∃ c : ℝ, 0 < c ∧ p = c • ![1, relativePrice lindahlWeight] ∧
      x = splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) ∧
      r 0 1 0 = c * subsidy lindahlWeight ∧ r 0 1 1 = 0 ∧ r 1 0 0 = 0 ∧ r 1 0 1 = 0 := by
  have hp := lindahl_first_price_positive he
  let r' : Fin 2 → Fin 2 → Fin 2 → ℝ := fun h j i => r h j i / p 0
  have hnorm : LindahlEquilibrium economy planUtility ![1, p 1 / p 0] Empty.elim
      r' (x, Empty.elim) := by
    have hs := lindahl_scale he (inv_pos.mpr hp)
    have hprice : (p 0)⁻¹ • p = ![1, p 1 / p 0] := by
      funext i
      fin_cases i <;> simp [div_eq_mul_inv, mul_comm, hp.ne']
    have htrans : (fun h j => (p 0)⁻¹ • r h j) = r' := by
      funext h j i
      simp [r', div_eq_mul_inv, mul_comm]
    rwa [hprice, htrans] at hs
  obtain ⟨hx, hpr, hr0, hr1, hr2, hr3⟩ := normalized_lindahl_unique hnorm
  change p 1 / p 0 = relativePrice lindahlWeight at hpr
  change r 0 1 0 / p 0 = subsidy lindahlWeight at hr0
  change r 0 1 1 / p 0 = 0 at hr1
  change r 1 0 0 / p 0 = 0 at hr2
  change r 1 0 1 / p 0 = 0 at hr3
  refine ⟨p 0, hp, ?_, hx, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · simp
    · simpa [mul_comm] using (div_eq_iff hp.ne').mp hpr
  · simpa [mul_comm] using (div_eq_iff hp.ne').mp hr0
  · exact (div_eq_zero_iff.mp hr1).resolve_right hp.ne'
  · exact (div_eq_zero_iff.mp hr2).resolve_right hp.ne'
  · exact (div_eq_zero_iff.mp hr3).resolve_right hp.ne'

end Kreps.EfficiencyAndCore.ExternalityExample

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal Alice–Bob example of Problem 15.2

Kreps I, Problem 15.2, pp. 383–384. Alice has square-root utility and endowment `(2,0)`.
Bob has the printed cubic utility and endowment `(1,3)`. At prices `(1,1)` both consume
`(1,1)`, leaving resources unused. Giving Alice `(2,2)` is a strict Pareto improvement.
Bob's local satiation explains why Proposition 15.2 does not apply.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Alice's square-root utility in the printed example. -/
noncomputable def aliceUtility (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0) + Real.sqrt (x 1)

/-- Bob's printed one-good cubic summand. -/
def bobCubic (t : ℝ) : ℝ := t ^ 3 - 9 * t ^ 2 + 15 * t

/-- Bob's utility, the sum of his cubic evaluations of both goods. -/
def bobUtility (x : Fin 2 → ℝ) : ℝ := bobCubic (x 0) + bobCubic (x 1)

/-- The exact economy in Problem 15.2; consumer `0` is Alice and `1` is Bob. -/
noncomputable def aliceBobEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := ![aliceUtility, bobUtility]
  endowment := ![![2, 0], ![1, 3]]
  endowment_mem := by intro h; fin_cases h <;> intro i <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The example satisfies the chapter's standing assumptions, including continuity. -/
theorem aliceBobEconomy_standing : Standing aliceBobEconomy := by
  refine ⟨fun _ => rfl, ?_, fun f => nomatch f⟩
  intro h
  fin_cases h
  · exact ((continuous_apply 0).sqrt.add (continuous_apply 1).sqrt).continuousOn
  · change ContinuousOn (fun x : Fin 2 → ℝ => bobCubic (x 0) + bobCubic (x 1)) _
    unfold bobCubic
    fun_prop

/-- On Alice's budget of two units, the square-root sum is bounded by two. -/
theorem alice_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 2) : aliceUtility x ≤ 2 := by
  have ha := Real.sq_sqrt (hx 0)
  have hb' := Real.sq_sqrt (hx 1)
  have h0 := Real.sqrt_nonneg (x 0)
  have h1 := Real.sqrt_nonneg (x 1)
  have hd := sq_nonneg (Real.sqrt (x 0) - Real.sqrt (x 1))
  unfold aliceUtility
  nlinarith

/-- The cubic's local maximum is seven on the entire interval relevant to Bob's budget. -/
theorem bob_cubic_bound {t : ℝ} (ht : t ≤ 4) : bobCubic t ≤ 7 := by
  have hp : 0 ≤ (t - 1) ^ 2 * (7 - t) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold bobCubic
  nlinarith

/-- Bob's utility is at most fourteen throughout his budget set at prices `(1,1)`. -/
theorem bob_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 4) : bobUtility x ≤ 14 := by
  have h0 : x 0 ≤ 4 := by linarith [hx 1]
  have h1 : x 1 ≤ 4 := by linarith [hx 0]
  unfold bobUtility
  linarith [bob_cubic_bound h0, bob_cubic_bound h1]

/-- Alice's maximizer on her printed budget is unique. -/
theorem alice_budget_unique {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 2) (hu : 2 ≤ aliceUtility x) : x = ![1, 1] := by
  have ha := Real.sq_sqrt (hx 0)
  have hb' := Real.sq_sqrt (hx 1)
  have h0 := Real.sqrt_nonneg (x 0)
  have h1 := Real.sqrt_nonneg (x 1)
  have heq : Real.sqrt (x 0) + Real.sqrt (x 1) = 2 :=
    le_antisymm (alice_budget_bound hx hb) hu
  have hs0 : Real.sqrt (x 0) = 1 := by
    nlinarith [sq_nonneg (Real.sqrt (x 0) - 1), sq_nonneg (Real.sqrt (x 1) - 1)]
  have hs1 : Real.sqrt (x 1) = 1 := by linarith
  ext i
  fin_cases i
  · change x 0 = 1
    nlinarith
  · change x 1 = 1
    nlinarith

/-- The value seven is attained by Bob's cubic only at one within his budget range. -/
theorem bob_cubic_unique {t : ℝ} (ht : t ≤ 4) (hu : bobCubic t = 7) : t = 1 := by
  have hf : (t - 1) ^ 2 * (7 - t) = 0 := by unfold bobCubic at hu; nlinarith
  have hs : (t - 1) ^ 2 = 0 := (mul_eq_zero.mp hf).resolve_right (by linarith)
  nlinarith [sq_nonneg (t - 1)]

/-- Bob's maximizer on his printed budget is unique despite his local satiation. -/
theorem bob_budget_unique {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 4) (hu : 14 ≤ bobUtility x) : x = ![1, 1] := by
  have h0 : x 0 ≤ 4 := by linarith [hx 1]
  have h1 : x 1 ≤ 4 := by linarith [hx 0]
  have hc0 := bob_cubic_bound h0
  have hc1 := bob_cubic_bound h1
  have he0 : bobCubic (x 0) = 7 := by unfold bobUtility at hu; linarith
  have he1 : bobCubic (x 1) = 7 := by unfold bobUtility at hu; linarith
  ext i
  fin_cases i
  · exact bob_cubic_unique h0 he0
  · exact bob_cubic_unique h1 he1

/-- **Problem 15.2(a):** at prices `(1,1)`, both consumers optimally choose `(1,1)`. -/
theorem problem_15_2a :
    WalrasianEquilibrium aliceBobEconomy ![1, 1] (fun _ => ![1, 1]) Empty.elim := by
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases i <;> norm_num
  · intro h
    fin_cases h <;> norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two]
  · intro h y hy hb
    fin_cases h
    · have hbudget : y 0 + y 1 ≤ 2 := by
        norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
        exact hb
      convert alice_budget_bound hy hbudget using 1 <;> norm_num [aliceBobEconomy, aliceUtility]
    · have hbudget : y 0 + y 1 ≤ 4 := by
        norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
        exact hb
      convert bob_budget_bound hy hbudget using 1 <;>
        norm_num [aliceBobEconomy, bobUtility, bobCubic]
  · intro i
    fin_cases i <;> norm_num [aliceBobEconomy, Fin.sum_univ_two]

/-- The displayed consumption allocation is the only equilibrium allocation at `(1,1)`. -/
theorem aliceBob_equilibrium_unique {x : Fin 2 → Fin 2 → ℝ} {z : Empty → Fin 2 → ℝ}
    (he : WalrasianEquilibrium aliceBobEconomy ![1, 1] x z) : x = fun _ => ![1, 1] := by
  funext h
  have hb := he.budget h
  have ho := he.consumer_optimal h ![1, 1] (by
    intro i; fin_cases i <;> norm_num [aliceBobEconomy]) (by
    fin_cases h <;> norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two])
  fin_cases h
  · apply alice_budget_unique (he.consumption_mem 0)
    · norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
      exact hb
    · norm_num [aliceBobEconomy, aliceUtility] at ho
      exact ho
  · apply bob_budget_unique (he.consumption_mem 1)
    · norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
      exact hb
    · norm_num [aliceBobEconomy, bobUtility, bobCubic] at ho
      exact ho

/-- Giving Alice all of the unused goods while retaining Bob's bundle is feasible. -/
theorem aliceBob_improvement_feasible :
    SociallyFeasible aliceBobEconomy ![![2, 2], ![1, 1]] := by
  refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobEconomy]
  · intro i
    fin_cases i <;> norm_num [aliceBobEconomy, Fin.sum_univ_two]

/-- The feasible improvement makes Alice strictly better off and leaves Bob indifferent. -/
theorem aliceBob_improvement_dominates :
    ParetoDominates aliceBobEconomy ![![2, 2], ![1, 1]] (fun _ => ![1, 1]) := by
  have hs : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor
  · intro h
    fin_cases h
    · simp [aliceBobEconomy, aliceUtility]
      linarith
    · exact le_rfl
  · refine ⟨0, ?_⟩
    simp [aliceBobEconomy, aliceUtility]
    linarith

/-- **Problem 15.2(b):** the exhibited equilibrium allocation is not Pareto efficient. -/
theorem problem_15_2b : ¬ ParetoEfficient aliceBobEconomy (fun _ => ![1, 1]) := by
  intro he
  exact he.2 _ aliceBob_improvement_feasible aliceBob_improvement_dominates

/-- **Problem 15.2(c):** Bob is not locally insatiable, as his unspent equilibrium wealth
also certifies directly through the budget-exhaustion theorem of Chapter 14. -/
theorem problem_15_2c :
    ¬ LocallyInsatiableOn (aliceBobEconomy.consumption 1) (aliceBobEconomy.utility 1) := by
  intro hu
  have hb := proposition_14_4b problem_15_2a hu
  norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb

end Kreps.EfficiencyAndCore

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Feasibility conventions in welfare economics

Kreps I, p. 362 and Problem 15.1, p. 383. Restricting aggregate bundles to the orthant
does not change any feasible allocation or welfare conclusion. It does remove the direct
downward-comprehensiveness proof that an arbitrary separating normal is nonnegative.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Exact resource feasibility, excluding disposal. -/
def ExactlyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ, (∀ f, z f ∈ E.production f) ∧
    (∑ h, x h) = (∑ h, E.endowment h) + ∑ f, z f

/-- Exact resource feasibility implies the book's disposal feasibility. -/
theorem exactlyFeasible_sociallyFeasible {E : Economy H F k} {x}
    (hx : ExactlyFeasible E x) : SociallyFeasible E x := by
  obtain ⟨hm, z, hz, he⟩ := hx
  refine ⟨hm, z, hz, fun i => ?_⟩
  have hh := congrFun he i
  simpa only [Finset.sum_apply, Pi.add_apply] using hh.le

/-- With exact resource feasibility, the technological value bound needs no sign restriction. -/
theorem exact_feasible_value {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {y} (hy : ExactlyFeasible E y) :
    p ⬝ᵥ (∑ h, y h) ≤ ∑ h, wealth E p z h := by
  obtain ⟨_, z', hz', hc⟩ := hy
  rw [hc, dotProduct_add, dotProduct_sum, dotProduct_sum, aggregate_wealth]
  exact add_le_add_right (Finset.sum_le_sum fun f _ => he.firm_optimal f _ (hz' f)) _

/-- The first welfare theorem with exact resource equality permits arbitrary real prices,
as noted on p. 362. Both the equilibrium allocation and comparison set use exact feasibility. -/
theorem first_welfare_exact {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hxe : ExactlyFeasible E x)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ExactlyFeasible E x ∧ ∀ y, ExactlyFeasible E y → ¬ ParetoDominates E y x := by
  exact ⟨hxe, fun y hy hd => (not_lt_of_ge (exact_feasible_value he hy))
    (equation_15_2 he hu hy.1 hd)⟩

/-- The proposed replacement for the aggregate set in Problem 15.1. -/
def NonnegativeAggregateFeasible (E : Economy H F k) : Set (Fin k → ℝ) :=
  nonnegOrthant k ∩ AggregateFeasible E

/-- Restricting the aggregate set leaves feasible allocations exactly unchanged. -/
theorem problem_15_1_feasibility {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k) (x : H → Fin k → ℝ) :
    SociallyFeasible E x ↔ (∀ h, x h ∈ E.consumption h) ∧
      (∑ h, x h) ∈ NonnegativeAggregateFeasible E := by
  constructor
  · intro hx
    refine ⟨hx.1, (fun i => ?_), sociallyFeasible_sum hx⟩
    simp only [Finset.sum_apply]
    exact Finset.sum_nonneg fun h _ => (hX h ▸ hx.1 h) i
  · rintro ⟨hm, _, z, hz, hc⟩
    exact ⟨hm, z, hz, by simpa using hc⟩

/-- The restricted aggregate set remains convex under convex technologies. -/
theorem convex_nonnegativeAggregateFeasible (E : Economy H F k)
    (hY : ∀ f, Convex ℝ (E.production f)) : Convex ℝ (NonnegativeAggregateFeasible E) :=
  (convex_nonnegOrthant k).inter (convex_aggregateFeasible E hY)

/-- Problem 15.1's first-welfare value inequality is simply a restriction of the original. -/
theorem problem_15_1_value {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p) {y}
    (hy : y ∈ NonnegativeAggregateFeasible E) : p ⬝ᵥ y ≤ ∑ h, wealth E p z h :=
  equation_15_1 he hp hy.2

/-- The second welfare theorem still holds with the restricted feasible-allocation definition.
Its proof can use the original downward-comprehensive aggregate set to obtain positive signs. -/
theorem problem_15_1_second [Nonempty H] {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ}
    (hxm : ∀ h, x h ∈ E.consumption h)
    (hxf : (∑ h, x h) ∈ NonnegativeAggregateFeasible E)
    (hx : ∀ y, (∀ h, y h ∈ E.consumption h) →
      (∑ h, y h) ∈ NonnegativeAggregateFeasible E → ¬ ParetoDominates E y x) :
    ∃ E' : Economy H F k, E'.consumption = E.consumption ∧ E'.utility = E.utility ∧
      E'.production = E.production ∧ (∑ h, E'.endowment h) = (∑ h, E.endowment h) ∧
      ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), 0 ≤ p ∧ QuasiEquilibrium E' p x z := by
  apply proposition_15_6 hX hY hc hu
  refine ⟨(problem_15_1_feasibility hX x).mpr ⟨hxm, hxf⟩, fun y hy => ?_⟩
  exact hx y hy.1 ((problem_15_1_feasibility hX y).mp hy).2

/-- A separating normal for the restricted singleton feasible set need not be nonnegative:
utility `x₁-x₂` is continuous, linear and locally insatiable, and `(1,-1)` separates its
strict improvements over zero from the nonnegative feasible set `{0}`. -/
theorem problem_15_1_negative_normal :
    (∀ y : Fin 2 → ℝ, y ∈ ({0} : Set (Fin 2 → ℝ)) → ![1, -1] ⬝ᵥ y ≤ 0) ∧
    (∀ y : Fin 2 → ℝ, 0 < y 0 - y 1 → 0 < ![1, -1] ⬝ᵥ y) ∧
    ¬ (0 : Fin 2 → ℝ) ≤ ![1, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    simp [hy]
  · intro y hy
    simpa [dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hy
  · intro hp
    have hh := hp 1
    norm_num at hh

/-- Aggregate bundles arising from ordinary Pareto improvements: weak gains for all,
and a strict gain for at least one consumer, in contrast with `StrictlyPreferredAggregates`. -/
def ParetoImprovingAggregates (E : Economy H F k) (x : H → Fin k → ℝ) :
    Set (Fin k → ℝ) :=
  {v | ∃ y : H → Fin k → ℝ, (∀ h, y h ∈ E.consumption h) ∧
    ParetoDominates E y x ∧ v = ∑ h, y h}

/-- Strict improvement for everyone implies ordinary Pareto improvement in a nonempty economy. -/
theorem strictlyPreferred_subset_pareto [Nonempty H] (E : Economy H F k) (x) :
    StrictlyPreferredAggregates E x ⊆ ParetoImprovingAggregates E x := by
  rintro v ⟨y, hy, hv⟩
  exact ⟨y, fun h => (hy h).1,
    ⟨fun h => (hy h).2.le, Classical.arbitrary H, (hy _).2⟩, hv⟩

/-- **Problem 15.3:** under local insatiability, the same weak hyperplanes support the
ordinary and strict Pareto-improvement sets. The strict set is convenient because its
convexity follows directly from convex preferences, without additional limiting arguments. -/
theorem problem_15_3 [Nonempty H] (E : Economy H F k)
    (hc : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (x) :
    Convex ℝ (StrictlyPreferredAggregates E x) ∧
      ∀ p : Fin k → ℝ, ∀ s : ℝ,
        (∀ v ∈ ParetoImprovingAggregates E x, s ≤ p ⬝ᵥ v) ↔
          (∀ v ∈ StrictlyPreferredAggregates E x, s ≤ p ⬝ᵥ v) := by
  refine ⟨convex_strictlyPreferredAggregates E hc x, fun p s => ⟨?_, ?_⟩⟩
  · intro hs v hv
    exact hs v (strictlyPreferred_subset_pareto E x hv)
  · rintro hs v ⟨y, hy, hd, rfl⟩
    exact support_on_weak_improvements hu hs hy hd.1

end Kreps.EfficiencyAndCore

set_option linter.style.longLine false
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Complete
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.TransitivePref
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Rational
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.PrefChoice
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.UtilityPref
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Represents
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Strict
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Indifferent
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.utilityPref_rational
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.NonnegativeOrthant
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.LocallyInsatiable
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Mix
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.ConvexMenu
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.ConvexPreference
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.StrictlyConvexPreference
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.ConcaveUtility
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.QuasiConcaveUtility
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.StrictlyQuasiConcaveUtility
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.PositivePrices
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.ZeroBundle
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.Expenditure
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.BudgetSet
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.expenditure_zero
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.expenditure_nonneg
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_nonempty
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.commodity_expenditure_le
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_coordinate_bound
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_zero
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.expenditure_continuous
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_isClosed
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_isCompact
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.expenditure_mix
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_convex
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.ScalePrices
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.expenditure_scalePrices
#print axioms Kreps.EfficiencyAndCore.ConsumerDemand.budgetSet_scale
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.nonnegOrthant
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.mem_nonnegOrthant_iff
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.range_val_nonnegativeOrthant
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convexCombination_apply
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_nonnegOrthant
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_1_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_2_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_3_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_4_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_5_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_C_6_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_figure_2_C_1
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_figure_2_C_4
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_figure_2_C_5
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_figure_2_C_6
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.not_convex_figure_2_C_2
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.not_convex_figure_2_C_3
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.StrictlyPositive
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.definition_2_D_1
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetHyperplane
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.image_val_krepsBudgetSet
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_zero_wealth
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetHyperplane_orthogonal
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetLine_two_goods
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_subset_of_price_fall
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_ssubset_of_price_fall
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetLine_steeper
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.convex_budgetSet
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSetOn
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSetOn_nonnegOrthant
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_D_3b
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_D_3a
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_D_4_income
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_D_4_consumption
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.figure_2_D_4_set
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_D_4
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_D_1
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_D_2
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.PWDomain
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.DemandCorrespondence
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.DemandFunction
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.HomogeneousZeroCorr
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.WalrasLawCorr
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.HomogeneousZero
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.WalrasLaw
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.toCorrespondence
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.homogeneousZero_iff_corr
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.walrasLaw_iff_corr
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.pwDomain_smul
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_smul
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.vertex_mem_budgetSet
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_eq_imp_proportional
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.demand_depends_only_on_budget
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.walrasianBudgetFamily
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.budgetSet_infinite
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.finite_not_mem_walrasianBudgetFamily
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.normalize_price
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.normalize_wealth
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.priceEffect
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.wealthEffect
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.priceJacobian
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.wealthJacobian
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.prod_eq_sum_single
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.deriv_apply_eq
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.deriv_apply_eq_mulVec
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.engelFunction
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.wealthExpansionPath
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.NormalAt
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.InferiorAt
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.NormalDemand
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.GiffenAt
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.inferiorAt_iff_not_normalAt
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.priceEffect_fderiv
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.demand_2_E_1
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_E_1_homogeneous
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.demand_2_E_1_expenditure
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_E_1_walras_iff
#print axioms Kreps.EfficiencyAndCore.ConsumerChoice.exercise_2_E_7
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.FullMenus
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.ChoiceRule
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.FeasibleOn
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Feasible
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.FiniteNonempty
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.CoherentOn
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Coherent
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Complete
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.TransitivePref
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Rational
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.PrefChoice
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.UtilityPref
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.UtilityChoice
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Represents
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Revealed
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Strict
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.Indifferent
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.NoBetterThan
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.complete_refl
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.prefChoice_feasible
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.feasible_empty
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.represents_choice
#print axioms Kreps.EfficiencyAndCore.PreferenceProperties.coherent_iff_on_full
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.euclidDist
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.euclidDist_nonneg
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.euclidDist_comm
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.abs_sub_le_euclidDist
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.dist_le_euclidDist
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.euclidDist_le_sqrt_mul_dist
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.euclidDist_add_const
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.exists_pos_le_of_pos
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.RationalOn
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.restrictPref
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.RepresentsOn
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.utilityPref
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.PrefMonotone
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.PrefStronglyMonotone
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.LocallyNonsatiated
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.upperContour
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.lowerContour
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.indifferenceSet
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.PrefConvex
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.PrefStrictlyConvex
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.Homothetic
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.quasilinearDomain
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.unitVec
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.QuasilinearWrt
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.PrefContinuous
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.walrasianDemandOn
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.walrasianDemand
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.walrasianDemandPref
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.indirectUtilityOn
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.indirectUtility
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.mem_walrasianDemand_iff
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.walrasianDemand_eq_pref
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.walrasianDemand_eq_pref_of_represents
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.indirectUtilityOn_eq_of_mem
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.indirectUtility_eq_of_mem
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.rationalOn_iff_rational
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.representsOn_iff_represents
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.RepresentsOn.rationalOn
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.RepresentsOn.strict_iff
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.RepresentsOn.indifferent_iff
#print axioms Kreps.EfficiencyAndCore.ClassicalDemand.representsOn_utilityPref
#print axioms Kreps.EfficiencyAndCore.convex_upper_of_strictlyConvex
#print axioms Kreps.EfficiencyAndCore.exists_worst
#print axioms Kreps.EfficiencyAndCore.avg_pref
#print axioms Kreps.EfficiencyAndCore.avg_strict
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.mk
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.consumption
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.utility
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.endowment
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.endowment_mem
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.production
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.production_nonempty
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.share
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.share_nonneg
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.Economy.share_sum
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.wealth
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.mk
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.consumption_mem
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.budget
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.consumer_optimal
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.production_mem
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.firm_optimal
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.clearing
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.SociallyFeasible
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.WalrasianEquilibrium.sociallyFeasible
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.wealth_scale
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.proposition_14_4a
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.LocallyInsatiableOn
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.GloballyInsatiableOn
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.LocallyInsatiableOn.globally
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.proposition_14_4b
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.proposition_14_4c
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.equilibrium_profit_nonneg
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.endowment_affordable
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.aggregate_wealth
#print axioms Kreps.EfficiencyAndCore.GeneralEquilibrium.proposition_14_4e_walras
#print axioms Kreps.EfficiencyAndCore.Standing
#print axioms Kreps.EfficiencyAndCore.ParetoDominates
#print axioms Kreps.EfficiencyAndCore.ParetoEfficient
#print axioms Kreps.EfficiencyAndCore.AggregateFeasible
#print axioms Kreps.EfficiencyAndCore.sociallyFeasible_sum
#print axioms Kreps.EfficiencyAndCore.better_cheaper
#print axioms Kreps.EfficiencyAndCore.weakly_preferred_cost
#print axioms Kreps.EfficiencyAndCore.strictly_preferred_cost
#print axioms Kreps.EfficiencyAndCore.dot_mono
#print axioms Kreps.EfficiencyAndCore.equation_15_1
#print axioms Kreps.EfficiencyAndCore.equation_15_2
#print axioms Kreps.EfficiencyAndCore.proposition_15_2
#print axioms Kreps.EfficiencyAndCore.locallyInsatiable_of_demand
#print axioms Kreps.EfficiencyAndCore.demand_locallyNonsatiated
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.mk
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.price_ne_zero
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.consumption_mem
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.production_mem
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.firm_optimal
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.budget
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.support
#print axioms Kreps.EfficiencyAndCore.QuasiEquilibrium.clearing
#print axioms Kreps.EfficiencyAndCore.proposition_15_4_forward
#print axioms Kreps.EfficiencyAndCore.proposition_15_4_forward_of_insatiable
#print axioms Kreps.EfficiencyAndCore.scale_down_improvement
#print axioms Kreps.EfficiencyAndCore.proposition_15_4_individual
#print axioms Kreps.EfficiencyAndCore.proposition_15_4_converse
#print axioms Kreps.EfficiencyAndCore.proposition_15_5a
#print axioms Kreps.EfficiencyAndCore.proposition_15_5a_aggregate
#print axioms Kreps.EfficiencyAndCore.budgets_of_aggregate
#print axioms Kreps.EfficiencyAndCore.proposition_15_5b
#print axioms Kreps.EfficiencyAndCore.proposition_15_5c
#print axioms Kreps.EfficiencyAndCore.satiatedEconomy
#print axioms Kreps.EfficiencyAndCore.satiatedEconomy_standing
#print axioms Kreps.EfficiencyAndCore.zeroPrice_counterexample
#print axioms Kreps.EfficiencyAndCore.coalitionShare
#print axioms Kreps.EfficiencyAndCore.CoalitionFeasible
#print axioms Kreps.EfficiencyAndCore.Blocks
#print axioms Kreps.EfficiencyAndCore.InCore
#print axioms Kreps.EfficiencyAndCore.ExchangeCoalitionFeasible
#print axioms Kreps.EfficiencyAndCore.exchangeCoalitionFeasible_iff
#print axioms Kreps.EfficiencyAndCore.ExchangeCore
#print axioms Kreps.EfficiencyAndCore.definition_15_7
#print axioms Kreps.EfficiencyAndCore.coalition_wealth
#print axioms Kreps.EfficiencyAndCore.coalition_value_bound
#print axioms Kreps.EfficiencyAndCore.equilibrium_inCore
#print axioms Kreps.EfficiencyAndCore.proposition_15_8
#print axioms Kreps.EfficiencyAndCore.exchangeCore_pareto
#print axioms Kreps.EfficiencyAndCore.exchangeCore_individuallyRational
#print axioms Kreps.EfficiencyAndCore.ruleOne
#print axioms Kreps.EfficiencyAndCore.ruleTwo
#print axioms Kreps.EfficiencyAndCore.ruleThree
#print axioms Kreps.EfficiencyAndCore.ruleFour
#print axioms Kreps.EfficiencyAndCore.ruleFive
#print axioms Kreps.EfficiencyAndCore.coalitionShare_nonneg
#print axioms Kreps.EfficiencyAndCore.coalitionShare_univ
#print axioms Kreps.EfficiencyAndCore.proposition_15_9a_one
#print axioms Kreps.EfficiencyAndCore.proposition_15_9a_three
#print axioms Kreps.EfficiencyAndCore.proposition_15_9a_five
#print axioms Kreps.EfficiencyAndCore.crs_profit_zero
#print axioms Kreps.EfficiencyAndCore.proposition_15_9b
#print axioms Kreps.EfficiencyAndCore.proposition_15_9b_all
#print axioms Kreps.EfficiencyAndCore.replica
#print axioms Kreps.EfficiencyAndCore.EqualTreatment
#print axioms Kreps.EfficiencyAndCore.typeAllocation
#print axioms Kreps.EfficiencyAndCore.typeAllocation_equalTreatment
#print axioms Kreps.EfficiencyAndCore.proposition_15_10
#print axioms Kreps.EfficiencyAndCore.identical_budget_unique
#print axioms Kreps.EfficiencyAndCore.problem_15_8
#print axioms Kreps.EfficiencyAndCore.problem_15_9
#print axioms Kreps.EfficiencyAndCore.replica_equilibrium
#print axioms Kreps.EfficiencyAndCore.equilibrium_in_all_replica_cores
#print axioms Kreps.EfficiencyAndCore.SeparationSupport.duality_exists_dot_of_clm
#print axioms Kreps.EfficiencyAndCore.SeparationSupport.appendixMG_exists_ne_zero_vec
#print axioms Kreps.EfficiencyAndCore.SeparationSupport.theorem_M_G_3
#print axioms Kreps.EfficiencyAndCore.SeparationSupport.theorem_M_G_2_ii
#print axioms Kreps.EfficiencyAndCore.exists_rounding
#print axioms Kreps.EfficiencyAndCore.sum_replica_filter
#print axioms Kreps.EfficiencyAndCore.StrictlyPreferredAggregates
#print axioms Kreps.EfficiencyAndCore.convex_strict_contour
#print axioms Kreps.EfficiencyAndCore.convex_strictlyPreferredAggregates
#print axioms Kreps.EfficiencyAndCore.convex_aggregateFeasible
#print axioms Kreps.EfficiencyAndCore.aggregateFeasible_downward
#print axioms Kreps.EfficiencyAndCore.efficient_disjoint_strictAggregates
#print axioms Kreps.EfficiencyAndCore.support_on_weak_improvements
#print axioms Kreps.EfficiencyAndCore.efficient_supporting_prices
#print axioms Kreps.EfficiencyAndCore.ImprovingTrades
#print axioms Kreps.EfficiencyAndCore.ImprovingHull
#print axioms Kreps.EfficiencyAndCore.replica_core_disjoint
#print axioms Kreps.EfficiencyAndCore.convex_strictNegative
#print axioms Kreps.EfficiencyAndCore.negative_orthant_bound
#print axioms Kreps.EfficiencyAndCore.all_replica_cores_quasi
#print axioms Kreps.EfficiencyAndCore.positive_bundle_value
#print axioms Kreps.EfficiencyAndCore.proposition_15_12
#print axioms Kreps.EfficiencyAndCore.feasible_of_replica_one
#print axioms Kreps.EfficiencyAndCore.product_increase_locally_insatiable
#print axioms Kreps.EfficiencyAndCore.exists_positive_exchange_wealth
#print axioms Kreps.EfficiencyAndCore.quasi_prices_positive
#print axioms Kreps.EfficiencyAndCore.quasi_positive_prices_equilibrium
#print axioms Kreps.EfficiencyAndCore.proposition_15_11
#print axioms Kreps.EfficiencyAndCore.StrictBlocks
#print axioms Kreps.EfficiencyAndCore.strictBlocks_blocks
#print axioms Kreps.EfficiencyAndCore.problem_15_6
#print axioms Kreps.EfficiencyAndCore.replica_blocking_mono
#print axioms Kreps.EfficiencyAndCore.replica_feasible
#print axioms Kreps.EfficiencyAndCore.replica_core_antitone
#print axioms Kreps.EfficiencyAndCore.cover_opposite_trades
#print axioms Kreps.EfficiencyAndCore.cover_zero_midpoint
#print axioms Kreps.EfficiencyAndCore.cover_budget_translation
#print axioms Kreps.EfficiencyAndCore.special_coalition_identity
#print axioms Kreps.EfficiencyAndCore.special_nonneg_eventually
#print axioms Kreps.EfficiencyAndCore.exercise_18_B_4
#print axioms Kreps.EfficiencyAndCore.exists_balancing_weights
#print axioms Kreps.EfficiencyAndCore.proportionalEconomy
#print axioms Kreps.EfficiencyAndCore.proportionalEconomy_total_endowment
#print axioms Kreps.EfficiencyAndCore.proportionalEconomy_wealth
#print axioms Kreps.EfficiencyAndCore.proposition_15_6
#print axioms Kreps.EfficiencyAndCore.differential_coalition_blocks
#print axioms Kreps.EfficiencyAndCore.differential_large_replica
#print axioms Kreps.EfficiencyAndCore.interior_direction_feasible
#print axioms Kreps.EfficiencyAndCore.optimal_derivative_kernel
#print axioms Kreps.EfficiencyAndCore.interior_optimal_marginals
#print axioms Kreps.EfficiencyAndCore.efficient_common_marginals
#print axioms Kreps.EfficiencyAndCore.differential_core_convergence
#print axioms Kreps.EfficiencyAndCore.boundaryUtility
#print axioms Kreps.EfficiencyAndCore.quasiOnlyEconomy
#print axioms Kreps.EfficiencyAndCore.quasiOnlyAllocation
#print axioms Kreps.EfficiencyAndCore.quasiOnly_standing
#print axioms Kreps.EfficiencyAndCore.sqrt_mixture_bound
#print axioms Kreps.EfficiencyAndCore.quasiOnly_concave
#print axioms Kreps.EfficiencyAndCore.quasiOnly_convex_preferences
#print axioms Kreps.EfficiencyAndCore.locallyInsatiable_of_coordinate
#print axioms Kreps.EfficiencyAndCore.quasiOnly_locally_insatiable
#print axioms Kreps.EfficiencyAndCore.quasiOnly_feasible
#print axioms Kreps.EfficiencyAndCore.quasiOnly_pareto
#print axioms Kreps.EfficiencyAndCore.quasiOnly_quasi
#print axioms Kreps.EfficiencyAndCore.boundary_better_affordable
#print axioms Kreps.EfficiencyAndCore.problem_15_4_no_redistribution
#print axioms Kreps.EfficiencyAndCore.singleton_not_blocks
#print axioms Kreps.EfficiencyAndCore.twoConsumer_core_iff
#print axioms Kreps.EfficiencyAndCore.quasiOnly_monotone
#print axioms Kreps.EfficiencyAndCore.core_need_not_be_walrasian
#print axioms Kreps.EfficiencyAndCore.ActivityPlan
#print axioms Kreps.EfficiencyAndCore.AdmissiblePlan
#print axioms Kreps.EfficiencyAndCore.FeasiblePlan
#print axioms Kreps.EfficiencyAndCore.lindahlProfit
#print axioms Kreps.EfficiencyAndCore.lindahlBalance
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium.mk
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium.feasible
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium.budget
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium.optimal
#print axioms Kreps.EfficiencyAndCore.LindahlEquilibrium.firm_optimal
#print axioms Kreps.EfficiencyAndCore.PlanLocallyInsatiable
#print axioms Kreps.EfficiencyAndCore.continuous_lindahlBalance
#print axioms Kreps.EfficiencyAndCore.lindahl_consumer_transfers_cancel
#print axioms Kreps.EfficiencyAndCore.sum_lindahlBalance
#print axioms Kreps.EfficiencyAndCore.lindahl_weakly_preferred_balance
#print axioms Kreps.EfficiencyAndCore.lindahl_strictly_preferred_balance
#print axioms Kreps.EfficiencyAndCore.proposition_15_13
#print axioms Kreps.EfficiencyAndCore.log_tangent_bound
#print axioms Kreps.EfficiencyAndCore.log_tangent_strict
#print axioms Kreps.EfficiencyAndCore.weighted_log_support
#print axioms Kreps.EfficiencyAndCore.weighted_log_support_strict
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ownUtility
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.economy
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.utility
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planUtility
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.transfers
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.alice_balance
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.bob_balance
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.splitAllocation
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.split_feasible
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.own_choice_comparison
#print axioms Kreps.EfficiencyAndCore.logPlanner
#print axioms Kreps.EfficiencyAndCore.logPlanner_bounds
#print axioms Kreps.EfficiencyAndCore.logPlanner_support
#print axioms Kreps.EfficiencyAndCore.logPlanner_max
#print axioms Kreps.EfficiencyAndCore.logPlanner_strict
#print axioms Kreps.EfficiencyAndCore.UtilitySeparation.paretoFrontier
#print axioms Kreps.EfficiencyAndCore.UtilitySeparation.proposition_16_E_2_i
#print axioms Kreps.EfficiencyAndCore.UtilitySeparation.strongDual_apply_eq_sum
#print axioms Kreps.EfficiencyAndCore.UtilitySeparation.weak_frontier_support
#print axioms Kreps.EfficiencyAndCore.UtilitySeparation.proposition_16_E_2_ii
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.feasibleSet
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.Efficient
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.feasible_convex
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.log_mix
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.utility_concave
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.efficient_weights
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.plannerAllocation
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planner_feasible
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.feasible_alice_bounds
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.fill_disposal
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.split_welfare
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planner_max
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planner_strict_alice
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planner_unique
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.planner_efficient
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11a
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahlWeight
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.plannerA
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.plannerB
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.relativePrice
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.subsidy
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahlWeight_facts
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_allocation_bounds
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.marginal_identities
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_budgets
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11c_lindahl
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_planner
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11c_efficient
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_kkt_interior
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_interior_invariants
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_positive_root_unique
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_exact_invariants
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_interior_unique
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.own_increase
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.own_lns
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_prices_positive
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_budget_eq
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_clearing_eq
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.positive_derivative_gain
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.expensive_good_less
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.expensive_good_less_swapped
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_prices_equal
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.balanced_max
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.balanced_strict
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_allocation
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.ordinary_equilibrium
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11b_equilibria
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11b_inefficient
#print axioms Kreps.EfficiencyAndCore.weightedLog
#print axioms Kreps.EfficiencyAndCore.weightedLog_line_derivative
#print axioms Kreps.EfficiencyAndCore.weightedLog_increase
#print axioms Kreps.EfficiencyAndCore.weightedLog_budget_eq
#print axioms Kreps.EfficiencyAndCore.weightedLog_exchange_inequality
#print axioms Kreps.EfficiencyAndCore.weightedLog_budget_kkt
#print axioms Kreps.EfficiencyAndCore.weightedLog_monotone
#print axioms Kreps.EfficiencyAndCore.weightedLog_price_signs
#print axioms Kreps.EfficiencyAndCore.weightedLog_ignored_expenditure
#print axioms Kreps.EfficiencyAndCore.weightedLog_mixed_budget_kkt
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.flatten
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.unflatten
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.aliceWeights
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.bobWeights
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.alicePrices
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.bobPrices
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.unflatten_flatten
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.flatten_unflatten
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.alice_weightedLog
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.bob_weightedLog
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.alice_general_balance
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.bob_general_balance
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.unflatten_admissible
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_log_optimization
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.normalized_lindahl_unique
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_first_price_positive
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_balance_scale
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.lindahl_scale
#print axioms Kreps.EfficiencyAndCore.ExternalityExample.problem_15_11c_unique
#print axioms Kreps.EfficiencyAndCore.aliceUtility
#print axioms Kreps.EfficiencyAndCore.bobCubic
#print axioms Kreps.EfficiencyAndCore.bobUtility
#print axioms Kreps.EfficiencyAndCore.aliceBobEconomy
#print axioms Kreps.EfficiencyAndCore.aliceBobEconomy_standing
#print axioms Kreps.EfficiencyAndCore.alice_budget_bound
#print axioms Kreps.EfficiencyAndCore.bob_cubic_bound
#print axioms Kreps.EfficiencyAndCore.bob_budget_bound
#print axioms Kreps.EfficiencyAndCore.alice_budget_unique
#print axioms Kreps.EfficiencyAndCore.bob_cubic_unique
#print axioms Kreps.EfficiencyAndCore.bob_budget_unique
#print axioms Kreps.EfficiencyAndCore.problem_15_2a
#print axioms Kreps.EfficiencyAndCore.aliceBob_equilibrium_unique
#print axioms Kreps.EfficiencyAndCore.aliceBob_improvement_feasible
#print axioms Kreps.EfficiencyAndCore.aliceBob_improvement_dominates
#print axioms Kreps.EfficiencyAndCore.problem_15_2b
#print axioms Kreps.EfficiencyAndCore.problem_15_2c
#print axioms Kreps.EfficiencyAndCore.ExactlyFeasible
#print axioms Kreps.EfficiencyAndCore.exactlyFeasible_sociallyFeasible
#print axioms Kreps.EfficiencyAndCore.exact_feasible_value
#print axioms Kreps.EfficiencyAndCore.first_welfare_exact
#print axioms Kreps.EfficiencyAndCore.NonnegativeAggregateFeasible
#print axioms Kreps.EfficiencyAndCore.problem_15_1_feasibility
#print axioms Kreps.EfficiencyAndCore.convex_nonnegativeAggregateFeasible
#print axioms Kreps.EfficiencyAndCore.problem_15_1_value
#print axioms Kreps.EfficiencyAndCore.problem_15_1_second
#print axioms Kreps.EfficiencyAndCore.problem_15_1_negative_normal
#print axioms Kreps.EfficiencyAndCore.ParetoImprovingAggregates
#print axioms Kreps.EfficiencyAndCore.strictlyPreferred_subset_pareto
#print axioms Kreps.EfficiencyAndCore.problem_15_3
