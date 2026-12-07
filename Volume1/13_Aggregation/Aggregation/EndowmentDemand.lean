/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.Consumer.IndirectUtility

/-!
# Consumer demand with endowment income

Kreps, Proposition 13.4, p. 315. The parameter space consists of strictly positive
prices and arbitrary nonnegative endowments, including the zero endowment. The
continuous map from these parameters to the ordinary price-income problem discharges
all existence and continuity hypotheses using the already proved Chapter 3 results.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Topology

/-- Positive prices and a nonnegative endowment, the parameter domain of the CP-E. -/
abbrev EndowmentParameters (k : ℕ) := PositivePrices k × NonnegativeOrthant k

/-- The value of the endowment at current prices, as nonnegative money income. -/
def endowmentWealth {k : ℕ} (p : PositivePrices k) (e : NonnegativeOrthant k) : ℝ≥0 :=
  ⟨Expenditure p e, expenditure_nonneg p e⟩

/-- The CP-E is the ordinary consumer problem at endowment-valued income. -/
def EndowmentDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Set (NonnegativeOrthant k) :=
  MarshallianDemand u p (endowmentWealth p e)

/-- The value of the CP-E objective. -/
noncomputable def EndowmentValue {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ℝ :=
  IndirectUtility u p (endowmentWealth p e)

/-- The endowment-to-income parameter map is continuous, also at zero endowment. -/
theorem continuous_endowmentParameters {k : ℕ} :
    Continuous (fun θ : EndowmentParameters k => (θ.1, endowmentWealth θ.1 θ.2)) := by
  apply continuous_fst.prodMk
  exact expenditure_joint_continuous.subtype_mk _

/-- Continuous changes of parameters preserve the sequential closed-graph property. -/
theorem sequentialUpper_comp {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] {A : P → Set X} (hA : SequentialUpper A)
    {f : Q → P} (hf : Continuous f) : SequentialUpper (fun q => A (f q)) := by
  intro q x q₀ x₀ hq hx hm
  exact hA (fun n => f (q n)) x (f q₀) x₀ (hf.continuousAt.tendsto.comp hq) hx hm

/-- A continuous parameter map pulls back local compact bounds. -/
theorem localCompactBound_comp {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace X] {A : P → Set X} (hA : LocalCompactBound A)
    {f : Q → P} (hf : Continuous f) : LocalCompactBound (fun q => A (f q)) := by
  intro q
  obtain ⟨K, hK, hlocal⟩ := hA (f q)
  exact ⟨K, hK, hf.continuousAt.eventually hlocal⟩

/-- **Proposition 13.4(a)** (Kreps, p. 315). The CP-E has a solution for every
strictly positive price vector and nonnegative endowment. -/
theorem proposition_13_4_a {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : (EndowmentDemand u p e).Nonempty :=
  proposition_3_1b hu p (endowmentWealth p e)

/-- **Proposition 13.4(a)**: the supremum is attained and is a finite real utility value. -/
theorem proposition_13_4_a_value {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∃ x ∈ EndowmentDemand u p e, EndowmentValue u p e = u x := by
  obtain ⟨x, hx⟩ := proposition_13_4_a hu p e
  exact ⟨x, hx, indirectUtility_eq_of_mem hx⟩

/-- **Proposition 13.4(b)**: quasi-concavity makes the entire endowment-demand set convex. -/
theorem proposition_13_4_b_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (EndowmentDemand u p e) :=
  proposition_3_1c_convex hu p (endowmentWealth p e)

/-- **Proposition 13.4(b)**: strict quasi-concavity and continuity give exactly one solution. -/
theorem proposition_13_4_b_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u)
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ∃! x, x ∈ EndowmentDemand u p e :=
  proposition_3_1c_unique hc hu p (endowmentWealth p e)

/-- **Proposition 13.4(c)**: endowment demand is upper semicontinuous in the book's
sequential convention and locally bounded, and indirect utility is continuous. -/
theorem proposition_13_4_c {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    SequentialUpper (fun θ : EndowmentParameters k => EndowmentDemand u θ.1 θ.2) ∧
      LocalCompactBound (fun θ : EndowmentParameters k => EndowmentDemand u θ.1 θ.2) ∧
      Continuous (fun θ : EndowmentParameters k => EndowmentValue u θ.1 θ.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ x θ₀ x₀ hθ hx hm
    exact proposition_3_3b hu (fun n => ((θ n).1, endowmentWealth (θ n).1 (θ n).2))
      x (θ₀.1, endowmentWealth θ₀.1 θ₀.2) x₀
      (continuous_endowmentParameters.continuousAt.tendsto.comp hθ) hx hm
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu
      (θ.1, endowmentWealth θ.1 θ.2)
    refine ⟨K, hK, ?_⟩
    exact continuous_endowmentParameters.continuousAt.eventually hlocal
  · change Continuous ((fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) ∘
      (fun θ : EndowmentParameters k => (θ.1, endowmentWealth θ.1 θ.2)))
    exact (proposition_3_3c hu).comp continuous_endowmentParameters

/-- Endowment wealth changes by the same positive factor as all prices. -/
theorem endowmentWealth_scale {k : ℕ} (p : PositivePrices k) (e : NonnegativeOrthant k)
    {a : ℝ} (ha : 0 < a) :
    (endowmentWealth (ScalePrices a ha p) e : ℝ) = a * endowmentWealth p e :=
  expenditure_scalePrices a ha p e

/-- **Proposition 13.4(d)**: demand and value are homogeneous of degree zero in prices
when the endowment is held fixed. -/
theorem proposition_13_4_d {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    EndowmentDemand u (ScalePrices a ha p) e = EndowmentDemand u p e ∧
      EndowmentValue u (ScalePrices a ha p) e = EndowmentValue u p e := by
  have hb : BudgetSet (ScalePrices a ha p) (endowmentWealth (ScalePrices a ha p) e) =
      BudgetSet p (endowmentWealth p e) := by
    ext x
    change Expenditure (ScalePrices a ha p) x ≤ Expenditure (ScalePrices a ha p) e ↔
      Expenditure p x ≤ Expenditure p e
    rw [expenditure_scalePrices, expenditure_scalePrices, mul_le_mul_iff_right₀ ha]
  exact ⟨by simp only [EndowmentDemand, MarshallianDemand, hb],
    by simp only [EndowmentValue, IndirectUtility, hb]⟩

/-- **Proposition 13.4(e)**: a locally insatiable consumer spends exactly the value
of her endowment at every solution. -/
theorem proposition_13_4_e {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    (e : NonnegativeOrthant k) {x : NonnegativeOrthant k} (hx : x ∈ EndowmentDemand u p e) :
    Expenditure p x = Expenditure p e := proposition_3_1d hu p (endowmentWealth p e) hx

end Kreps.Aggregation
