/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ExcessDemand

/-!
# Continuous excess-demand functions

Corollary 13.7 and the uniqueness part of Problem 13.5. Strict convexity of preferences
is a primitive hypothesis; neither singleton demand nor continuity of a selection is assumed.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Pointwise Topology

/-- Strict convexity of utility-induced preference is the strict quasi-concavity condition. -/
theorem strictlyQuasiConcave_of_preference {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u := by
  intro x y hxy h a ha
  exact lt_of_not_ge (hc x y hxy h a ha).2

/-- Strict quasi-concavity gives strictly convex represented preferences. -/
theorem strictlyConvexPreference_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u) :
    StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u) := by
  intro x y hxy h a ha
  exact ⟨(hc x y hxy h a ha).le, not_le.mpr (hc x y hxy h a ha)⟩

/-- Choose an actual optimizer, whose existence follows from continuity of utility. -/
noncomputable def endowmentSelection {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    NonnegativeOrthant k := Classical.choose (proposition_13_4_a hu p e)

/-- The selected consumption bundle solves the endowment consumer problem. -/
theorem endowmentSelection_mem {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    endowmentSelection u hu p e ∈ EndowmentDemand u p e :=
  Classical.choose_spec (proposition_13_4_a hu p e)

/-- Strictly convex preferences make the entire consumption correspondence a singleton. -/
theorem endowmentDemand_singleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    EndowmentDemand u p e = {endowmentSelection u hu p e} := by
  obtain ⟨x, _, huniq⟩ := proposition_13_4_b_unique hu
    (strictlyQuasiConcave_of_preference hc) p e
  ext z
  constructor
  · intro hz
    exact (huniq z hz).trans (huniq _ (endowmentSelection_mem u hu p e)).symm
  · intro hz
    rw [Set.mem_singleton_iff.mp hz]
    exact endowmentSelection_mem u hu p e

/-- The endowment demand selection is jointly continuous under strict convexity. -/
theorem endowmentSelection_continuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    Continuous (fun θ : EndowmentParameters k => endowmentSelection u hu θ.1 θ.2) := by
  apply continuous_of_singleton_correspondence
  · intro θ x θ₀ x₀ hθ hx hm
    have hmem : x₀ ∈ EndowmentDemand u θ₀.1 θ₀.2 :=
      (proposition_13_4_c hu).1 θ x θ₀ x₀ hθ hx (fun n => by
        change x n ∈ EndowmentDemand u (θ n).1 (θ n).2
        rw [endowmentDemand_singleton hu hc]
        exact hm n)
    rwa [endowmentDemand_singleton hu hc] at hmem
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := (proposition_13_4_c hu).2.1 θ
    refine ⟨K, hK, ?_⟩
    filter_upwards [hlocal] with η hη
    rwa [endowmentDemand_singleton hu hc] at hη

/-- **Definition 13.5(a)**: the selected individual net-trade function. -/
noncomputable def excessFunction {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) : Fin k → ℝ :=
  (endowmentSelection u hu p e).val - e.val

/-- Selected excess demand belongs to the actual optimizing net-trade correspondence. -/
theorem excessFunction_mem {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    excessFunction u hu p e ∈ ExcessDemand u p e :=
  ⟨_, endowmentSelection_mem u hu p e, rfl⟩

/-- **Problem 13.5(b)**: strict convexity makes individual excess demand a singleton. -/
theorem excessDemand_singleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ExcessDemand u p e = {excessFunction u hu p e} := by
  simp only [ExcessDemand, endowmentDemand_singleton hu hc, Set.image_singleton,
    excessFunction]

/-- **Problem 13.5(b)**: strict quasi-concavity gives precisely one excess-demand vector. -/
theorem excessDemand_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : ∃! z, z ∈ ExcessDemand u p e := by
  rw [excessDemand_singleton hu (strictlyConvexPreference_of_quasiConcave hc)]
  exact ⟨_, rfl, fun _ h => h⟩

/-- **Corollary 13.7**: individual excess demand is jointly continuous in prices and endowment. -/
theorem corollary_13_7_individual_continuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u)) :
    Continuous (fun θ : EndowmentParameters k => excessFunction u hu θ.1 θ.2) :=
  (continuous_subtype_val.comp (endowmentSelection_continuous hu hc)).sub
    (continuous_subtype_val.comp continuous_snd)

/-- **Corollary 13.7**: the individual function is homogeneous of degree zero in prices. -/
theorem corollary_13_7_individual_homogeneous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u)
    (hc : StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    excessFunction u hu (ScalePrices a ha p) e = excessFunction u hu p e := by
  have h := excessFunction_mem u hu (ScalePrices a ha p) e
  rwa [excessDemand_homogeneous u p e ha, excessDemand_singleton hu hc,
    Set.mem_singleton_iff] at h

/-- **Corollary 13.7**: the individual function satisfies Walras' law. -/
theorem corollary_13_7_individual_walras {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (hn : LocallyInsatiable (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∑ j, p.val j * excessFunction u hu p e j = 0 :=
  excessDemand_walras hn p e (excessFunction_mem u hu p e)

/-- **Definition 13.5(b)**: the aggregate excess-demand function. -/
noncomputable def aggregateExcessFunction {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) : Fin k → ℝ :=
  ∑ i, excessFunction (u i) (hu i) p (e i)

/-- The aggregate selected function is a member of the Minkowski aggregate correspondence. -/
theorem aggregateExcessFunction_mem {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    aggregateExcessFunction u hu e p ∈ AggregateExcessDemand u e p := by
  rw [aggregateExcessDemand_image]
  exact ⟨_, fun i => excessFunction_mem (u i) (hu i) p (e i), rfl⟩

/-- The aggregate correspondence is precisely the singleton containing the aggregate function. -/
theorem aggregateExcessDemand_singleton {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    AggregateExcessDemand u e p = {aggregateExcessFunction u hu e p} := by
  ext z
  constructor
  · intro hz
    rw [aggregateExcessDemand_image] at hz
    rcases hz with ⟨d, hd, rfl⟩
    apply Finset.sum_congr rfl
    intro i _
    have h := hd i
    rwa [excessDemand_singleton (hu i) (hc i), Set.mem_singleton_iff] at h
  · intro hz
    rw [Set.mem_singleton_iff.mp hz]
    exact aggregateExcessFunction_mem u hu e p

/-- **Corollary 13.7**: the aggregate excess-demand function is continuous. -/
theorem corollary_13_7_aggregate_continuous {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) :
    Continuous (aggregateExcessFunction u hu e) := by
  change Continuous (fun p : PositivePrices k => ∑ i, excessFunction (u i) (hu i) p (e i))
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  exact Continuous.comp
    (g := fun θ : EndowmentParameters k => excessFunction (u i) (hu i) θ.1 θ.2)
    (f := fun p : PositivePrices k => (p, e i))
    (corollary_13_7_individual_continuous (hu i) (hc i))
    (show Continuous (fun p : PositivePrices k => (p, e i)) from
      continuous_id.prodMk continuous_const)

/-- **Corollary 13.7**: the aggregate function is homogeneous of degree zero. -/
theorem corollary_13_7_aggregate_homogeneous {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hc : ∀ i, StrictlyConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (UtilityPref (u i))) (e : ι → NonnegativeOrthant k) (p : PositivePrices k)
    {a : ℝ} (ha : 0 < a) :
    aggregateExcessFunction u hu e (ScalePrices a ha p) = aggregateExcessFunction u hu e p :=
  Finset.sum_congr rfl fun i _ => corollary_13_7_individual_homogeneous (hu i) (hc i) p (e i) ha

/-- **Corollary 13.7**: the aggregate function satisfies Walras' law. -/
theorem corollary_13_7_aggregate_walras {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (hn : ∀ i, LocallyInsatiable (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    ∑ j, p.val j * aggregateExcessFunction u hu e p j = 0 :=
  proposition_13_6_walras hn e p (aggregateExcessFunction_mem u hu e p)

end Kreps.Aggregation
