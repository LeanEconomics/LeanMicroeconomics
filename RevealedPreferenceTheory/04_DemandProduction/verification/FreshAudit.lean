import CEFoundations.OrderPairs
import CEFoundations.UtilityRepresentation
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SupClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import TopkisSupermodularFunctions.Definitions
import CERationalDemand.AfriatTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CERationalDemand.StrongRationalization
import CERationalDemand.TwoGoods
import CERationalDemand.StrongConcave
import Mathlib.Order.Zorn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FinCases
import CEFoundations.LinearAlternative
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Function
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Cardinality
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Discrete goods: supermodular and submodular rationalizations

Chambers and Echenique, *Revealed Preference Theory*, §4.1 (pp. 57-59) and the remarks on it in
§4.3 (p. 69). Bundles of discrete goods are vectors `ι → ℕ` over a finite set `ι` of goods; the
consumption space `X` is a set of such bundles, finite or infinite. A function on `X` is a function
on all bundles of which only the values on `X` matter.

* `DiscreteDataset`, `DiscreteDataset.SARP`: data with abstract finite budgets.
* `claim_4_1_theorem_3_9`: Theorem 3.9 and Remark 3.10 in this model.
* `theorem_4_1`: Theorem 4.1 for a sublattice `X`, where joins and meets are componentwise as in the
  book's figure. `theorem_4_1_lattice`: the same for every `X` that is a lattice in its own order,
  with the joins and meets of `X`.

Departure. The utility `g` of the proof ranks the finitely many affordable bundles by counting
affordable bundles, instead of the bundles in a box `X_M`; the box need not lie in `X`.
-/

namespace CE.DemandProduction

open CE.Foundations Relation

/-- A **discrete dataset** (Chambers-Echenique, p. 58): bundles `x k` chosen from finite budgets
`B k ⊆ X` that contain with a bundle all smaller bundles of `X`, and in which `x k` is maximal. -/
structure DiscreteDataset (κ : Type*) {ι : Type*} (X : Set (ι → ℕ)) where
  /-- the observed bundles -/
  x : κ → ι → ℕ
  /-- the budgets -/
  B : κ → Set (ι → ℕ)
  budget_subset : ∀ k, B k ⊆ X
  mem : ∀ k, x k ∈ B k
  maximal : ∀ k y, x k < y → y ∉ B k
  lower : ∀ k, ∀ y ∈ B k, ∀ z ∈ X, z ≤ y → z ∈ B k
  finite : ∀ k, (B k).Finite

namespace DiscreteDataset

variable {κ ι : Type*} {X : Set (ι → ℕ)}

/-- The observed bundle as an element of `X`. -/
def bundle (D : DiscreteDataset κ X) (k : κ) : X := ⟨D.x k, D.budget_subset k (D.mem k)⟩

/-- The strong revealed preference relation `≽ˢ`, p. 58. -/
def Revealed (D : DiscreteDataset κ X) (x y : X) : Prop :=
  ∃ k, x = D.bundle k ∧ (y : ι → ℕ) ∈ D.B k

/-- The strict strong revealed preference relation `≻ˢ`, p. 58. -/
def StrictlyRevealed (D : DiscreteDataset κ X) (x y : X) : Prop := D.Revealed x y ∧ x ≠ y

/-- The **strong axiom of revealed preference** for discrete data, p. 58. -/
def SARP (D : DiscreteDataset κ X) : Prop := AcyclicPair D.Revealed D.StrictlyRevealed

/-- `R` strongly rationalizes the data: the observed bundle is strictly better than every other
bundle in its budget. -/
def StronglyRationalizes (R : X → X → Prop) (D : DiscreteDataset κ X) : Prop :=
  ∀ k, ∀ y : X, (y : ι → ℕ) ∈ D.B k → (y : ι → ℕ) ≠ D.x k → StrictPart R (D.bundle k) y

/-- The utility `u` strongly rationalizes the data. -/
def UtilityStronglyRationalizes (u : (ι → ℕ) → ℝ) (D : DiscreteDataset κ X) : Prop :=
  ∀ k, ∀ y ∈ D.B k, y ≠ D.x k → u y < u (D.x k)

variable {D : DiscreteDataset κ X}

theorem revealed_isOrderPair : IsOrderPair D.Revealed D.StrictlyRevealed := fun _ _ h => h.1

theorem Revealed.of_le {x y z : X} (h : D.Revealed x y) (hz : z ≤ y) : D.Revealed x z := by
  obtain ⟨k, hx, hy⟩ := h
  exact ⟨k, hx, D.lower k _ hy _ z.2 hz⟩

theorem Revealed.not_lt {x y : X} (h : D.Revealed x y) : ¬ x < y := by
  obtain ⟨k, rfl, hy⟩ := h
  exact fun hlt => D.maximal k _ hlt hy

theorem transGen_revealed_of_le {x y z : X} (h : TransGen D.Revealed x y) (hz : z ≤ y) :
    TransGen D.Revealed x z := by
  cases h with
  | single h => exact .single (h.of_le hz)
  | tail h h' => exact h.tail (h'.of_le hz)

/-- A chain of revealed preferences and of comparisons `≥` can be written with one comparison `≥`
at the start. -/
theorem chain_revealed_or_le {a b : X}
    (h : ReflTransGen (fun x y : X => D.Revealed x y ∨ y ≤ x) a b) :
    ∃ c ≤ a, b = c ∨ TransGen D.Revealed c b := by
  induction h with
  | refl => exact ⟨a, le_rfl, Or.inl rfl⟩
  | tail _ hs ih =>
    obtain ⟨c, hc, h⟩ := ih
    rcases hs with hs | hs
    · rcases h with rfl | h
      · exact ⟨_, hc, Or.inr (.single hs)⟩
      · exact ⟨c, hc, Or.inr (h.tail hs)⟩
    · rcases h with rfl | h
      · exact ⟨_, hs.trans hc, Or.inl rfl⟩
      · exact ⟨c, hc, Or.inr (transGen_revealed_of_le h hs)⟩

/-- Under SARP the revealed preference pair stays acyclic when the order `≥` is added (Lemma 3.11
for discrete data). -/
theorem SARP.acyclic_with_order (h : D.SARP) :
    AcyclicPair (fun x y : X => D.Revealed x y ∨ y ≤ x)
      fun x y : X => D.StrictlyRevealed x y ∨ y < x := by
  intro a b hab hba
  obtain ⟨c, hc, hcb⟩ := chain_revealed_or_le hab
  rcases hcb with rfl | hcb
  · rcases hba with hba | hba
    · exact hba.1.not_lt (lt_of_le_of_ne hc hba.2)
    · exact (hba.trans_le hc).false
  · rcases hba with hba | hba
    · refine h c b hcb.to_reflTransGen ⟨hba.1.of_le hc, ?_⟩
      rintro rfl
      exact hba.1.not_lt (lt_of_le_of_ne hc hba.2)
    · obtain ⟨d, hcd, hdb⟩ := TransGen.tail'_iff.1 hcb
      have hlt := hc.trans_lt hba
      refine h c d hcd ⟨hdb.of_le hlt.le, ?_⟩
      rintro rfl
      exact hdb.not_lt hlt

theorem StronglyRationalizes.sarp {R : X → X → Prop} (hR : IsPreference R)
    (h : D.StronglyRationalizes R) : D.SARP := by
  have hs : ∀ x y, D.StrictlyRevealed x y → StrictPart R x y := by
    rintro _ y ⟨⟨k, rfl, hy⟩, hne⟩
    exact h k y hy fun he => hne (Subtype.ext he.symm)
  refine hR.trans.acyclicPair.of_extends ⟨fun x y hxy => ?_, hs⟩
  by_cases he : x = y
  · exact he ▸ hR.refl x
  · exact (hs x y ⟨hxy, he⟩).1

theorem SARP.exists_monotonic (h : D.SARP) : ∃ R : X → X → Prop, IsPreference R ∧
    (∀ x y : X, y < x → StrictPart R x y) ∧ D.StronglyRationalizes R := by
  obtain ⟨R, hR, -, hP⟩ := (theorem_1_5 fun x y h => h.imp (fun h => h.1) fun h => h.le).2
    h.acyclic_with_order
  refine ⟨R, hR, fun x y hxy => hP x y (Or.inr hxy), fun k y hy hne => ?_⟩
  exact hP _ _ (Or.inl ⟨⟨k, rfl, hy⟩, fun he => hne (congrArg Subtype.val he).symm⟩)

/-- **Theorem 3.9 for discrete data** (Chambers-Echenique, p. 58, with Remark 3.10): the data are
strongly rationalizable iff they satisfy SARP, and then a strictly monotonic preference strongly
rationalizes them. The number of observations and the set of goods are arbitrary. -/
theorem claim_4_1_theorem_3_9 (D : DiscreteDataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ D.StronglyRationalizes R,
      D.SARP,
      ∃ R : X → X → Prop, IsPreference R ∧ (∀ x y : X, y < x → StrictPart R x y) ∧
        D.StronglyRationalizes R].TFAE := by
  tfae_have 1 → 2 := fun ⟨_, hR, h⟩ => h.sarp hR
  tfae_have 2 → 3 := fun h => h.exists_monotonic
  tfae_have 3 → 1 := fun ⟨R, hR, _, h⟩ => ⟨R, hR, h⟩
  tfae_finish

theorem UtilityStronglyRationalizes.exists_preference {u : (ι → ℕ) → ℝ}
    (h : D.UtilityStronglyRationalizes u) :
    ∃ R : X → X → Prop, IsPreference R ∧ D.StronglyRationalizes R := by
  have hu := represents_self fun x : X => u x
  exact ⟨_, hu.isPreference, fun k y hy hne => hu.strict_iff.2 (h k y hy hne)⟩

/-- The integer-valued utility `g` of p. 59: strictly monotonic on `X`, possibly infinite, and a
strong rationalization. -/
theorem SARP.exists_level [Finite ι] [Finite κ] (h : D.SARP) :
    ∃ g : (ι → ℕ) → ℕ, StrictMonoOn g X ∧ ∀ k, ∀ y ∈ D.B k, y ≠ D.x k → g y < g (D.x k) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR, hm, hr⟩ := h.exists_monotonic
  let Y : Set (ι → ℕ) := ⋃ k, D.B k
  have hYX : Y ⊆ X := Set.iUnion_subset D.budget_subset
  have hY : Y.Finite := Set.finite_iUnion D.finite
  have hYl : ∀ y ∈ Y, ∀ z ∈ X, z ≤ y → z ∈ Y := by
    intro y hy z hz hzy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨k, D.lower k y hk z hz hzy⟩
  let C : (ι → ℕ) → Set (ι → ℕ) := fun x =>
    {y | ∃ (hy : y ∈ Y) (hx : x ∈ X), R ⟨x, hx⟩ ⟨y, hYX hy⟩}
  have hC : ∀ x, C x ⊆ Y := fun x y ⟨hy, _⟩ => hy
  have hlt : ∀ x y (hx : x ∈ Y) (hy : y ∈ X), StrictPart R ⟨x, hYX hx⟩ ⟨y, hy⟩ →
      (C y).ncard < (C x).ncard := by
    intro x y hx hy hxy
    refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (hY.subset (hC x))
    · rintro z ⟨hz, _, hyz⟩
      exact ⟨hz, hYX hx, hR.trans _ _ _ hxy.1 hyz⟩
    · obtain ⟨_, _, h'⟩ := hsub (show x ∈ C x from ⟨hx, hYX hx, hR.refl _⟩)
      exact hxy.2 h'
  let g : (ι → ℕ) → ℕ := fun x =>
    if x ∈ Y then (C x).ncard else Y.ncard + 1 + ∑ i, x i
  have hin : ∀ x ∈ Y, g x = (C x).ncard := fun x hx => by simp only [g, hx, ↓reduceIte]
  have hout : ∀ x ∉ Y, g x = Y.ncard + 1 + ∑ i, x i := fun x hx => by
    simp only [g, hx, ↓reduceIte]
  refine ⟨g, fun x hx y hy hxy => ?_, fun k y hy hne => ?_⟩
  · by_cases hyY : y ∈ Y
    · rw [hin y hyY, hin x (hYl y hyY x hx hxy.le)]
      exact hlt y x hyY hx (hm ⟨y, hy⟩ ⟨x, hx⟩ hxy)
    · rw [hout y hyY]
      by_cases hxY : x ∈ Y
      · rw [hin x hxY]
        have := Set.ncard_le_ncard (hC x) hY
        omega
      · rw [hout x hxY]
        have : ∑ i, x i < ∑ i, y i := by
          obtain ⟨h1, i, h2⟩ := Pi.lt_def.1 hxy
          exact Finset.sum_lt_sum (fun i _ => h1 i) ⟨i, Finset.mem_univ i, h2⟩
        omega
  · have hy' : y ∈ Y := Set.mem_iUnion.2 ⟨k, hy⟩
    have hk' : D.x k ∈ Y := Set.mem_iUnion.2 ⟨k, D.mem k⟩
    rw [hin y hy', hin _ hk']
    exact hlt _ y hk' (hYX hy') (hr k ⟨y, hYX hy'⟩ hy hne)

end DiscreteDataset

/-! ### Two monotonic transformations -/

/-- The inequality behind the supermodularity of `2 ^ g`, p. 59: `j` and `m` lie above and below
the incomparable points `x` and `y`. -/
theorem discrete_pow_inequality {α : Type*} [PartialOrder α] {S : Set α} {g : α → ℕ}
    (hg : StrictMonoOn g S) {x y j m : α} (hx : x ∈ S) (hy : y ∈ S) (hj : j ∈ S)
    (hxj : x < j) (hyj : y < j) :
    (2 : ℝ) ^ g x + 2 ^ g y ≤ 2 ^ g j + 2 ^ g m := by
  have h1 : (2 : ℝ) ^ (g x + 1) ≤ 2 ^ g j := pow_le_pow_right₀ one_le_two (hg hx hj hxj)
  have h2 : (2 : ℝ) ^ (g y + 1) ≤ 2 ^ g j := pow_le_pow_right₀ one_le_two (hg hy hj hyj)
  have h3 : (0 : ℝ) < 2 ^ g m := by positivity
  rw [pow_succ] at h1 h2
  linarith

/-- **Rader's transformation** `v x = ∑_{i ≤ g x} 2^(-i)` of an integer-valued utility `g`,
pp. 59 and 69. -/
noncomputable def raderUtility {α : Type*} (g : α → ℕ) (x : α) : ℝ :=
  ∑ i ∈ Finset.range (g x + 1), (1 / 2 : ℝ) ^ i

theorem raderUtility_eq {α : Type*} (g : α → ℕ) (x : α) :
    raderUtility g x = 2 - (1 / 2 : ℝ) ^ g x := by
  rw [raderUtility, geom_sum_eq (by norm_num), pow_succ]
  ring

theorem raderUtility_lt_iff {α : Type*} {g : α → ℕ} {x y : α} :
    raderUtility g x < raderUtility g y ↔ g x < g y := by
  rw [raderUtility_eq, raderUtility_eq, sub_lt_sub_iff_left]
  exact pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

/-- The inequality behind the submodularity of Rader's transformation, p. 59. -/
theorem discrete_rader_inequality {α : Type*} [PartialOrder α] {S : Set α} {g : α → ℕ}
    (hg : StrictMonoOn g S) {x y j m : α} (hx : x ∈ S) (hy : y ∈ S) (hm : m ∈ S)
    (hmx : m < x) (hmy : m < y) :
    raderUtility g j + raderUtility g m ≤ raderUtility g x + raderUtility g y := by
  have h1 : (1 / 2 : ℝ) ^ g x ≤ (1 / 2) ^ (g m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg hm hx hmx)
  have h2 : (1 / 2 : ℝ) ^ g y ≤ (1 / 2) ^ (g m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg hm hy hmy)
  have h3 : (0 : ℝ) < (1 / 2) ^ g j := by positivity
  rw [pow_succ] at h1 h2
  simp only [raderUtility_eq]
  linarith

/-- The two inequalities for the join `j` and the meet `m` of `x` and `y` in `S`. -/
theorem discrete_transform_inequalities {α : Type*} [PartialOrder α] {S : Set α} {g : α → ℕ}
    (hg : StrictMonoOn g S) {x y j m : α} (hx : x ∈ S) (hy : y ∈ S) (hj : j ∈ S) (hm : m ∈ S)
    (hxj : x ≤ j) (hyj : y ≤ j) (hmx : m ≤ x) (hmy : m ≤ y)
    (h1 : x ≤ y → j = y ∧ m = x) (h2 : y ≤ x → j = x ∧ m = y) :
    (2 : ℝ) ^ g x + 2 ^ g y ≤ 2 ^ g j + 2 ^ g m ∧
      raderUtility g j + raderUtility g m ≤ raderUtility g x + raderUtility g y := by
  by_cases hxy : x ≤ y
  · obtain ⟨rfl, rfl⟩ := h1 hxy
    constructor <;> linarith
  by_cases hyx : y ≤ x
  · obtain ⟨rfl, rfl⟩ := h2 hyx
    constructor <;> linarith
  have hxj' : x < j := lt_of_le_of_ne hxj fun h => hyx (h ▸ hyj)
  have hyj' : y < j := lt_of_le_of_ne hyj fun h => hxy (h ▸ hxj)
  have hmx' : m < x := lt_of_le_of_ne hmx fun h => hxy (h ▸ hmy)
  have hmy' : m < y := lt_of_le_of_ne hmy fun h => hyx (h ▸ hmx)
  exact ⟨discrete_pow_inequality hg hx hy hj hxj' hyj',
    discrete_rader_inequality hg hx hy hm hmx' hmy'⟩

open Topkis.SupermodularFunctions in
/-- Every strictly increasing integer-valued function `g` on a sublattice has the supermodular
monotonic transformation `2 ^ g` (Chambers-Echenique, p. 59). -/
theorem claim_4_1_supermodular_transform {α : Type*} [Lattice α] {S : Set α}
    (hS : IsSublattice S) {g : α → ℕ} (hg : StrictMonoOn g S) :
    SupermodularOn (fun x => (2 : ℝ) ^ g x) S := fun x hx y hy =>
  (discrete_transform_inequalities hg hx hy (hS.supClosed hx hy) (hS.infClosed hx hy)
    le_sup_left le_sup_right inf_le_left inf_le_right (fun h => by simp [h])
    fun h => by simp [h]).1

open Topkis.SupermodularFunctions in
/-- Rader's construction yields a submodular utility, as Shirai noted (Chambers-Echenique, pp. 59
and 69). -/
theorem claim_4_3_rader_submodular {α : Type*} [Lattice α] {S : Set α}
    (hS : IsSublattice S) {g : α → ℕ} (hg : StrictMonoOn g S) :
    SubmodularOn (raderUtility g) S := fun x hx y hy => by
  have := (discrete_transform_inequalities hg hx hy (hS.supClosed hx hy) (hS.infClosed hx hy)
    le_sup_left le_sup_right inf_le_left inf_le_right (fun h => by simp [h])
    fun h => by simp [h]).2
  linarith

open Topkis.SupermodularFunctions in
/-- The meaning of Figure 4.1 (Chambers-Echenique, pp. 57-58): `u` is supermodular iff the change
from `x ∧ y` to `x` never exceeds the change from `y` to `x ∨ y`, and submodular iff it is never
smaller. -/
theorem claim_4_1_increments {α : Type*} [Lattice α] (S : Set α) (u : α → ℝ) :
    (SupermodularOn u S ↔ ∀ x ∈ S, ∀ y ∈ S, u x - u (x ⊓ y) ≤ u (x ⊔ y) - u y) ∧
      (SubmodularOn u S ↔ ∀ x ∈ S, ∀ y ∈ S, u (x ⊔ y) - u y ≤ u x - u (x ⊓ y)) := by
  constructor <;> refine ⟨fun h x hx y hy => ?_, fun h x hx y hy => ?_⟩
  · linarith [h hx hy]
  · linarith [h x hx y hy]
  · have := h hx hy
    linarith
  · have := h x hx y hy
    linarith

/-! ### Theorem 4.1 -/

variable {κ ι : Type*} [Finite ι] [Finite κ] {X : Set (ι → ℕ)}

open Topkis.SupermodularFunctions in
/-- **Theorem 4.1** (Chambers-Echenique, pp. 58-59). Let `X ⊆ ℤⁿ₊`, finite or infinite, be closed
under componentwise joins and meets, and let `D` be a finite list of observations. The following
are equivalent: (I) `D` is strongly rationalizable; (II) `D` satisfies SARP; (III) `D` has a
strictly monotonic and supermodular strong rationalization `u : X → ℝ`; (IV) `D` has a strictly
monotonic and submodular strong rationalization `v : X → ℝ`. -/
theorem theorem_4_1 (hX : IsSublattice X) (D : DiscreteDataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ D.StronglyRationalizes R,
      D.SARP,
      ∃ u : (ι → ℕ) → ℝ, StrictMonoOn u X ∧ SupermodularOn u X ∧
        D.UtilityStronglyRationalizes u,
      ∃ v : (ι → ℕ) → ℝ, StrictMonoOn v X ∧ SubmodularOn v X ∧
        D.UtilityStronglyRationalizes v].TFAE := by
  tfae_have 1 ↔ 2 := (D.claim_4_1_theorem_3_9).out 1 2
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨g, hg, hr⟩ := h.exists_level
    exact ⟨fun x => 2 ^ g x, fun x hx y hy hxy => pow_lt_pow_right₀ one_lt_two (hg hx hy hxy),
      claim_4_1_supermodular_transform hX hg,
      fun k y hy hne => pow_lt_pow_right₀ one_lt_two (hr k y hy hne)⟩
  tfae_have 2 → 4 := by
    intro h
    obtain ⟨g, hg, hr⟩ := h.exists_level
    exact ⟨raderUtility g, fun x hx y hy hxy => raderUtility_lt_iff.2 (hg hx hy hxy),
      claim_4_3_rader_submodular hX hg, fun k y hy hne => raderUtility_lt_iff.2 (hr k y hy hne)⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, h⟩ => h.exists_preference
  tfae_have 4 → 1 := fun ⟨_, _, _, h⟩ => h.exists_preference
  tfae_finish

/-- **Theorem 4.1 for a lattice that is not a sublattice.** If any two members of `X` have a least
upper bound `join` and a greatest lower bound `meet` in the ordered set `X`, which need not be the
componentwise maximum and minimum, the theorem holds with super- and submodularity defined by
`join` and `meet`. -/
theorem theorem_4_1_lattice (join meet : X → X → X) (hj : ∀ x y, IsLUB {x, y} (join x y))
    (hm : ∀ x y, IsGLB {x, y} (meet x y)) (D : DiscreteDataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ D.StronglyRationalizes R,
      D.SARP,
      ∃ u : (ι → ℕ) → ℝ, StrictMonoOn u X ∧
        (∀ x y : X, u x + u y ≤ u (join x y) + u (meet x y)) ∧ D.UtilityStronglyRationalizes u,
      ∃ v : (ι → ℕ) → ℝ, StrictMonoOn v X ∧
        (∀ x y : X, v (join x y) + v (meet x y) ≤ v x + v y) ∧
        D.UtilityStronglyRationalizes v].TFAE := by
  have key : ∀ g : (ι → ℕ) → ℕ, StrictMonoOn g X → ∀ x y : X,
      (2 : ℝ) ^ g x + 2 ^ g y ≤ 2 ^ g (join x y) + 2 ^ g (meet x y) ∧
        raderUtility g (join x y) + raderUtility g (meet x y) ≤
          raderUtility g x + raderUtility g y := by
    intro g hg x y
    have h1 : x ≤ join x y := (hj x y).1 (by simp)
    have h2 : y ≤ join x y := (hj x y).1 (by simp)
    have h3 : meet x y ≤ x := (hm x y).1 (by simp)
    have h4 : meet x y ≤ y := (hm x y).1 (by simp)
    refine discrete_transform_inequalities hg x.2 y.2 (join x y).2 (meet x y).2 h1 h2 h3 h4
      (fun h => ?_) fun h => ?_
    · have h : x ≤ y := h
      exact ⟨congrArg _ (((hj x y).2 (by simp [h])).antisymm h2),
        congrArg _ (h3.antisymm ((hm x y).2 (by simp [h])))⟩
    · have h : y ≤ x := h
      exact ⟨congrArg _ (((hj x y).2 (by simp [h])).antisymm h1),
        congrArg _ (h4.antisymm ((hm x y).2 (by simp [h])))⟩
  tfae_have 1 ↔ 2 := (D.claim_4_1_theorem_3_9).out 1 2
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨g, hg, hr⟩ := h.exists_level
    exact ⟨fun x => 2 ^ g x, fun x hx y hy hxy => pow_lt_pow_right₀ one_lt_two (hg hx hy hxy),
      fun x y => (key g hg x y).1, fun k y hy hne => pow_lt_pow_right₀ one_lt_two (hr k y hy hne)⟩
  tfae_have 2 → 4 := by
    intro h
    obtain ⟨g, hg, hr⟩ := h.exists_level
    exact ⟨raderUtility g, fun x hx y hy hxy => raderUtility_lt_iff.2 (hg hx hy hxy),
      fun x y => (key g hg x y).2, fun k y hy hne => raderUtility_lt_iff.2 (hr k y hy hne)⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, h⟩ => h.exists_preference
  tfae_have 4 → 1 := fun ⟨_, _, _, h⟩ => h.exists_preference
  tfae_finish

/-- A concrete discrete dataset with two goods: from the budgets `z₁ + z₂ ≤ 1` and
`z₁ + 2 z₂ ≤ 2` in `ℤ²₊` the bundles `a` and `b` are chosen, which must be maximal there. -/
def discreteExample (a b : Fin 2 → ℕ) (ha : a 0 + a 1 = 1) (hb : b 0 + 2 * b 1 = 2) :
    DiscreteDataset (Fin 2) (Set.univ : Set (Fin 2 → ℕ)) where
  x := ![a, b]
  B := ![{z | z 0 + z 1 ≤ 1}, {z | z 0 + 2 * z 1 ≤ 2}]
  budget_subset := fun _ => Set.subset_univ _
  mem := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨ha.le, hb.le⟩
  maximal := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq,
      Pi.lt_def, Pi.le_def, Fin.exists_fin_two]
    constructor <;> intro y hy <;> omega
  lower := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq,
      Pi.le_def]
    constructor <;> intro y hy z _ hz <;> omega
  finite := by
    have h : (Set.Icc 0 (fun _ : Fin 2 => 2)).Finite := Set.finite_Icc _ _
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> refine h.subset fun z hz => ?_ <;>
      simp only [Set.mem_ofPred_eq] at hz <;>
      simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply] <;> omega

/-- The hypotheses of Theorem 4.1 are satisfiable and SARP is restrictive: with the choices
`(1, 0)` and `(2, 0)` the data satisfy SARP, with `(1, 0)` and `(0, 1)` they do not. -/
theorem theorem_4_1_instance :
    IsSublattice (Set.univ : Set (Fin 2 → ℕ)) ∧
      (discreteExample ![1, 0] ![2, 0] (by simp) (by simp)).SARP ∧
      ¬ (discreteExample ![1, 0] ![0, 1] (by simp) (by simp)).SARP := by
  refine ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, ?_, fun h => ?_⟩
  · have hu : (discreteExample ![1, 0] ![2, 0] (by simp) (by simp)).UtilityStronglyRationalizes
        fun z => ((2 * z 0 + z 1 : ℕ) : ℝ) := by
      intro k y hy hne
      have hne' : ¬ (y 0 = (discreteExample ![1, 0] ![2, 0] (by simp) (by simp)).x k 0 ∧
          y 1 = (discreteExample ![1, 0] ![2, 0] (by simp) (by simp)).x k 1) := fun h =>
        hne (funext (Fin.forall_fin_two.2 h))
      rw [Nat.cast_lt]
      revert k
      simp only [Fin.forall_fin_two, discreteExample, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_ofPred_eq]
      constructor <;> intro hy _ hne <;> omega
    obtain ⟨R, hR, h⟩ := hu.exists_preference
    exact h.sarp hR
  · refine h (DiscreteDataset.bundle _ 0) (DiscreteDataset.bundle _ 1)
      (.single ⟨0, rfl, ?_⟩) ⟨⟨1, rfl, ?_⟩, fun he => ?_⟩
    · simp [discreteExample, DiscreteDataset.bundle]
    · simp [discreteExample, DiscreteDataset.bundle]
    · have := congrFun (congrArg Subtype.val he) 0
      simp [discreteExample, DiscreteDataset.bundle] at this

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Homothetic preferences and the homothetic axiom of revealed preference

Chambers and Echenique, *Revealed Preference Theory*, §4.2.1 (pp. 60-63): homothetic preferences,
the axiom HARP, the homothetic revealed preference pair, and the steps of the proof of Theorem 4.2.
The theorem itself is in `HomotheticRationalization`.

Everything is proved for datasets whose incomes `p k · x k` need not be one and whose bundles may
be zero, with the version `GeneralHARP` of the axiom from Remark 4.3. With incomes equal to one it
is `HARP`.

* `homotheticRevealed_acyclic`: a locally nonsatiated homothetic rationalization makes the
  homothetic revealed preference pair acyclic.
* `generalHARP_of_acyclic`: acyclicity gives the axiom; the chain of p. 62.
* `exists_potential_of_cycles`: numbers `U` with `U l ≤ U k + a k l` exist when no cycle has a
  negative sum; its logarithm gives the numbers in (III).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- `X` is a **cone** (Chambers-Echenique, p. 60): closed under multiplication by `α ≥ 0`. -/
def IsCone (X : Set (ι → ℝ)) : Prop := ∀ x ∈ X, ∀ α : ℝ, 0 ≤ α → α • x ∈ X

/-- A preference on `X` is **homothetic** (p. 60): `x ≽ y` implies `α x ≽ α y` for `α > 0`. -/
def HomotheticPref (R : X → X → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ x y x' y' : X, (x' : ι → ℝ) = α • (x : ι → ℝ) →
    (y' : ι → ℝ) = α • (y : ι → ℝ) → R x y → R x' y'

/-- A utility is **homothetic** on `X` when the preference it represents is, p. 60. -/
def HomotheticUtility (X : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) : Prop :=
  HomotheticPref fun x y : X => u y ≤ u x

/-- Positively homogeneous functions are homothetic utilities. -/
theorem homotheticUtility_of_homogeneous {u : (ι → ℝ) → ℝ}
    (h : ∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) (X : Set (ι → ℝ)) :
    HomotheticUtility X u := by
  intro α hα x y x' y' hx hy hxy
  simp only [hx, hy, h α hα] at hxy ⊢
  exact mul_le_mul_of_nonneg_left hxy hα.le

variable [Fintype ι]

/-- The **homothetic axiom of revealed preference** (p. 61) for data with incomes one. The
sequence is `k 0, …, k L`. -/
def HARP (D : Dataset κ X) : Prop :=
  ∀ (L : ℕ) (k : ℕ → κ),
    1 ≤ D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1))

/-- The non-normalized version of HARP in Remark 4.3, p. 63. -/
def GeneralHARP (D : Dataset κ X) : Prop :=
  ∀ (L : ℕ) (k : ℕ → κ), ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) ≤
    D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1))

/-- The homothetic revealed preference relation `≽ᴴ`, p. 61. -/
def HomotheticRevealed (D : Dataset κ X) (x y : X) : Prop :=
  ∃ k, ∃ α : ℝ, 0 < α ∧ α • (x : ι → ℝ) = D.x k ∧
    D.p k ⬝ᵥ (α • (y : ι → ℝ)) ≤ D.p k ⬝ᵥ D.x k

/-- The strict homothetic revealed preference relation `≻ᴴ`, p. 61. -/
def HomotheticStrictlyRevealed (D : Dataset κ X) (x y : X) : Prop :=
  ∃ k, ∃ α : ℝ, 0 < α ∧ α • (x : ι → ℝ) = D.x k ∧
    D.p k ⬝ᵥ (α • (y : ι → ℝ)) < D.p k ⬝ᵥ D.x k

theorem homotheticRevealed_isOrderPair (D : Dataset κ X) :
    IsOrderPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D) :=
  fun _ _ ⟨k, α, h1, h2, h3⟩ => ⟨k, α, h1, h2, h3.le⟩

theorem generalHARP_iff_harp {D : Dataset κ X} (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    GeneralHARP D ↔ HARP D := by
  simp only [GeneralHARP, HARP, hn, Finset.prod_const_one]

/-! ### Expenditures -/

theorem expenditure_nonneg (hX : ∀ x ∈ X, 0 ≤ x) (D : Dataset κ X) (k l : κ) :
    0 ≤ D.p k ⬝ᵥ D.x l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (hX _ (D.mem l) i)

theorem expenditure_pos (hX : ∀ x ∈ X, 0 ≤ x) (D : Dataset κ X) (k : κ) {l : κ}
    (h : D.x l ≠ 0) : 0 < D.p k ⬝ᵥ D.x l := by
  have := D.p_strictMono k (lt_of_le_of_ne (hX _ (D.mem l)) h.symm)
  rwa [dotProduct_zero] at this

theorem ne_zero_of_normalized {D : Dataset κ X} (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) (k : κ) :
    D.x k ≠ 0 := by
  intro h
  have := hn k
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

/-! ### From a rationalization to acyclicity -/

/-- **The meaning of `≽ᴴ`** (Chambers-Echenique, p. 61): every homothetic weak rationalization
contains `≽ᴴ`, and a locally nonsatiated one ranks `≻ᴴ` strictly. -/
theorem claim_4_2_homotheticRevealed (hc : IsCone X) {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (hh : HomotheticPref R) (h : D.WeaklyRationalizes R) :
    (∀ x y, HomotheticRevealed D x y → R x y) ∧
      (LocallyNonsatiated R → ∀ x y, HomotheticStrictlyRevealed D x y → StrictPart R x y) := by
  have back : ∀ (α : ℝ), 0 < α → ∀ z : ι → ℝ, z = α⁻¹ • α • z := fun α hα z => by
    rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have key : ∀ x y, HomotheticRevealed D x y → R x y := by
    rintro x y ⟨k, α, hα, hx, hy⟩
    have h1 := h k ⟨α • y, hc _ y.2 α hα.le⟩ hy
    refine hh α⁻¹ (inv_pos.2 hα) _ _ _ _ ?_ ?_ h1
    · exact (back α hα _).trans (congrArg (α⁻¹ • ·) hx)
    · exact back α hα _
  refine ⟨key, fun hl x y hxy => ⟨key x y (homotheticRevealed_isOrderPair D _ _ hxy), ?_⟩⟩
  obtain ⟨k, α, hα, hx, hy⟩ := hxy
  intro hyx
  have h1 : StrictPart R ⟨D.x k, D.mem k⟩ ⟨α • y, hc _ y.2 α hα.le⟩ :=
    h.of_strictlyRevealed hR hl ⟨k, rfl, hy⟩
  exact h1.2 (hh α hα y x _ _ rfl hx.symm hyx)

/-- (I) implies (V) in Theorem 4.2, for arbitrary incomes. -/
theorem homotheticRevealed_acyclic (hc : IsCone X) {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (hl : LocallyNonsatiated R) (hh : HomotheticPref R)
    (h : D.WeaklyRationalizes R) :
    AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D) :=
  have hs := claim_4_2_homotheticRevealed hc hR hh h
  hR.trans.acyclicPair.of_extends ⟨hs.1, hs.2 hl⟩

/-! ### From acyclicity to the axiom -/

/-- The chain of pp. 62-63: along a sequence of nonzero observed bundles, with
`s n = ∏_{i < n} (p · x next) / (p · x own)`, the bundle `x (k 0)` is homothetically revealed
preferred to `x (k n) / s n`, through a chain of comparisons. So acyclicity implies the axiom. -/
theorem generalHARP_of_acyclic (hX : ∀ x ∈ X, 0 ≤ x) (hc : IsCone X) {D : Dataset κ X}
    (h : AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)) :
    GeneralHARP D := by
  intro L k
  have hnn := expenditure_nonneg hX D
  by_cases hz : ∃ i ∈ Finset.range (L + 1), D.x (k i) = 0
  · obtain ⟨i, hi, h0⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [h0, dotProduct_zero])]
    exact mul_nonneg (hnn _ _) (Finset.prod_nonneg fun _ _ => hnn _ _)
  have hne : ∀ i ≤ L, D.x (k i) ≠ 0 := fun i hi h0 =>
    hz ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), h0⟩
  set c : ℕ → ℝ := fun i => D.p (k i) ⬝ᵥ D.x (k (i + 1)) with hcdef
  set d : ℕ → ℝ := fun i => D.p (k i) ⬝ᵥ D.x (k i) with hddef
  have hcpos : ∀ i < L, 0 < c i := fun i hi => expenditure_pos hX D _ (hne _ hi)
  have hdpos : ∀ i ≤ L, 0 < d i := fun i hi => expenditure_pos hX D _ (hne _ hi)
  let s : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, c i / d i
  have hs : ∀ n ≤ L, 0 < s n := fun n hn => Finset.prod_pos fun i hi =>
    have hi' := (Finset.mem_range.1 hi).trans_le hn
    div_pos (hcpos i hi') (hdpos i hi'.le)
  let z : ℕ → X := fun n => ⟨|(s n)⁻¹| • D.x (k n), hc _ (D.mem _) _ (abs_nonneg _)⟩
  have hzn : ∀ n ≤ L, (z n : ι → ℝ) = (s n)⁻¹ • D.x (k n) := fun n hn => by
    simp only [z, abs_of_pos (inv_pos.2 (hs n hn))]
  have hself : ∀ n ≤ L, s n • (z n : ι → ℝ) = D.x (k n) := fun n hn => by
    rw [hzn n hn, smul_smul, mul_inv_cancel₀ (hs n hn).ne', one_smul]
  have hchain : ∀ n ≤ L, ReflTransGen (HomotheticRevealed D) (z 0) (z n) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      have hn' : n ≤ L := (Nat.le_succ n).trans hn
      refine (ih hn').tail ⟨k n, s n, hs n hn', hself n hn', le_of_eq ?_⟩
      have h1 : s (n + 1) = s n * (c n / d n) := Finset.prod_range_succ _ _
      have h2 := (hs n hn').ne'
      have h3 := (hcpos n hn).ne'
      have h4 := (hdpos n hn').ne'
      rw [hzn _ hn, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1]
      change s n * ((s n * (c n / d n))⁻¹ * c n) = d n
      field_simp
  have hend : ¬ D.p (k L) ⬝ᵥ (s L • (z 0 : ι → ℝ)) < D.p (k L) ⬝ᵥ D.x (k L) := fun hlt =>
    h _ _ (hchain L le_rfl) ⟨k L, s L, hs L le_rfl, hself L le_rfl, hlt⟩
  have h0 : (z 0 : ι → ℝ) = D.x (k 0) := by
    rw [hzn 0 (Nat.zero_le _)]
    simp [s]
  rw [h0, dotProduct_smul, smul_eq_mul, not_lt] at hend
  have hP : 0 < ∏ i ∈ Finset.range L, d i :=
    Finset.prod_pos fun i hi => hdpos i (Finset.mem_range.1 hi).le
  have hsL : s L * ∏ i ∈ Finset.range L, d i = ∏ i ∈ Finset.range L, c i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi =>
      div_mul_cancel₀ _ (hdpos i (Finset.mem_range.1 hi).le).ne'
  rw [Finset.prod_range_succ]
  calc (∏ i ∈ Finset.range L, d i) * (D.p (k L) ⬝ᵥ D.x (k L))
      ≤ (∏ i ∈ Finset.range L, d i) * (s L * (D.p (k L) ⬝ᵥ D.x (k 0))) :=
        mul_le_mul_of_nonneg_left hend hP.le
    _ = (D.p (k L) ⬝ᵥ D.x (k 0)) * (s L * ∏ i ∈ Finset.range L, d i) := by ring
    _ = _ := by rw [hsL]

/-! ### Potentials -/

/-- If no cycle has a negative sum, there are numbers `U` with `U l ≤ U k + a k l`: the infima of
the sums over paths, p. 62. The set of indices may be infinite. -/
theorem exists_potential_of_cycles {κ : Type*} (a : κ → κ → ℝ)
    (h : ∀ (L : ℕ) (k : ℕ → κ), k L = k 0 → 0 ≤ ∑ i ∈ Finset.range L, a (k i) (k (i + 1))) :
    ∃ U : κ → ℝ, ∀ k l, U l ≤ U k + a k l := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨o⟩⟩
  · exact ⟨fun _ => 0, fun k => hκ.elim k⟩
  let P : κ → Set ℝ := fun l => {r | ∃ (L : ℕ) (k : ℕ → κ), k 0 = o ∧ k L = l ∧
    r = ∑ i ∈ Finset.range L, a (k i) (k (i + 1))}
  have hsnoc : ∀ {m l r}, r ∈ P m → r + a m l ∈ P l := by
    rintro m l r ⟨L, k, h0, hL, rfl⟩
    refine ⟨L + 1, fun i => if i ≤ L then k i else l, by simp [h0], by simp, ?_⟩
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [hi'.le, Nat.succ_le_of_lt hi', ↓reduceIte]
    · simp [hL]
  have hclosed : ∀ r ∈ P o, 0 ≤ r := by
    rintro r ⟨L, k, h0, hL, rfl⟩
    exact h L k (hL.trans h0.symm)
  have hne : ∀ l, (P l).Nonempty := fun l =>
    ⟨0 + a o l, hsnoc ⟨0, fun _ => o, rfl, rfl, by simp⟩⟩
  have hbdd : ∀ l, BddBelow (P l) := fun l =>
    ⟨-a l o, fun r hr => by linarith [hclosed _ (hsnoc (l := o) hr)]⟩
  refine ⟨fun l => sInf (P l), fun k l => ?_⟩
  have : sInf (P l) - a k l ≤ sInf (P k) := le_csInf (hne k) fun r hr => by
    linarith [csInf_le (hbdd l) (hsnoc (l := l) hr)]
  linarith

/-- (II) implies (III) in Theorem 4.2 for arbitrary incomes and bundles: the axiom gives numbers
`U k ≥ 0`, positive exactly at the nonzero bundles, with `U k p l · x l ≤ U l p l · x k`. -/
theorem GeneralHARP.exists_numbers (hX : ∀ x ∈ X, 0 ≤ x) {D : Dataset κ X}
    (h : GeneralHARP D) : ∃ U : κ → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) := by
  classical
  let S := {k // D.x k ≠ 0}
  have hpos : ∀ k l : S, 0 < D.p k ⬝ᵥ D.x l := fun k l => expenditure_pos hX D k l.2
  obtain ⟨V, hV⟩ := exists_potential_of_cycles
    (fun k l : S => Real.log (D.p k ⬝ᵥ D.x l / D.p k ⬝ᵥ D.x k)) (by
      intro L k hk
      rcases L with - | L
      · simp
      rw [← Real.log_prod fun i _ => (div_pos (hpos _ _) (hpos _ _)).ne']
      refine Real.log_nonneg ?_
      rw [Finset.prod_div_distrib, one_le_div (Finset.prod_pos fun i _ => hpos _ _)]
      have := h L fun i => (k i : κ)
      rw [Finset.prod_range_succ (fun i => D.p (k i) ⬝ᵥ D.x (k (i + 1))), hk, mul_comm]
      exact this)
  refine ⟨fun k => if hk : D.x k ≠ 0 then Real.exp (V ⟨k, hk⟩) else 0, fun k => ?_, fun k => ?_,
    fun k l => ?_⟩
  · dsimp only
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  · dsimp only
    split_ifs with hk
    · exact iff_of_true (Real.exp_pos _) hk
    · exact iff_of_false (lt_irrefl _) hk
  · by_cases hk : D.x k ≠ 0
    · by_cases hl : D.x l ≠ 0
      · simp only [hk, hl, ne_eq, not_false_eq_true, ↓reduceDIte]
        have h1 := Real.exp_le_exp.2 (hV ⟨l, hl⟩ ⟨k, hk⟩)
        rw [Real.exp_add, Real.exp_log (div_pos (hpos ⟨l, hl⟩ ⟨k, hk⟩) (hpos ⟨l, hl⟩ ⟨l, hl⟩)),
          ← mul_div_assoc, le_div_iff₀ (hpos ⟨l, hl⟩ ⟨l, hl⟩)] at h1
        exact h1
      · rw [not_not] at hl
        simp [hl]
    · rw [not_not] at hk
      simp [hk]

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rationalization by a homothetic preference

Chambers and Echenique, *Revealed Preference Theory*, §4.2.1 (pp. 60-63): Varian's Theorem 4.2, the
utility function of its proof, Remark 4.3, Figure 4.2, and the claims made in the text.

* `remark_4_3`: the version for arbitrary incomes, with zero bundles allowed; Theorem 4.2
  (`theorem_4_2`) is the case of incomes equal to one.
* `claim_4_2_utility`: the utility `min_k (U k + U k * p k · (x - x k))` of p. 63 is continuous,
  concave, strictly increasing, homogeneous of degree one and rationalizes the data.

Correction. Remark 4.3 keeps the requirement that all `U k` are strictly positive. It then fails
as soon as one observed bundle is zero and another is not (`remark_4_3_printed_false`); the correct
requirement is `U k ≥ 0`, with `U k > 0` exactly when `x k ≠ 0`. In the displayed axiom of the
remark the factor `p^{k_1} · x^{k_{i+1}}` must be `p^{k_i} · x^{k_{i+1}}`
(`remark_4_3_axiom_printed_false`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### The utility function -/

/-- **The utility function of p. 63** (Chambers-Echenique): if incomes are one and `U` solves (III)
of Theorem 4.2, Afriat's utility with `lam = U`, that is
`u x = min_k (U k + U k * p k · (x - x k)) = min_k U k * p k · x`, is continuous, concave, strictly
increasing and homogeneous of degree one, has the values `U k`, and rationalizes the data. -/
theorem claim_4_2_utility [Fintype κ] [Nonempty κ] {D : Dataset κ X}
    (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) {U : κ → ℝ} (hU : ∀ k, 0 < U k)
    (h : ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k)) :
    Continuous (afriatUtility D U U) ∧ ConcaveOn ℝ Set.univ (afriatUtility D U U) ∧
      StrictMono (afriatUtility D U U) ∧
      (∀ α : ℝ, 0 < α → ∀ x, afriatUtility D U U (α • x) = α * afriatUtility D U U x) ∧
      (∀ k, afriatUtility D U U (D.x k) = U k) ∧
      D.UtilityRationalizes (afriatUtility D U U) := by
  have hval : ∀ k x, U k + U k * (D.p k ⬝ᵥ (x - D.x k)) = U k * (D.p k ⬝ᵥ x) := fun k x => by
    rw [dotProduct_sub, hn]
    ring
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := afriatUtility_spec D (U := U) (lam := U) hU fun k l => by
    rw [hval]
    exact h k l
  refine ⟨h1, h2, h3, fun α hα x => eq_of_forall_le_iff fun r => ?_, h4, h5⟩
  rw [← div_le_iff₀' hα, afriatUtility, le_minUtility_iff, le_minUtility_iff]
  refine forall_congr' fun k => ?_
  rw [hval, hval, dotProduct_smul, smul_eq_mul, div_le_iff₀' hα]
  exact iff_of_eq (congrArg _ (by ring))

/-- The data with prices `p k / (p k · x k)`, p. 61, for nonzero bundles. -/
noncomputable def normalizedDataset (D : Dataset κ X) (hX : ∀ x ∈ X, 0 ≤ x)
    (h : ∀ k, D.x k ≠ 0) : Dataset κ X where
  x := D.x
  p := fun k => (D.p k ⬝ᵥ D.x k)⁻¹ • D.p k
  mem := D.mem
  price_pos := fun k i => mul_pos (inv_pos.2 (expenditure_pos hX D k (h k))) (D.price_pos k i)

/-- **Normalization of prices** (Chambers-Echenique, p. 61): with nonzero bundles the prices can be
divided by the incomes. The new incomes are one, the budgets and so the rationalizing preferences
are the same, and HARP for the new data is the non-normalized axiom for the old ones. -/
theorem claim_4_2_normalization (D : Dataset κ X) (hX : ∀ x ∈ X, 0 ≤ x)
    (h : ∀ k, D.x k ≠ 0) :
    (∀ k, (normalizedDataset D hX h).p k ⬝ᵥ (normalizedDataset D hX h).x k = 1) ∧
      (∀ R : X → X → Prop,
        (normalizedDataset D hX h).WeaklyRationalizes R ↔ D.WeaklyRationalizes R) ∧
      (∀ u, (normalizedDataset D hX h).UtilityRationalizes u ↔ D.UtilityRationalizes u) ∧
      (HARP (normalizedDataset D hX h) ↔ GeneralHARP D) := by
  have hpos := fun k => expenditure_pos hX D k (h k)
  have hb : ∀ k y, (normalizedDataset D hX h).p k ⬝ᵥ y ≤
      (normalizedDataset D hX h).p k ⬝ᵥ (normalizedDataset D hX h).x k ↔
        D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k := fun k y => by
    simp only [normalizedDataset, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_iff_right₀ (inv_pos.2 (hpos k))
  refine ⟨fun k => ?_, fun R => ?_, fun u => ?_, ?_⟩
  · simp only [normalizedDataset, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ (hpos k).ne'
  · simp only [Dataset.WeaklyRationalizes, hb]
    rfl
  · simp only [Dataset.UtilityRationalizes, hb]
    rfl
  · refine forall_congr' fun L => forall_congr' fun k => ?_
    simp only [normalizedDataset, smul_dotProduct, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    have hP : 0 < ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) :=
      Finset.prod_pos fun i _ => hpos _
    rw [← one_le_div hP]
    refine iff_of_eq (congrArg _ ?_)
    rw [Finset.prod_range_succ, div_eq_mul_inv, mul_inv]
    ring

/-- (III) implies (IV) for arbitrary incomes and bundles, with a utility on the whole space. -/
theorem exists_homothetic_utility [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (D : Dataset κ X) {U : κ → ℝ} (hU : ∀ k, D.x k ≠ 0 → 0 < U k)
    (h : ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) ∧ D.UtilityRationalizes u := by
  classical
  have := Fintype.ofFinite κ
  have hzero : ∀ (u : (ι → ℝ) → ℝ) k, D.x k = 0 → ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k →
      u y ≤ u (D.x k) := by
    intro u k hk y hy hp
    rw [hk, dotProduct_zero] at hp
    have : y = 0 := by
      by_contra hne
      have h1 := D.p_strictMono k (lt_of_le_of_ne (hX.nonneg y hy) (Ne.symm hne))
      rw [dotProduct_zero] at h1
      exact h1.not_ge hp
    rw [this, hk]
  rcases isEmpty_or_nonempty {k // D.x k ≠ 0} with hS | hS
  · refine ⟨fun x => ∑ i, x i, by fun_prop, ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩,
      fun x y hxy => ?_, fun α _ x => ?_, fun k y hy hp => ?_⟩
    · simp [Finset.sum_add_distrib, Finset.mul_sum]
    · obtain ⟨h1, i, h2⟩ := Pi.lt_def.1 hxy
      exact Finset.sum_lt_sum (fun i _ => h1 i) ⟨i, Finset.mem_univ i, h2⟩
    · simp [Finset.mul_sum]
    · exact hzero (fun x => ∑ i, x i) k (not_not.1 fun hk => hS.elim ⟨k, hk⟩) y hy hp
  · let D₁ : Dataset {k // D.x k ≠ 0} X :=
      ⟨fun k => D.x k, fun k => D.p k, fun k => D.mem k, fun k => D.price_pos k⟩
    obtain ⟨h1, -, h3, -⟩ := claim_4_2_normalization D₁ hX.nonneg fun k => k.2
    obtain ⟨g1, g2, g3, g4, -, g6⟩ := claim_4_2_utility h1 (U := fun k => U k)
      (fun k => hU k k.2) fun k l => by
        have hl := expenditure_pos hX.nonneg D l l.2
        have := h k l
        simp only [normalizedDataset, D₁, smul_dotProduct, smul_eq_mul]
        rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hl]
        exact this
    refine ⟨_, g1, g2, g3, g4, fun k y hy hp => ?_⟩
    by_cases hk : D.x k = 0
    · exact hzero _ k hk y hy hp
    · exact (h3 _).1 g6 ⟨k, hk⟩ y hy hp

/-! ### Theorem 4.2 and Remark 4.3 -/

/-- **Remark 4.3, corrected** (Chambers-Echenique, p. 63). Let `X` be a convex cone that is a
consumption space, and `D` a finite dataset with arbitrary incomes, possibly with zero bundles.
The following are equivalent: (I) `D` has a locally nonsatiated homothetic weak rationalization;
(II) `D` satisfies the non-normalized axiom `GeneralHARP`; (III) there are numbers `U k ≥ 0`,
positive exactly when `x k ≠ 0`, with `U k p l · x l ≤ U l p l · x k`; (IV) `D` has a continuous,
concave, homothetic and monotonic rationalization `u : X → ℝ`; (V) the homothetic revealed
preference pair is acyclic. -/
theorem remark_4_3 [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (hc : IsCone X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R,
      GeneralHARP D,
      ∃ U : κ → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
        ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ HomotheticUtility X u ∧
        (∀ x ∈ X, ∀ y ∈ X, StrongLT y x → u y < u x) ∧ D.UtilityRationalizes u,
      AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)].TFAE := by
  tfae_have 1 → 5 := fun ⟨_, hR, hl, hh, h⟩ => homotheticRevealed_acyclic hc hR hl hh h
  tfae_have 5 → 2 := generalHARP_of_acyclic hX.nonneg hc
  tfae_have 2 → 3 := fun h => h.exists_numbers hX.nonneg
  tfae_have 3 → 4 := by
    rintro ⟨U, -, hU, h⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
      exists_homothetic_utility hX D (fun k hk => (hU k).2 hk) h
    exact ⟨u, h1.continuousOn, h2.subset (Set.subset_univ X) hconv,
      homotheticUtility_of_homogeneous h4 X, fun x _ y _ hxy => h3 (gt_of_strongLT hxy), h5⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hh, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hM : MonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_monotonic hu).2 fun x y hxy => hm x x.2 y y.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hM, hh,
      (Dataset.claim_3_1_utilityRationalizes_iff hu).1 h⟩
  tfae_finish

/-- **Theorem 4.2** (Varian; Chambers-Echenique, pp. 61-62). Let `X` be a convex cone that is a
consumption space and `D` a finite dataset, with at least one observation, such that
`p k · x k = 1` for all `k`. The following are equivalent: (I) `D` has a locally nonsatiated and
homothetic weak rationalization; (II) `D` satisfies HARP; (III) there are strictly positive numbers
`U k` with `U k ≤ U l p l · x k` for all `k`, `l`; (IV) `D` has a concave, homothetic, continuous
and monotonic rationalization `u : X → ℝ`; (V) the pair `⟨≽ᴴ, ≻ᴴ⟩` is acyclic. -/
theorem theorem_4_2 [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (hc : IsCone X) (D : Dataset κ X) (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R,
      HARP D,
      ∃ U : κ → ℝ, (∀ k, 0 < U k) ∧ ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ HomotheticUtility X u ∧
        (∀ x ∈ X, ∀ y ∈ X, StrongLT y x → u y < u x) ∧ D.UtilityRationalizes u,
      AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)].TFAE := by
  have hne := ne_zero_of_normalized hn
  have : Nonempty ι := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact (Function.ne_iff.1 (hne k)).nonempty
  have H := remark_4_3 hX hconv hc D
  tfae_have 1 ↔ 2 := (H.out 1 2).trans (generalHARP_iff_harp hn)
  tfae_have 1 ↔ 3 := by
    refine (H.out 1 3).trans (exists_congr fun U => ?_)
    simp only [hn, mul_one]
    exact ⟨fun h => ⟨fun k => (h.2.1 k).2 (hne k), h.2.2⟩,
      fun h => ⟨fun k => (h.1 k).le, fun k => iff_of_true (h.1 k) (hne k), h.2⟩⟩
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 1 ↔ 5 := H.out 1 5
  tfae_finish

/-- The utility in (IV) of Theorem 4.2 can moreover be taken strictly increasing and homogeneous of
degree one, on all of `ℝⁿ`. -/
theorem theorem_4_2_utility [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (hc : IsCone X) (D : Dataset κ X) (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1)
    {R : X → X → Prop} (hR : IsPreference R) (hl : LocallyNonsatiated R) (hh : HomotheticPref R)
    (h : D.WeaklyRationalizes R) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) ∧ D.UtilityRationalizes u := by
  have hne := ne_zero_of_normalized hn
  have : Nonempty ι := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact (Function.ne_iff.1 (hne k)).nonempty
  obtain ⟨U, -, hU, h'⟩ := (generalHARP_of_acyclic hX.nonneg hc
    (homotheticRevealed_acyclic hc hR hl hh h)).exists_numbers hX.nonneg
  exact exists_homothetic_utility hX D (fun k hk => (hU k).2 hk) h'

/-! ### Claims in the text -/

/-- **The necessary condition of p. 61** (Chambers-Echenique), for two observations with nonzero
bundles and arbitrary incomes: with `θ = (p l · x l) / (p l · x k)` a homothetic, locally
nonsatiated rationalization requires `θ p k · x k ≤ p k · x l`, or
`1 ≤ (p k · x l / p k · x k) (p l · x k / p l · x l)`. -/
theorem claim_4_2_two_observations (hX : IsConsumptionSpace X) (hc : IsCone X)
    {D : Dataset κ X} {R : X → X → Prop} (hR : IsPreference R) (hl : LocallyNonsatiated R)
    (hh : HomotheticPref R) (h : D.WeaklyRationalizes R) {k l : κ} (hk : D.x k ≠ 0)
    (hl' : D.x l ≠ 0) :
    (D.p l ⬝ᵥ D.x l) / (D.p l ⬝ᵥ D.x k) * (D.p k ⬝ᵥ D.x k) ≤ D.p k ⬝ᵥ D.x l ∧
      1 ≤ (D.p k ⬝ᵥ D.x l) / (D.p k ⬝ᵥ D.x k) *
        ((D.p l ⬝ᵥ D.x k) / (D.p l ⬝ᵥ D.x l)) := by
  have h1 := generalHARP_of_acyclic hX.nonneg hc (homotheticRevealed_acyclic hc hR hl hh h) 1
    fun i => if i = 0 then k else l
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, one_ne_zero, zero_add,
    ↓reduceIte] at h1
  have hkk := expenditure_pos hX.nonneg D k hk
  have hll := expenditure_pos hX.nonneg D l hl'
  have hlk := expenditure_pos hX.nonneg D l hk
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hlk]
    linarith
  · rw [div_mul_div_comm, le_div_iff₀ (mul_pos hkk hll)]
    linarith

/-- **Supporting hyperplanes** (Chambers-Echenique, p. 60): if `p` supports the upper contour set
of a homothetic preference at `x`, it supports the upper contour set at `θ x`, for `θ > 0`. -/
theorem claim_4_2_supporting (hc : IsCone X) {R : X → X → Prop} (hh : HomotheticPref R)
    {p : ι → ℝ} {x x' : X} {θ : ℝ} (hθ : 0 < θ) (hx : (x' : ι → ℝ) = θ • (x : ι → ℝ))
    (h : ∀ y : X, R y x → p ⬝ᵥ (x : ι → ℝ) ≤ p ⬝ᵥ (y : ι → ℝ)) (y : X) (hy : R y x') :
    p ⬝ᵥ (x' : ι → ℝ) ≤ p ⬝ᵥ (y : ι → ℝ) := by
  have h1 := h ⟨θ⁻¹ • y, hc _ y.2 _ (inv_pos.2 hθ).le⟩
    (hh θ⁻¹ (inv_pos.2 hθ) y x' _ _ rfl (by rw [hx, smul_smul, inv_mul_cancel₀ hθ.ne',
      one_smul]) hy)
  rw [hx, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_smul, smul_eq_mul] at h1
  rwa [le_inv_mul_iff₀ hθ] at h1

/-- **HARP is stronger than GARP** (Chambers-Echenique, p. 61), for incomes equal to one. -/
theorem claim_4_2_harp_garp (hX : ∀ x ∈ X, 0 ≤ x) {D : Dataset κ X}
    (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h : HARP D) : D.GARP := by
  rw [Dataset.claim_3_1_garp_iff_seq]
  intro L k hk hle
  simp only [hn] at hle ⊢
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hjne⟩ := hne
  have hlt := lt_of_le_of_ne (hle j hj) hjne
  have hj' := Finset.mem_range.2 hj
  have h1 : ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) < 1 := by
    rw [← Finset.mul_prod_erase _ _ hj']
    refine lt_of_le_of_lt (mul_le_of_le_one_right (expenditure_nonneg hX D _ _) ?_) hlt
    exact Finset.prod_le_one₀ (fun i _ => expenditure_nonneg hX D _ _)
      fun i hi => hle i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
  rcases L with - | L
  · exact absurd hj (Nat.not_lt_zero j)
  · have h2 := h L k
    rw [Finset.prod_range_succ, hk, mul_comm] at h1
    exact h2.not_gt h1

/-- The situation of Figure 4.2, p. 60: `x = (1, 0)` at prices `(1, 1/2)` and `x' = (0, 3)` at
prices `(1/6, 1/3)`. -/
noncomputable def figure_4_2 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![1, 0], ![0, 3]]
  p := ![![1, 1 / 2], ![1 / 6, 1 / 3]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

/-- The projected data of Figure 4.2(b): the bundle `x` is replaced by `θ x = (6, 0)`, which lies on
the budget line of `x'`. -/
noncomputable def figure_4_2_projected : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![6, 0], ![0, 3]]
  p := ![![1, 1 / 2], ![1 / 6, 1 / 3]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

theorem isCone_nonneg (ι : Type*) : IsCone {x : ι → ℝ | 0 ≤ x} := fun _ hx _ hα i =>
  mul_nonneg hα (hx i)

/-- **Figure 4.2** (Chambers-Echenique, pp. 60-61): the data have incomes one and satisfy GARP, but
they violate HARP and have no locally nonsatiated homothetic rationalization; the projected data
violate WARP. So HARP is strictly stronger than GARP. -/
theorem claim_4_2_figure :
    (∀ k, figure_4_2.p k ⬝ᵥ figure_4_2.x k = 1) ∧ figure_4_2.GARP ∧ ¬ HARP figure_4_2 ∧
      (¬ ∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        figure_4_2.WeaklyRationalizes R) ∧
      figure_4_2_projected.x 0 = (6 : ℝ) • figure_4_2.x 0 ∧
      figure_4_2.p 1 ⬝ᵥ figure_4_2_projected.x 0 = figure_4_2.p 1 ⬝ᵥ figure_4_2.x 1 ∧
      ¬ figure_4_2_projected.WARP := by
  have hn : ∀ k, figure_4_2.p k ⬝ᵥ figure_4_2.x k = 1 := by
    simp only [Fin.forall_fin_two, figure_4_2, dotProduct, Fin.sum_univ_two]
    norm_num
  have hH : ¬ HARP figure_4_2 := by
    intro h
    have := h 1 fun i => if i = 0 then 0 else 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_ne_zero, zero_add,
      ↓reduceIte, figure_4_2, dotProduct, Fin.sum_univ_two] at this
    norm_num at this
  refine ⟨hn, ?_, hH, fun h => hH (((theorem_4_2 (isConsumptionSpace_nonneg _) (convex_Ici 0)
    (isCone_nonneg _) _ hn).out 1 2).1 h), ?_, ?_, fun h => ?_⟩
  · have hU : AfriatNumbers figure_4_2.excess ![1, 2] ![3, 1] := by
      refine ⟨by simp [Fin.forall_fin_succ], by simp [Fin.forall_fin_succ], ?_⟩
      simp only [Fin.forall_fin_two, Dataset.excess, figure_4_2, dotProduct, Fin.sum_univ_two,
        Pi.sub_apply]
      norm_num
    exact Dataset.garp_iff_matrixGARP.2 hU.matrixGARP
  · ext i
    fin_cases i <;> simp [figure_4_2, figure_4_2_projected]
  · simp only [figure_4_2, figure_4_2_projected, dotProduct, Fin.sum_univ_two]
    norm_num
  · have := h 1 0
    simp only [figure_4_2_projected, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- An instance of the hypotheses and statements of Theorem 4.2 with two different observations:
the bundles `(1/2, 1/4)` and `(1/4, 1/2)` at prices `(1, 2)` and `(2, 1)`, which maximize
`√(x₁ x₂)`. -/
theorem theorem_4_2_instance : ∃ D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x},
    (∀ k, D.p k ⬝ᵥ D.x k = 1) ∧ D.x 0 ≠ D.x 1 ∧ HARP D := by
  let D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} :=
    { x := ![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]]
      p := ![![1, 2], ![2, 1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  have hn : ∀ k, D.p k ⬝ᵥ D.x k = 1 := by
    simp only [Fin.forall_fin_two, D, dotProduct, Fin.sum_univ_two]
    norm_num
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 < U k) ∧ ∀ k l, U k ≤ U l * (D.p l ⬝ᵥ D.x k) := by
    refine ⟨1, fun _ => one_pos, ?_⟩
    simp only [Fin.forall_fin_two, D, dotProduct, Fin.sum_univ_two, Pi.one_apply]
    norm_num
  refine ⟨D, hn, fun h => ?_, ((theorem_4_2 (isConsumptionSpace_nonneg _) (convex_Ici 0)
    (isCone_nonneg _) D hn).out 2 3).2 h3⟩
  have := congrFun h 0
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  norm_num at this

/-! ### Remark 4.3 as printed -/

/-- **Remark 4.3 fails as printed** for condition (III): if one observed bundle is zero and another
is not, the data can have a homothetic rationalization, and satisfy the non-normalized axiom,
although no strictly positive numbers satisfy `U k p l · x l ≤ U l p l · x k`. -/
theorem remark_4_3_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      (∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R) ∧ GeneralHARP D ∧
      ¬ ∃ U : Fin 2 → ℝ, (∀ k, 0 < U k) ∧
        ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![0, 1]
      p := fun _ => 1
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := fun _ _ => one_pos }
  have H := remark_4_3 (isConsumptionSpace_nonneg _) (convex_Ici 0) (isCone_nonneg _) D
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) :=
    ⟨![0, 1], by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two, D],
      by simp [Fin.forall_fin_two, D]⟩
  refine ⟨D, (H.out 1 3).2 h3, (H.out 2 3).2 h3, ?_⟩
  rintro ⟨U, hU, h⟩
  have := h 0 1
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_zero, dotProduct_one,
    Finset.univ_unique, Pi.one_apply, Finset.sum_const, Finset.card_singleton, one_smul,
    mul_one, mul_zero] at this
  exact (hU 0).not_ge this

/-- **The axiom displayed in Remark 4.3 is misprinted**: with the factors `p^{k_1} · x^{k_{i+1}}`
instead of `p^{k_i} · x^{k_{i+1}}` it is not necessary. One good, bundles `1`, `1` at prices `1`,
`2`, and the sequence `0, 1, 0`. -/
theorem remark_4_3_axiom_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      (∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ HomotheticPref R ∧
        D.WeaklyRationalizes R) ∧
      ¬ ∀ (L : ℕ) (k : ℕ → Fin 2), ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) ≤
        D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k 0) ⬝ᵥ D.x (k (i + 1)) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := fun _ => 1
      p := ![1, 2]
      mem := fun _ => (zero_le_one : (0 : Fin 1 → ℝ) ≤ 1)
      price_pos := by simp [Fin.forall_fin_succ] }
  have H := remark_4_3 (isConsumptionSpace_nonneg _) (convex_Ici 0) (isCone_nonneg _) D
  have h3 : ∃ U : Fin 2 → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) :=
    ⟨1, fun _ => zero_le_one, fun _ => iff_of_true one_pos one_ne_zero, fun _ _ => le_rfl⟩
  refine ⟨D, (H.out 1 3).2 h3, fun h => ?_⟩
  have := h 2 fun i => if i = 1 then 1 else 0
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, D, dotProduct,
    Finset.univ_unique, Finset.sum_singleton] at this
  norm_num at this

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quasilinear utility

Chambers and Echenique, *Revealed Preference Theory*, §4.2.3 (pp. 65-66): data rationalized by a
quasilinear utility `u x + y`, where `y` is the consumption of a numeraire with price one.

* `theorem_4_6`: Theorem 4.6, equivalence with the inequalities `U k ≤ U l + p l · (x k - x l)` and
  with cyclic monotonicity.
* `theorem_4_6_potential`: the utility of the printed proof, as an infimum over sequences.
* `claim_4_2_quasilinear_budget`: maximization of `u x + y` on a budget set.
* `remark_4_7`: the version with positive consumption of the numeraire.

Corrections. In the proof of Theorem 4.6 the sequences must end, not start, at the fixed observation
(`theorem_4_6_potential_printed_false`). In Remark 4.7 consumption of the numeraire has to be
strictly positive at the observed choices for (IV) to imply (II)
(`remark_4_7_needs_positive`). Theorem 4.6 needs at least one good besides the numeraire, since
without goods no utility is locally nonsatiated.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The utility `u` quasilinearly rationalizes the data: every `x k` maximizes `u x - p k · x` on
`X` (Chambers-Echenique, p. 65). -/
def QuasilinearRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, u y - D.p k ⬝ᵥ y ≤ u (D.x k) - D.p k ⬝ᵥ D.x k

/-- The dataset is **quasilinear rationalizable** (p. 65): by a locally nonsatiated utility. -/
def QuasilinearRationalizable (D : Dataset κ X) : Prop :=
  ∃ u : (ι → ℝ) → ℝ, LocallyNonsatiated (fun x y : X => u y ≤ u x) ∧ QuasilinearRationalizes u D

/-- The correspondence `ρ(y) = ⋃_{k : y = x k} {p k}`, p. 65. -/
def observedPrices (x p : κ → ι → ℝ) (y : ι → ℝ) : Set (ι → ℝ) := {z | ∃ k, y = x k ∧ z = p k}

omit [Fintype ι] in
theorem observedPrices_eq (x p : κ → ι → ℝ) :
    observedPrices x p = multiplierCorr x p fun _ => 1 := by
  funext y
  simp only [observedPrices, multiplierCorr, one_smul]

/-- (II) iff (III) in Theorem 4.6. -/
theorem observedPrices_cyclicallyMonotone_iff [Finite κ] [Nonempty κ] (D : Dataset κ X) :
    CyclicallyMonotone X (observedPrices D.x D.p) ↔
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
  rw [observedPrices_eq, claim_3_1_cyclicallyMonotone_iff D fun _ => one_pos]
  simp only [one_mul]

/-- The utility `min_k (U k + p k · (x - x k))` built from the numbers in (II) of Theorem 4.6. -/
theorem exists_quasilinear_utility [Finite κ] [Nonempty κ] {D : Dataset κ X} {U : κ → ℝ}
    (h : ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictMono u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ k, u (D.x k) = U k) ∧ ∀ k y, u y ≤ U k + D.p k ⬝ᵥ (y - D.x k) := by
  have := Fintype.ofFinite κ
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := afriatUtility_spec D (U := U) (lam := fun _ => 1)
    (fun _ => one_pos) (by simpa only [one_mul] using h)
  refine ⟨_, h1, h3, h2, h4, fun k y => ?_⟩
  have := h6 k y (Set.mem_univ y)
  rwa [one_smul, h4] at this

/-- **Theorem 4.6** (Chambers-Echenique, p. 65). Let `X` be a convex consumption space and `D` a
finite dataset with at least one observation. The following are equivalent: (I) `D` is quasilinear
rationalizable; (II) there are numbers `U k` with `U k ≤ U l + p l · (x k - x l)` for all `k`, `l`;
(III) the correspondence `ρ(x) = ⋃_{k : x = x k} {p k}` is cyclically monotone; (IV) `D` is
quasilinear rationalizable by a continuous, strictly increasing, concave utility. -/
theorem theorem_4_6 [Finite κ] [Nonempty κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : Dataset κ X) :
    [QuasilinearRationalizable D,
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l),
      CyclicallyMonotone X (observedPrices D.x D.p),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ StrictMonoOn u X ∧ ConcaveOn ℝ X u ∧
        QuasilinearRationalizes u D].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨u, -, h⟩
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := h l _ (D.mem k)
    rw [dotProduct_sub]
    linarith
  tfae_have 2 ↔ 3 := (observedPrices_cyclicallyMonotone_iff D).symm
  tfae_have 2 → 4 := by
    rintro ⟨U, h⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_quasilinear_utility h
    refine ⟨u, h1.continuousOn, h2.strictMonoOn X, h3.subset (Set.subset_univ X) hconv,
      fun k y _ => ?_⟩
    have := h5 k y
    rw [dotProduct_sub] at this
    rw [h4]
    linarith
  tfae_have 4 → 1 := by
    rintro ⟨u, -, hm, -, h⟩
    have hu := represents_self fun x : X => u x
    have hs : StrictlyMonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => hm x.2 y.2 hxy
    exact ⟨u, locallyNonsatiated_of_monotonicPref hX hs.monotonicPref, h⟩
  tfae_finish

/-- An instance of Theorem 4.6: one good, `1` unit bought at price `2` and `2` units at price `1`.
With the prices exchanged the data are not quasilinear rationalizable. -/
theorem theorem_4_6_instance :
    (∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}, D.x 0 ≠ D.x 1 ∧
      QuasilinearRationalizable D) ∧
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}, ¬ QuasilinearRationalizable D := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![2], ![1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  let D' : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![1], ![2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  constructor
  · have h2 : ∃ U : Fin 2 → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
      refine ⟨![0, 1], ?_⟩
      simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
        Pi.sub_apply]
      norm_num
    refine ⟨D, fun h => ?_, ((theorem_4_6 (isConsumptionSpace_nonneg _) (convex_Ici 0) D).out
      1 2).2 h2⟩
    have := congrFun h 0
    simp [D] at this
  · refine ⟨D', fun h => ?_⟩
    obtain ⟨U, hU⟩ := ((theorem_4_6 (isConsumptionSpace_nonneg _) (convex_Ici 0) D').out 1 2).1 h
    have h1 := hU 0 1
    have h2 := hU 1 0
    simp only [D', dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at h1 h2
    norm_num at h1 h2
    linarith

/-! ### The utility in the printed proof -/

/-- The sums in the proof of Theorem 4.6 (p. 66) at the point `y`, for the sequence `k 0, …, k M`:
`p (k 0) · (y - x (k 0)) + ∑ p (k (i + 1)) · (x (k i) - x (k (i + 1)))`. -/
def quasilinearSum (D : Dataset κ X) (M : ℕ) (k : ℕ → κ) (y : ι → ℝ) : ℝ :=
  D.p (k 0) ⬝ᵥ (y - D.x (k 0)) +
    ∑ i ∈ Finset.range M, D.p (k (i + 1)) ⬝ᵥ (D.x (k i) - D.x (k (i + 1)))

/-- **The utility of the proof of Theorem 4.6** (Chambers-Echenique, p. 66, corrected): if `ρ` is
cyclically monotone, then for a fixed observation `o` the infimum `u y` of the sums over all
sequences that end at `o` is finite, and the function `u` is concave on a convex `X`, strictly
increasing, and quasilinearly rationalizes the data. -/
theorem theorem_4_6_potential [Finite κ] (hconv : Convex ℝ X) (D : Dataset κ X)
    (h : CyclicallyMonotone X (observedPrices D.x D.p)) (o : κ) :
    ∃ u : (ι → ℝ) → ℝ,
      (∀ y, IsGLB {r | ∃ (M : ℕ) (k : ℕ → κ), k M = o ∧ r = quasilinearSum D M k y} (u y)) ∧
      ConcaveOn ℝ X u ∧ StrictMono u ∧ QuasilinearRationalizes u D := by
  have : Nonempty κ := ⟨o⟩
  obtain ⟨U, hU⟩ := (observedPrices_cyclicallyMonotone_iff D).1 h
  obtain ⟨w, -, -, -, hw, hw'⟩ := exists_quasilinear_utility hU
  let P : (ι → ℝ) → Set ℝ := fun y =>
    {r | ∃ (M : ℕ) (k : ℕ → κ), k M = o ∧ r = quasilinearSum D M k y}
  have hne : ∀ y, (P y).Nonempty := fun y => ⟨_, 0, fun _ => o, rfl, rfl⟩
  have hb : ∀ y, BddBelow (P y) := by
    refine fun y => ⟨w y - U o, ?_⟩
    rintro r ⟨M, k, hM, rfl⟩
    have h1 := hw' (k 0) y
    have h2 : U (k 0) - U (k M) ≤
        ∑ i ∈ Finset.range M, D.p (k (i + 1)) ⬝ᵥ (D.x (k i) - D.x (k (i + 1))) := by
      rw [← Finset.sum_range_sub' fun i => U (k i)]
      exact Finset.sum_le_sum fun i _ => by linarith [hU (k i) (k (i + 1))]
    rw [hM] at h2
    rw [quasilinearSum]
    linarith
  have hglb : ∀ y, IsGLB (P y) (sInf (P y)) := fun y => isGLB_csInf (hne y) (hb y)
  refine ⟨fun y => sInf (P y), hglb, ⟨hconv, fun x _ y _ a b ha hb' hab => ?_⟩, fun x y hxy => ?_,
    fun l y _ => ?_⟩
  · refine le_csInf (hne _) ?_
    rintro r ⟨M, k, hM, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left ((hglb x).1 ⟨M, k, hM, rfl⟩) ha
    have h2 := mul_le_mul_of_nonneg_left ((hglb y).1 ⟨M, k, hM, rfl⟩) hb'
    simp only [quasilinearSum, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at h1 h2 ⊢
    obtain rfl : b = 1 - a := by linarith
    linarith
  · obtain ⟨m, hm⟩ := Finite.exists_min fun k => D.p k ⬝ᵥ (y - x)
    have hpos : 0 < D.p m ⬝ᵥ (y - x) := by
      rw [dotProduct_sub]
      exact sub_pos.2 (D.p_strictMono m hxy)
    have : sInf (P x) + D.p m ⬝ᵥ (y - x) ≤ sInf (P y) := by
      refine le_csInf (hne y) ?_
      rintro r ⟨M, k, hM, rfl⟩
      have h1 := (hglb x).1 ⟨M, k, hM, rfl⟩
      have h2 := hm (k 0)
      simp only [quasilinearSum, dotProduct_sub] at h1 h2 ⊢
      linarith
    simp only
    linarith
  · have : sInf (P y) - D.p l ⬝ᵥ (y - D.x l) ≤ sInf (P (D.x l)) := by
      refine le_csInf (hne _) ?_
      rintro r ⟨M, k, hM, rfl⟩
      have h1 := (hglb y).1 ⟨M + 1, fun i => Nat.casesOn i l k, hM, rfl⟩
      simp only [quasilinearSum, Finset.sum_range_succ'] at h1 ⊢
      change sInf (P y) ≤ D.p l ⬝ᵥ (y - D.x l) +
        (_ + D.p (k 0) ⬝ᵥ (D.x l - D.x (k 0))) at h1
      linarith
    rw [dotProduct_sub] at this
    simp only
    linarith

/-- **The printed base point is wrong** (Chambers-Echenique, p. 66). If instead the first member of
the sequences is the fixed observation, the infimum need not rationalize the data: one good, `1`
unit bought at price `2` and `2` units at price `1`, base point the first observation. The infimum
is then affine with slope `2`. -/
theorem theorem_4_6_potential_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      CyclicallyMonotone {x : Fin 1 → ℝ | 0 ≤ x} (observedPrices D.x D.p) ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, (∀ y ∈ {x : Fin 1 → ℝ | 0 ≤ x},
        IsGLB {r | ∃ (M : ℕ) (k : ℕ → Fin 2), k 0 = 0 ∧ r = quasilinearSum D M k y} (u y)) ∧
        QuasilinearRationalizes u D := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![2], ![1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, (observedPrices_cyclicallyMonotone_iff D).2 ⟨![0, 1], ?_⟩, ?_⟩
  · simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Pi.sub_apply]
    norm_num
  · rintro ⟨u, hu, hr⟩
    have h2 : (![2] : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 ≤ x} := by simp [Pi.le_def]
    have h3 : (![3] : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 ≤ x} := by simp [Pi.le_def]
    have h4 : u ![2] + 2 ≤ u ![3] := by
      refine (hu _ h3).2 ?_
      rintro r ⟨M, k, hk, rfl⟩
      have := (hu _ h2).1 ⟨M, k, hk, rfl⟩
      simp only [quasilinearSum, hk] at this ⊢
      have e : D.p 0 ⬝ᵥ (![3] - D.x 0) = D.p 0 ⬝ᵥ (![2] - D.x 0) + 2 := by
        simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
        norm_num
      rw [e]
      linarith
    have h5 := hr 1 _ h3
    simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton] at h5
    norm_num at h5
    linarith

/-! ### The budget problem and first-order conditions -/

/-- **Quasilinear maximization** (Chambers-Echenique, p. 65): when the consumption `y` of the
numeraire may be negative, `(x, y)` maximizes `u x + y` subject to `p · x + y ≤ I` iff `x` maximizes
`u x - p · x` and the budget is spent. Local nonsatiation of `u`, which the book mentions, is not
needed, because the numeraire is always desired. -/
theorem claim_4_2_quasilinear_budget (X : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) (p x : ι → ℝ)
    (y I : ℝ) :
    (p ⬝ᵥ x + y ≤ I ∧ ∀ x' ∈ X, ∀ y', p ⬝ᵥ x' + y' ≤ I → u x' + y' ≤ u x + y) ∧ x ∈ X ↔
      (y = I - p ⬝ᵥ x ∧ ∀ x' ∈ X, u x' - p ⬝ᵥ x' ≤ u x - p ⬝ᵥ x) ∧ x ∈ X := by
  refine and_congr_left fun hx => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨by linarith, ?_⟩⟩
  · have hy : y = I - p ⬝ᵥ x :=
      le_antisymm (by linarith) (by linarith [h2 x hx (I - p ⬝ᵥ x) (by linarith)])
    exact ⟨hy, fun x' hx' => by linarith [h2 x' hx' (I - p ⬝ᵥ x') (by linarith)]⟩
  · intro x' hx' y' h
    linarith [h2 x' hx']

/-- **The first-order condition `∇u(x) = p`** (Chambers-Echenique, p. 66): a differentiable
quasilinear rationalization has the observed price as its gradient at an interior bundle; the
Lagrange multiplier of Afriat's theorem is one. -/
theorem claim_4_2_quasilinear_gradient [DecidableEq ι] {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : QuasilinearRationalizes u D) {k : κ} (hx : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) :
    (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = D.p k := by
  refine (supergradient_eq_gradient hx hd fun y hy => ?_).symm
  have := h k y hy
  rw [dotProduct_sub]
  linarith

/-! ### Remark 4.7 -/

/-- (IV) implies (II) in Remark 4.7: if `u` is concave and `(x k, y k)` with `y k > 0` maximizes
`u x + y` under the budget constraint and `y ≥ 0`, then `u` rationalizes the data without the
constraint `y ≥ 0`. -/
theorem quasilinearRationalizes_of_constrained {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (hu : ConcaveOn ℝ X u) {I : κ → ℝ} (hy : ∀ k, 0 < I k - D.p k ⬝ᵥ D.x k)
    (h : ∀ k, ∀ x' ∈ X, ∀ y' : ℝ, 0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k →
      u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)) :
    QuasilinearRationalizes u D := by
  intro k z hz
  set m := I k - D.p k ⬝ᵥ D.x k with hm
  have hm0 : 0 < m := hy k
  set d := D.p k ⬝ᵥ z - D.p k ⬝ᵥ D.x k with hd
  have hq : 0 < m + |d| := by positivity
  obtain ⟨e, he0, he1, hed⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e * d ≤ m := by
    refine ⟨m / (m + |d|), div_pos hm0 hq, ?_, ?_⟩
    · rw [div_le_one hq]
      linarith [abs_nonneg d]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self d]) hm0.le
  have h1 := hu.2 (D.mem k) hz (sub_nonneg.2 he1) he0.le (sub_add_cancel 1 e)
  have h2 := h k _ (hu.1 (D.mem k) hz (sub_nonneg.2 he1) he0.le (sub_add_cancel 1 e))
    (m - e * d) (by linarith) (by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hd]
      linarith)
  simp only [smul_eq_mul] at h1
  have h3 : e * (u z - u (D.x k) - d) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right h3 he0
  linarith

/-- **Remark 4.7** (Chambers-Echenique, p. 66). When incomes and the consumption of the numeraire
have to be positive, (II) and (III) of Theorem 4.6 are still equivalent to rationalization by a
continuous, strictly increasing, concave `u`: there is an income `I > 0`, the same for all
observations, such that `(x k, y k)` with `y k = I - p k · x k > 0` maximizes `u x + y` subject to
`p k · x + y ≤ I` and `y ≥ 0`. It is also equivalent that this holds for some incomes that may
differ between observations. -/
theorem remark_4_7 [Finite κ] [Nonempty κ] (hconv : Convex ℝ X) (D : Dataset κ X) :
    [∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l),
      CyclicallyMonotone X (observedPrices D.x D.p),
      ∃ (u : (ι → ℝ) → ℝ) (I : ℝ), ContinuousOn u X ∧ StrictMonoOn u X ∧ ConcaveOn ℝ X u ∧
        0 < I ∧ ∀ k, 0 < I - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ X, ∀ y' : ℝ, 0 ≤ y' →
          D.p k ⬝ᵥ x' + y' ≤ I → u x' + y' ≤ u (D.x k) + (I - D.p k ⬝ᵥ D.x k),
      ∃ (u : (ι → ℝ) → ℝ) (I : κ → ℝ), ContinuousOn u X ∧ StrictMonoOn u X ∧
        ConcaveOn ℝ X u ∧ ∀ k, 0 < I k ∧ 0 < I k - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ X, ∀ y' : ℝ,
          0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k →
            u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)].TFAE := by
  tfae_have 1 ↔ 2 := (observedPrices_cyclicallyMonotone_iff D).symm
  tfae_have 1 → 3 := by
    rintro ⟨U, hU⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_quasilinear_utility hU
    obtain ⟨m, hm⟩ := Finite.exists_max fun k => D.p k ⬝ᵥ D.x k
    refine ⟨u, |D.p m ⬝ᵥ D.x m| + 1, h1.continuousOn, h2.strictMonoOn X,
      h3.subset (Set.subset_univ X) hconv, by positivity, fun k => ⟨?_, fun x' _ y' _ hp => ?_⟩⟩
    · linarith [hm k, le_abs_self (D.p m ⬝ᵥ D.x m)]
    · have := h5 k x'
      rw [dotProduct_sub] at this
      rw [h4]
      linarith
  tfae_have 3 → 4 := fun ⟨u, I, h1, h2, h3, h4, h5⟩ =>
    ⟨u, fun _ => I, h1, h2, h3, fun k => ⟨h4, (h5 k).1, (h5 k).2⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, I, -, -, h3, h⟩
    have hq := quasilinearRationalizes_of_constrained h3 (fun k => (h k).2.1) fun k => (h k).2.2
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := hq l _ (D.mem k)
    rw [dotProduct_sub]
    linarith
  tfae_finish

/-- In Remark 4.7 the observed consumption of the numeraire must be strictly positive. If it may be
zero, (IV) does not imply (II): the utility `10 x` leads to `1` unit at price `1` and income `1`,
and to `2` units at price `2` and income `4`, and the inequalities have no solution. -/
theorem remark_4_7_needs_positive :
    ∃ (D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}) (u : (Fin 1 → ℝ) → ℝ) (I : Fin 2 → ℝ),
      Continuous u ∧ StrictMono u ∧ ConcaveOn ℝ {x : Fin 1 → ℝ | 0 ≤ x} u ∧
      (∀ k, 0 < I k ∧ 0 ≤ I k - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ {x : Fin 1 → ℝ | 0 ≤ x}, ∀ y' : ℝ,
        0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k → u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)) ∧
      ¬ ∃ U : Fin 2 → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![1], ![2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, fun x => 10 * x 0, ![1, 4], by fun_prop, fun x y hxy => ?_,
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, ?_, ?_⟩
  · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 hxy
    rw [Subsingleton.elim i 0] at hi
    simp only
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.default_eq_zero, Matrix.cons_val_fin_one]
    refine ⟨⟨by norm_num, by norm_num, fun x' hx' y' hy' h => ?_⟩,
      by norm_num, by norm_num, fun x' hx' y' hy' h => ?_⟩
    · linarith
    · linarith
  · rintro ⟨U, hU⟩
    have h1 := hU 0 1
    have h2 := hU 1 0
    simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at h1 h2
    norm_num at h1 h2
    linarith

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive separability with a single observation

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (pp. 64-65): additively separable
preferences over consumption streams and Proposition 4.5, the test with one observation
(Browning).

A stream is a vector `z : τ × ι → ℝ` over a finite set `τ` of periods and a finite set `ι` of goods
per period; `period z t` is the bundle of period `t`.

* `concave_perturbation`: moving from a point in several directions at once; used for the
  necessity parts here and in Theorem 4.4.
* `proposition_4_5`: the data are additively separably rationalizable by a concave and strictly
  increasing utility iff `ρ(x) = ⋃_{t : x = x_t} {p_t}` is cyclically monotone.
* `claim_4_2_one_observation`, `claim_4_2_additive_testable`: general utility maximization is not
  testable with one observation, additive separability is.

Departures. The assumption `x ≫ 0` of Proposition 4.5 is not needed: necessity is proved by a
perturbation toward observed bundles instead of first-order conditions. The sums on p. 64 start at
`t = 1`, not at `t = 0`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- Moving from `x₀` toward the points `x j` with weights `w j ≥ 0` of total at most one keeps in a
convex set, and a concave function increases at least by the weighted sum of its increments. -/
theorem concave_perturbation {E σ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype σ] {S : Set E}
    {h : E → ℝ} (hh : ConcaveOn ℝ S h) {x₀ : E} (h0 : x₀ ∈ S) {x : σ → E} (hx : ∀ j, x j ∈ S)
    {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j ≤ 1) :
    x₀ + ∑ j, w j • (x j - x₀) ∈ S ∧
      h x₀ + ∑ j, w j * (h (x j) - h x₀) ≤ h (x₀ + ∑ j, w j • (x j - x₀)) := by
  let W : Option σ → ℝ := fun o => o.elim (1 - ∑ j, w j) w
  let Y : Option σ → E := fun o => o.elim x₀ x
  have hW : ∀ o ∈ Finset.univ, 0 ≤ W o := by
    rintro (- | j) -
    exacts [sub_nonneg.2 hw1, hw j]
  have hW1 : ∑ o, W o = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hY : ∀ o ∈ Finset.univ, Y o ∈ S := by
    rintro (- | j) -
    exacts [h0, hx j]
  have e : ∑ o, W o • Y o = x₀ + ∑ j, w j • (x j - x₀) := by
    rw [Fintype.sum_option]
    simp only [W, Y, Option.elim_none, Option.elim_some, smul_sub, Finset.sum_sub_distrib,
      sub_smul, one_smul, Finset.sum_smul]
    abel
  have e' : ∑ o, W o • h (Y o) = h x₀ + ∑ j, w j * (h (x j) - h x₀) := by
    rw [Fintype.sum_option]
    simp only [W, Y, Option.elim_none, Option.elim_some, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, sub_mul, one_mul, Finset.sum_mul]
    ring
  rw [← e, ← e']
  exact ⟨hh.1.sum_mem hW hW1 hY, hh.le_map_sum hW hW1 hY⟩

variable {κ τ ι : Type*}

/-- The bundle consumed in period `t` in the stream `z`. -/
def period (z : τ × ι → ℝ) (t : τ) : ι → ℝ := fun i => z (t, i)

/-- The utility `∑_t u (z_t)` of a stream, p. 64. -/
def additiveUtility [Fintype τ] (u : (ι → ℝ) → ℝ) (z : τ × ι → ℝ) : ℝ := ∑ t, u (period z t)

/-- A preference over streams is **additively separable** (Chambers-Echenique, p. 64). -/
def AdditivelySeparable [Fintype τ] {X : Set (τ × ι → ℝ)} (R : X → X → Prop) : Prop :=
  ∃ u : (ι → ℝ) → ℝ, ∀ x y : X, R x y ↔
    additiveUtility u (y : τ × ι → ℝ) ≤ additiveUtility u (x : τ × ι → ℝ)

/-- The dataset is **additively separably rationalizable** by `u` (p. 64). -/
def AdditivelyRationalizes [Fintype τ] [Fintype ι] {X : Set (τ × ι → ℝ)} (u : (ι → ℝ) → ℝ)
    (D : Dataset κ X) : Prop := D.UtilityRationalizes (additiveUtility u)

/-- Additively separable rationalization in terms of preferences, as on p. 64. -/
theorem claim_4_2_additive_preference [Fintype τ] [Fintype ι] {X : Set (τ × ι → ℝ)}
    (D : Dataset κ X) :
    (∃ R : X → X → Prop, AdditivelySeparable R ∧ D.WeaklyRationalizes R) ↔
      ∃ u, AdditivelyRationalizes u D :=
  ⟨fun ⟨_, ⟨u, hu⟩, h⟩ => ⟨u, (Dataset.claim_3_1_utilityRationalizes_iff hu).2 h⟩,
    fun ⟨u, h⟩ => ⟨fun x y => additiveUtility u (y : τ × ι → ℝ) ≤
      additiveUtility u (x : τ × ι → ℝ), ⟨u, fun _ _ => Iff.rfl⟩,
      fun k y hy => h k y y.2 hy⟩⟩

theorem dotProduct_period [Fintype τ] [Fintype ι] (p z : τ × ι → ℝ) :
    p ⬝ᵥ z = ∑ t, period p t ⬝ᵥ period z t := by
  simp only [dotProduct, Fintype.sum_prod_type, period]

/-- Necessity in Proposition 4.5, without the assumption that `x` is strictly positive. -/
theorem cyclicallyMonotone_of_additive [Fintype τ] [Nonempty τ] [Fintype ι]
    (D : Dataset (Fin 1) {z : τ × ι → ℝ | 0 ≤ z}) {u : (ι → ℝ) → ℝ}
    (hu : ConcaveOn ℝ {x : ι → ℝ | 0 ≤ x} u) (hm : StrictMonoOn u {x : ι → ℝ | 0 ≤ x})
    (h : AdditivelyRationalizes u D) :
    CyclicallyMonotone {x : ι → ℝ | 0 ≤ x} (observedPrices (period (D.x 0)) (period (D.p 0))) := by
  intro n x z hx hz hn
  by_contra hS
  rw [not_le] at hS
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hS
    · exact h
  have hex : ∀ i, ∃ t, i < n → x i = period (D.x 0) t ∧ z i = period (D.p 0) t := fun i => by
    by_cases hi : i < n
    · obtain ⟨t, ht⟩ := hz i hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨Classical.arbitrary τ, fun h => absurd h hi⟩
  choose t ht using hex
  classical
  have hxS : ∀ i ≤ n, 0 ≤ x i := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · exact hx i h
    · rw [hn]
      exact hx 0 hn0
  have hD : ∀ s, 0 ≤ period (D.x 0) s := fun s i => D.mem 0 (s, i)
  let Y : Fin n → τ → ι → ℝ := fun i s => if t i = s then x (i + 1) else period (D.x 0) s
  have hY : ∀ s i, 0 ≤ Y i s := fun s i => by
    dsimp only [Y]
    split_ifs
    exacts [hxS _ i.2, hD s]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have key := fun s => concave_perturbation hu (hD s) (hY s) (w := fun _ => (n : ℝ)⁻¹)
    (fun _ => (inv_pos.2 hn').le) (by simp [hn'.ne'])
  let y : τ × ι → ℝ := fun q => (period (D.x 0) q.1 +
    ∑ i, (n : ℝ)⁻¹ • (Y i q.1 - period (D.x 0) q.1)) q.2
  have hyp : ∀ s, period y s = period (D.x 0) s +
      ∑ i, (n : ℝ)⁻¹ • (Y i s - period (D.x 0) s) := fun s => rfl
  have hy : y ∈ {z : τ × ι → ℝ | 0 ≤ z} := fun q => (key q.1).1 q.2
  have hsum : ∀ (F : τ → (ι → ℝ) → ℝ), (∀ s, F s (period (D.x 0) s) = 0) →
      ∑ s, ∑ i, F s (Y i s) = ∑ i ∈ Finset.range n, F (t i) (x (i + 1)) := by
    intro F hF
    rw [Finset.sum_comm, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (t i)]
    · simp [Y]
    · intro s _ hs
      simp only [Y, hs.symm, ↓reduceIte, hF]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hcost : D.p 0 ⬝ᵥ y < D.p 0 ⬝ᵥ D.x 0 := by
    have h1 : D.p 0 ⬝ᵥ y = D.p 0 ⬝ᵥ D.x 0 +
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i) := by
      rw [dotProduct_period, dotProduct_period (D.p 0) (D.x 0)]
      simp only [hyp, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum (fun s v => period (D.p 0) s ⬝ᵥ (v - period (D.x 0) s)) fun s => by simp]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := ht i (Finset.mem_range.1 hi)
      rw [← h1, ← h2]
    rw [h1]
    linarith [mul_neg_of_pos_of_neg (inv_pos.2 hn') hS]
  have hutil : additiveUtility u (D.x 0) ≤ additiveUtility u y := by
    have h1 : ∑ s, (u (period (D.x 0) s) + ∑ i, (n : ℝ)⁻¹ * (u (Y i s) - u (period (D.x 0) s)))
        = additiveUtility u (D.x 0) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum (fun s v => u v - u (period (D.x 0) s)) fun s => sub_self _]
      have : ∑ i ∈ Finset.range n, (u (x (i + 1)) - u (period (D.x 0) (t i))) = 0 := by
        rw [← sub_self (u (x 0))]
        nth_rewrite 1 [← hn]
        rw [← Finset.sum_range_sub fun i => u (x i)]
        exact Finset.sum_congr rfl fun i hi => by rw [(ht i (Finset.mem_range.1 hi)).1]
      rw [this, mul_zero, add_zero]
      rfl
    rw [← h1]
    exact Finset.sum_le_sum fun s _ => (key s).2
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [dotProduct] at hcost
  obtain ⟨w, hw, hyw, hwp⟩ := exists_affordable_gt (isConsumptionSpace_nonneg (τ × ι)) hy hcost
  have h1 : additiveUtility u y < additiveUtility u w :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ =>
      hm (fun i => hy (s, i)) (fun i => hw (s, i)) (gt_of_strongLT fun i => hyw (s, i))
  exact (hutil.trans_lt h1).not_ge (h 0 w hw hwp.le)

/-- **Proposition 4.5** (Browning; Chambers-Echenique, p. 65). One observation `(x, p)` of a stream
over `T ≥ 1` periods is additively separably rationalizable by a concave and strictly increasing
utility iff the correspondence `ρ(x) = ⋃_{t : x = x_t} {p_t}` is cyclically monotone. The book
assumes `x ≫ 0`, which is not needed. -/
theorem proposition_4_5 [Fintype τ] [Nonempty τ] [Fintype ι]
    (D : Dataset (Fin 1) {z : τ × ι → ℝ | 0 ≤ z}) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ {x : ι → ℝ | 0 ≤ x} u ∧
        StrictMonoOn u {x : ι → ℝ | 0 ≤ x} ∧ AdditivelyRationalizes u D) ↔
      CyclicallyMonotone {x : ι → ℝ | 0 ≤ x}
        (observedPrices (period (D.x 0)) (period (D.p 0))) := by
  refine ⟨fun ⟨u, hu, hm, h⟩ => cyclicallyMonotone_of_additive D hu hm h, fun h => ?_⟩
  let E : Dataset τ {x : ι → ℝ | 0 ≤ x} :=
    ⟨period (D.x 0), period (D.p 0), fun s i => D.mem 0 (s, i), fun s i => D.price_pos 0 (s, i)⟩
  obtain ⟨U, hU⟩ := (observedPrices_cyclicallyMonotone_iff E).1 h
  obtain ⟨u, -, h2, h3, h4, h5⟩ := exists_quasilinear_utility hU
  refine ⟨u, h3.subset (Set.subset_univ _) (convex_Ici 0), h2.strictMonoOn _, fun k y _ hp => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [dotProduct_period, dotProduct_period (D.p 0) (D.x 0)] at hp
  have h6 : ∀ s, u (period y s) ≤ u (period (D.x 0) s) +
      (period (D.p 0) s ⬝ᵥ period y s - period (D.p 0) s ⬝ᵥ period (D.x 0) s) := fun s => by
    have h7 := h5 s (period y s)
    rw [← h4, dotProduct_sub] at h7
    exact h7
  have h7 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h6 s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h7
  simp only [additiveUtility]
  linarith

/-- **General utility maximization is not testable with one observation** (Chambers-Echenique,
p. 65): any single observation is rationalized by a continuous, concave, strictly increasing
utility. -/
theorem claim_4_2_one_observation [Fintype ι] {X : Set (ι → ℝ)} (D : Dataset (Fin 1) X) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      D.UtilityRationalizes u := by
  refine ⟨fun x => D.p 0 ⬝ᵥ x, ?_, ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩,
    fun x y hxy => D.p_strictMono 0 hxy, fun k y _ hp => ?_⟩
  · simp only [dotProduct]
    fun_prop
  · simp only [dotProduct_add, dotProduct_smul]
    exact le_rfl
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hp

/-- **Additive separability is testable with one observation** (Chambers-Echenique, p. 65): with
two periods and one good, consumption `1` at price `1` and `2` at price `2` is not additively
separably rationalizable by any strictly increasing utility, concave or not. With the prices
exchanged it is, by a concave one. -/
theorem claim_4_2_additive_testable :
    (∃ D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z}, (∀ q, 0 < D.x 0 q) ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, StrictMonoOn u {x : Fin 1 → ℝ | 0 ≤ x} ∧
        AdditivelyRationalizes u D) ∧
    ∃ D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z}, (∀ q, 0 < D.x 0 q) ∧
      ∃ u : (Fin 1 → ℝ) → ℝ, ConcaveOn ℝ {x : Fin 1 → ℝ | 0 ≤ x} u ∧
        StrictMonoOn u {x : Fin 1 → ℝ | 0 ≤ x} ∧ AdditivelyRationalizes u D := by
  have hv : ∀ a b : ℝ, 0 < a → 0 < b → ∀ q : Fin 2 × Fin 1, 0 < ![a, b] q.1 := by
    rintro a b ha hb ⟨s, i⟩
    fin_cases s
    exacts [ha, hb]
  constructor
  · let D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z} :=
      { x := fun _ q => ![1, 2] q.1
        p := fun _ q => ![1, 2] q.1
        mem := fun _ q => (hv 1 2 one_pos two_pos q).le
        price_pos := fun _ q => hv 1 2 one_pos two_pos q }
    refine ⟨D, hv 1 2 one_pos two_pos, ?_⟩
    rintro ⟨u, hm, h⟩
    have h1 := h 0 (fun q => ![3, 1] q.1) (fun q => (hv 3 1 three_pos one_pos q).le) (by
      simp only [D, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Finset.sum_singleton]
      norm_num)
    simp only [additiveUtility, Fin.sum_univ_two] at h1
    change u (fun _ => 3) + u (fun _ => 1) ≤ u (fun _ => 1) + u (fun _ => 2) at h1
    have h2 : u (fun _ => 2) < u fun _ => 3 := by
      refine hm (fun _ => zero_le_two) (fun _ => zero_le_three) (gt_of_strongLT fun _ => ?_)
      norm_num
    linarith
  · let D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z} :=
      { x := fun _ q => ![1, 2] q.1
        p := fun _ q => ![2, 1] q.1
        mem := fun _ q => (hv 1 2 one_pos two_pos q).le
        price_pos := fun _ q => hv 2 1 two_pos one_pos q }
    refine ⟨D, hv 1 2 one_pos two_pos, (proposition_4_5 D).2 ?_⟩
    let E : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
      ⟨period (D.x 0), period (D.p 0), fun s i => D.mem 0 (s, i),
        fun s i => D.price_pos 0 (s, i)⟩
    refine (observedPrices_cyclicallyMonotone_iff E).2 ⟨![0, 1], ?_⟩
    simp only [Fin.forall_fin_two, E, D, period, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, Pi.sub_apply]
    norm_num

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Separable preferences and utilities

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (pp. 63-64): preferences and utilities
that are separable in one of two groups of goods.

The goods are the elements of `ι₁ ⊕ ι₂`, and the consumption space is the product `X₁ × X₂`, written
`productSpace X₁ X₂`; the book only says `X ⊆ X₁ × X₂`, but its definitions compare all bundles with
components in `X₁` and `X₂`.

* `claim_4_2_separable_iff`: a preference with a utility is separable in `X₁` iff the utility is.
* `claim_4_2_subproblem`: the choice of `x₁` solves a problem that depends on the other goods only
  through the budget left over.
* `separableSecond_subutility`: a concave separable utility has a concave subutility.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι₁ ι₂ : Type*}

/-- The bundle of the goods in the first group. -/
def firstGoods (z : ι₁ ⊕ ι₂ → ℝ) : ι₁ → ℝ := fun i => z (Sum.inl i)

/-- The bundle of the goods in the second group. -/
def secondGoods (z : ι₁ ⊕ ι₂ → ℝ) : ι₂ → ℝ := fun i => z (Sum.inr i)

/-- The consumption space `X₁ × X₂`, p. 64. -/
def productSpace (X₁ : Set (ι₁ → ℝ)) (X₂ : Set (ι₂ → ℝ)) : Set (ι₁ ⊕ ι₂ → ℝ) :=
  {z | firstGoods z ∈ X₁ ∧ secondGoods z ∈ X₂}

variable {X₁ : Set (ι₁ → ℝ)} {X₂ : Set (ι₂ → ℝ)}

/-- The bundle `(x₁, x₂)` as an element of `X₁ × X₂`. -/
def pairBundle (x₁ : X₁) (x₂ : X₂) : productSpace X₁ X₂ :=
  ⟨Sum.elim (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ), x₁.2, x₂.2⟩

/-- A preference on `X₁ × X₂` is **separable in `X₁`** (p. 64): the comparison of `x₁` and `x₁'`
does not depend on the common bundle of the other goods. -/
def SeparableInFirst (R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop) : Prop :=
  ∀ (x₁ x₁' : X₁) (x₂ y₂ : X₂),
    R (pairBundle x₁ x₂) (pairBundle x₁' x₂) ↔ R (pairBundle x₁ y₂) (pairBundle x₁' y₂)

/-- A utility on `X₁ × X₂` is **separable in `X₁`** (p. 64): `u (x₁, x₂) = g (f x₁) x₂` with `g`
strictly increasing in its first argument on `f(X₁)`. -/
def UtilitySeparableInFirst (X₁ : Set (ι₁ → ℝ)) (X₂ : Set (ι₂ → ℝ)) (u : (ι₁ ⊕ ι₂ → ℝ) → ℝ) :
    Prop :=
  ∃ (f : (ι₁ → ℝ) → ℝ) (g : ℝ → (ι₂ → ℝ) → ℝ),
    (∀ x₂ ∈ X₂, StrictMonoOn (fun y => g y x₂) (f '' X₁)) ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, u (Sum.elim x₁ x₂) = g (f x₁) x₂

/-- **The two definitions of separability agree** (Chambers-Echenique, p. 64): a preference with
utility `u` is separable in `X₁` iff `u` is. For the converse one can take `f = u (·, x₂)` for any
fixed `x₂`. -/
theorem claim_4_2_separable_iff (h₂ : X₂.Nonempty)
    {R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop} {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ}
    (hu : Represents (fun x : productSpace X₁ X₂ => u x) R) :
    SeparableInFirst R ↔ UtilitySeparableInFirst X₁ X₂ u := by
  constructor
  · intro h
    obtain ⟨o, ho⟩ := h₂
    have key : ∀ x ∈ X₁, ∀ y ∈ X₁, ∀ x₂ ∈ X₂,
        (u (Sum.elim y o) ≤ u (Sum.elim x o) ↔ u (Sum.elim y x₂) ≤ u (Sum.elim x x₂)) :=
      fun x hx y hy x₂ hx₂ => (hu _ _).symm.trans
        ((h ⟨x, hx⟩ ⟨y, hy⟩ ⟨o, ho⟩ ⟨x₂, hx₂⟩).trans (hu _ _))
    classical
    let f : (ι₁ → ℝ) → ℝ := fun x₁ => u (Sum.elim x₁ o)
    have hinv : ∀ x ∈ X₁, Function.invFunOn f X₁ (f x) ∈ X₁ ∧
        f (Function.invFunOn f X₁ (f x)) = f x := fun x hx =>
      ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    have heq : ∀ x ∈ X₁, ∀ x₂ ∈ X₂,
        u (Sum.elim (Function.invFunOn f X₁ (f x)) x₂) = u (Sum.elim x x₂) := by
      intro x hx x₂ hx₂
      obtain ⟨h1, h2⟩ := hinv x hx
      exact le_antisymm ((key x hx _ h1 x₂ hx₂).1 h2.le) ((key _ h1 x hx x₂ hx₂).1 h2.ge)
    refine ⟨f, fun y x₂ => u (Sum.elim (Function.invFunOn f X₁ y) x₂), ?_,
      fun x hx x₂ hx₂ => (heq x hx x₂ hx₂).symm⟩
    rintro x₂ hx₂ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [heq x hx x₂ hx₂, heq y hy x₂ hx₂]
    exact lt_of_not_ge fun hle => hxy.not_ge ((key x hx y hy x₂ hx₂).2 hle)
  · rintro ⟨f, g, hg, hug⟩ x y x₂ y₂
    have : ∀ z : X₂, R (pairBundle x z) (pairBundle y z) ↔ f y ≤ f x := fun z => by
      rw [hu]
      change u (Sum.elim (y : ι₁ → ℝ) z) ≤ u (Sum.elim (x : ι₁ → ℝ) z) ↔ _
      rw [hug _ y.2 _ z.2, hug _ x.2 _ z.2]
      exact (hg _ z.2).le_iff_le ⟨_, y.2, rfl⟩ ⟨_, x.2, rfl⟩
    rw [this, this]

theorem dotProduct_groups [Fintype ι₁] [Fintype ι₂] (p z : ι₁ ⊕ ι₂ → ℝ) :
    p ⬝ᵥ z = firstGoods p ⬝ᵥ firstGoods z + secondGoods p ⬝ᵥ secondGoods z := by
  simp only [dotProduct, Fintype.sum_sum_type, firstGoods, secondGoods]

/-- **The subproblem** (Chambers-Echenique, p. 64). Let `(x₁, x₂)` be optimal in the budget set of
prices `p` and income `m` for a preference that is separable in `X₁`. Then `x₁` is optimal for the
conditional preference on `X₁`, which is the same for every bundle `y₂` of the other goods, among
the bundles that cost at most `m - p₂ · x₂`. -/
theorem claim_4_2_subproblem [Fintype ι₁] [Fintype ι₂]
    {R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop} (hP : IsPreference R)
    (hR : SeparableInFirst R)
    {p : ι₁ ⊕ ι₂ → ℝ} {m : ℝ} {x₁ : X₁} {x₂ : X₂}
    (h : pairBundle x₁ x₂ ∈ demand R p m) (y₂ : X₂) (y₁ : X₁)
    (hy : firstGoods p ⬝ᵥ (y₁ : ι₁ → ℝ) ≤ m - secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ)) :
    firstGoods p ⬝ᵥ (x₁ : ι₁ → ℝ) ≤ m - secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ) ∧
      R (pairBundle x₁ y₂) (pairBundle y₁ y₂) := by
  have hc : ∀ z : X₁, p ⬝ᵥ (pairBundle z x₂ : ι₁ ⊕ ι₂ → ℝ) =
      firstGoods p ⬝ᵥ (z : ι₁ → ℝ) + secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ) := fun z =>
    dotProduct_groups _ _
  have h1 := h.1
  have h2 := h.2 (pairBundle y₁ x₂)
  rw [hc] at h1 h2
  refine ⟨by linarith, (hR x₁ y₁ x₂ y₂).1 (by_contra fun hn => ?_)⟩
  linarith [h2 ⟨(hP.complete _ _).resolve_left hn, hn⟩]

/-- If `u` is concave on `X₁ × X₂` and separable in `X₂`, that is `u (x₁, x₂) = g x₁ (f x₂)` with
`g x₁` strictly increasing, then for every `a ∈ X₁` the function `u (a, ·)` is a concave subutility:
it ranks the bundles in `X₂` as `f` and as every `u (x₁, ·)`. -/
theorem separableSecond_subutility {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {f : (ι₂ → ℝ) → ℝ}
    {g : (ι₁ → ℝ) → ℝ → ℝ} (hu : ConcaveOn ℝ (productSpace X₁ X₂) u)
    (hg : ∀ x₁ ∈ X₁, StrictMonoOn (g x₁) (f '' X₂))
    (h : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, u (Sum.elim x₁ x₂) = g x₁ (f x₂)) {a : ι₁ → ℝ} (ha : a ∈ X₁)
    (h₂ : Convex ℝ X₂) :
    ConcaveOn ℝ X₂ (fun x₂ => u (Sum.elim a x₂)) ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂, (u (Sum.elim x₁ x₂) ≤ u (Sum.elim x₁ y₂) ↔
        u (Sum.elim a x₂) ≤ u (Sum.elim a y₂)) := by
  refine ⟨⟨h₂, fun x hx y hy s t hs ht hst => ?_⟩, fun x₁ hx₁ x₂ hx₂ y₂ hy₂ => ?_⟩
  · have h1 := hu.2 (x := Sum.elim a x) ⟨ha, hx⟩ (y := Sum.elim a y) ⟨ha, hy⟩ hs ht hst
    have e : s • (Sum.elim a x : ι₁ ⊕ ι₂ → ℝ) + t • (Sum.elim a y : ι₁ ⊕ ι₂ → ℝ) =
        Sum.elim a (s • x + t • y) := by
      ext (i | i)
      · simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
        rw [← add_mul, hst, one_mul]
      · rfl
    rwa [e] at h1
  · have key : ∀ b ∈ X₁, (u (Sum.elim b x₂) ≤ u (Sum.elim b y₂) ↔ f x₂ ≤ f y₂) := fun b hb => by
      rw [h b hb _ hx₂, h b hb _ hy₂]
      exact (hg b hb).le_iff_le ⟨_, hx₂, rfl⟩ ⟨_, hy₂, rfl⟩
    rw [key x₁ hx₁, key a ha]

/-- An instance: `(x₁, x₂) ↦ x₁ (1 + x₂)` on `ℝ₊ × ℝ₊` with `x₁ ≥ 1` is separable in the first good
without being additively separable. -/
theorem utilitySeparableInFirst_instance :
    UtilitySeparableInFirst {x : Fin 1 → ℝ | 1 ≤ x} {x : Fin 1 → ℝ | 0 ≤ x}
      fun z => z (Sum.inl 0) * (1 + z (Sum.inr 0)) := by
  refine ⟨fun x => x 0, fun y x₂ => y * (1 + x₂ 0), fun x₂ hx₂ y _ y' _ h => ?_,
    fun _ _ _ _ => rfl⟩
  have : (0 : ℝ) ≤ x₂ 0 := hx₂ 0
  exact mul_lt_mul_of_pos_right h (by linarith)

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rationalization by a concave separable utility

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (p. 64) and §4.3 (pp. 69-70): Varian's
Theorem 4.4, stated in the book without proof.

* `SeparableRationalizes f g D`: `u (x₁, x₂) = g x₁ (f x₂)` rationalizes the data, with `f` and `g`
  concave and `g` strictly increasing in the subutility.
* `theorem_4_4`: the equivalence, for the product of two convex consumption spaces.
* `theorem_4_4_printed_false`: statement (III) as printed names the wrong group of goods.
* `claim_4_3_quah`: data with a separable but without a concave separable rationalization.

The step from (III) to (I) uses neither differentiability nor interior bundles. For one
observation, the multipliers exist by the theorem of the alternative unless some weights satisfy
the opposite inequalities, and moving from the observed bundle toward the other ones with these
weights would give an affordable better bundle.

Corrections and departures. The inequalities (4.2) concern the goods of the second group, so (III)
has to say "separable in `X₂`". A concave separable rationalization is read as one whose
aggregator `g` and subutility `f` are concave; then `u` is concave
(`SeparableRationalizes.concave`). Concavity of `u` alone also
suffices: `CE.CitedResults.theorem_4_4_concave_utility` in `../11_CitedResults`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι₁ ι₂ : Type*} {X₁ : Set (ι₁ → ℝ)} {X₂ : Set (ι₂ → ℝ)}

/-- The data on the second group of goods, `{(x₂ k, p₂ k)}`. -/
def secondData (D : Dataset κ (productSpace X₁ X₂)) : Dataset κ X₂ where
  x := fun k => secondGoods (D.x k)
  p := fun k => secondGoods (D.p k)
  mem := fun k => (D.mem k).2
  price_pos := fun k i => D.price_pos k (Sum.inr i)

/-- The data `{((x₁ k, V k), (p₁ k, 1 / mu k))}` of statement (II) of Theorem 4.4, in which the
subutility `V k` is a good with price `1 / mu k`. -/
noncomputable def macroData (D : Dataset κ (productSpace X₁ X₂)) (V mu : κ → ℝ)
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) :
    Dataset κ {z : Option ι₁ → ℝ | (fun i => z (some i)) ∈ X₁ ∧ 0 ≤ z none} where
  x := fun k o => o.elim (V k) (firstGoods (D.x k))
  p := fun k o => o.elim (1 / mu k) (firstGoods (D.p k))
  mem := fun k => ⟨(D.mem k).1, (hV k).le⟩
  price_pos := by
    rintro k (- | i)
    exacts [one_div_pos.2 (hmu k), D.price_pos k (Sum.inl i)]

variable [Fintype ι₁] [Fintype ι₂]

/-- Statement (I) of Theorem 4.4: the inequalities (4.1) and (4.2). -/
structure SeparableNumbers (D : Dataset κ (productSpace X₁ X₂)) (U V lam mu : κ → ℝ) : Prop where
  value_pos : ∀ k, 0 < U k
  sub_pos : ∀ k, 0 < V k
  mult_pos : ∀ k, 0 < lam k
  sub_mult_pos : ∀ k, 0 < mu k
  ineq_4_1 : ∀ k l, U k ≤ U l +
    lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
      lam l / mu l * (V k - V l)
  ineq_4_2 : ∀ k l, V k ≤ V l +
    mu l * (secondGoods (D.p l) ⬝ᵥ (secondGoods (D.x k) - secondGoods (D.x l)))

variable (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ)

/-- Statement (III) of Theorem 4.4, corrected: the utility `u (x₁, x₂) = g x₁ (f x₂)`, separable in
`X₂`, with concave subutility `f` and concave aggregator `g`, is continuous and monotonic and
rationalizes the data. -/
structure SeparableRationalizes (D : Dataset κ (productSpace X₁ X₂)) : Prop where
  sub_continuous : ContinuousOn f X₂
  sub_concave : ConcaveOn ℝ X₂ f
  agg_concave : ConcaveOn ℝ (X₁ ×ˢ (f '' X₂)) fun q => g q.1 q.2
  agg_strictMono : ∀ x₁ ∈ X₁, StrictMonoOn (g x₁) (f '' X₂)
  continuous : ContinuousOn (fun z => g (firstGoods z) (f (secondGoods z))) (productSpace X₁ X₂)
  monotonic : ∀ x ∈ productSpace X₁ X₂, ∀ y ∈ productSpace X₁ X₂, StrongLT y x →
    g (firstGoods y) (f (secondGoods y)) < g (firstGoods x) (f (secondGoods x))
  rationalizes : D.UtilityRationalizes fun z => g (firstGoods z) (f (secondGoods z))

/-- The utility `g x₁ (f x₂)` is then concave. -/
theorem SeparableRationalizes.concave {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) (h₁ : Convex ℝ X₁) :
    ConcaveOn ℝ (productSpace X₁ X₂) fun z => g (firstGoods z) (f (secondGoods z)) := by
  refine ⟨fun x hx y hy a b ha hb hab => ⟨h₁ hx.1 hy.1 ha hb hab,
    h.sub_concave.1 hx.2 hy.2 ha hb hab⟩, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := h.agg_concave.2 (x := (firstGoods x, f (secondGoods x))) ⟨hx.1, _, hx.2, rfl⟩
    (y := (firstGoods y, f (secondGoods y))) ⟨hy.1, _, hy.2, rfl⟩ ha hb hab
  have hm := h.agg_concave.1 (x := (firstGoods x, f (secondGoods x))) ⟨hx.1, _, hx.2, rfl⟩
    (y := (firstGoods y, f (secondGoods y))) ⟨hy.1, _, hy.2, rfl⟩ ha hb hab
  refine h1.trans ((h.agg_strictMono _ hm.1).monotoneOn hm.2
    ⟨_, h.sub_concave.1 hx.2 hy.2 ha hb hab, rfl⟩ ?_)
  exact h.sub_concave.2 hx.2 hy.2 ha hb hab

/-! ### (I) iff (II) -/

omit [Fintype ι₂] in
theorem macroData_excess (D : Dataset κ (productSpace X₁ X₂)) {V mu : κ → ℝ}
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) (k l : κ) :
    (macroData D V mu hV hmu).excess l k =
      firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l)) +
        1 / mu l * (V k - V l) := by
  simp only [Dataset.excess, macroData, dotProduct, Fintype.sum_option, Pi.sub_apply,
    Option.elim_none, Option.elim_some]
  ring

omit [Fintype ι₂] in
/-- For given `V` and `mu` the inequalities (4.1) are the Afriat inequalities of `macroData`. -/
theorem macroData_garp_iff [Finite κ] (D : Dataset κ (productSpace X₁ X₂)) {V mu : κ → ℝ}
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) :
    (macroData D V mu hV hmu).GARP ↔ ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, U k ≤ U l +
        lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
          lam l / mu l * (V k - V l) := by
  rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers]
  have e : ∀ (U lam : κ → ℝ) k l, U l + lam l * (macroData D V mu hV hmu).excess l k =
      U l + lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
          lam l / mu l * (V k - V l) := fun U lam k l => by
    rw [macroData_excess]
    ring
  exact ⟨fun ⟨U, lam, h⟩ => ⟨U, lam, h.value_pos, h.mult_pos, fun k l => e U lam k l ▸ h.ineq l k⟩,
    fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun l k => (e U lam k l).symm ▸ h k l⟩⟩

/-! ### (I) implies (III) -/

/-- The utility built from the numbers in (I): `f` is Afriat's utility for the second group, `g`
Afriat's utility for the data `macroData`. Both are defined, continuous, concave and strictly
increasing on the whole space. -/
theorem SeparableNumbers.exists_utility [Finite κ] [Nonempty κ] [Nonempty (ι₁ ⊕ ι₂)]
    {D : Dataset κ (productSpace X₁ X₂)} {U V lam mu : κ → ℝ} (h : SeparableNumbers D U V lam mu)
    (h₁ : Convex ℝ X₁) (h₂ : Convex ℝ X₂) :
    ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), Continuous f ∧ ConcaveOn ℝ Set.univ f ∧
      StrictMono f ∧ Continuous (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      ConcaveOn ℝ Set.univ (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun z : ι₁ ⊕ ι₂ → ℝ => g (firstGoods z) (f (secondGoods z))) ∧
      SeparableRationalizes f g D := by
  have := Fintype.ofFinite κ
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := afriatUtility_spec (secondData D) (U := V) (lam := mu)
    h.sub_mult_pos h.ineq_4_2
  set f := afriatUtility (secondData D) V mu
  let M := macroData D V mu h.sub_pos h.sub_mult_pos
  obtain ⟨G1, G2, G3, G4, -, G6⟩ := afriatUtility_spec M (U := U) (lam := lam)
    h.mult_pos fun k l => by
      have h1 := h.ineq_4_1 k l
      have h2 := macroData_excess D h.sub_pos h.sub_mult_pos k l
      rw [Dataset.excess] at h2
      rw [h2]
      calc U k ≤ _ := h1
        _ = _ := by ring
  set G := afriatUtility M U lam
  let E : (ι₁ → ℝ) × ℝ → Option ι₁ → ℝ := fun q o => o.elim q.2 q.1
  have hE1 : Continuous E := by
    refine continuous_pi fun o => ?_
    rcases o with - | i
    · exact continuous_snd
    · exact (continuous_apply i).comp continuous_fst
  have hE2 : ∀ (a b : ℝ) (q r : (ι₁ → ℝ) × ℝ), E (a • q + b • r) = a • E q + b • E r := by
    intro a b q r
    funext o
    rcases o with - | i <;> rfl
  have hEle : ∀ q r, E q ≤ E r ↔ q ≤ r := fun q r =>
    ⟨fun h => ⟨fun i => h (some i), h none⟩, fun h o => by
      rcases o with - | i
      exacts [h.2, h.1 i]⟩
  have hE3 : StrictMono E := fun q r hqr => by
    rw [lt_iff_le_not_ge] at hqr ⊢
    rwa [hEle, hEle]
  have g1 : Continuous fun q : (ι₁ → ℝ) × ℝ => G (E q) := G1.comp hE1
  have g2 : ConcaveOn ℝ Set.univ fun q : (ι₁ → ℝ) × ℝ => G (E q) :=
    ⟨convex_univ, fun q _ r _ a b ha hb hab => by
      simp only [hE2]
      exact G2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have g3 : StrictMono fun q : (ι₁ → ℝ) × ℝ => G (E q) := G3.comp hE3
  have hJ : Convex ℝ (f '' X₂) :=
    (h₂.isPreconnected.image f f1.continuousOn).ordConnected.convex
  have g4 : StrictMono fun z : ι₁ ⊕ ι₂ → ℝ => G (E (firstGoods z, f (secondGoods z))) := by
    intro y x hxy
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    have h1 : (firstGoods y, f (secondGoods y)) ≤ (firstGoods x, f (secondGoods x)) :=
      ⟨fun i => hle (Sum.inl i), f3.monotone fun i => hle (Sum.inr i)⟩
    refine g3 (lt_of_le_of_ne h1 fun he => ?_)
    rw [Prod.mk.injEq] at he
    rcases i with i | i
    · exact hi.ne (congrFun he.1 i)
    · have : secondGoods y < secondGoods x :=
        Pi.lt_def.2 ⟨fun i => hle (Sum.inr i), i, hi⟩
      exact (f3 this).ne he.2
  refine ⟨f, fun x v => G (E (x, v)), f1, f2, f3, g1, g2, g3, g4, ⟨f1.continuousOn,
    f2.subset (Set.subset_univ _) h₂, g2.subset (Set.subset_univ _) (h₁.prod hJ),
    fun x _ v _ w _ hvw => g3 (Prod.mk_lt_mk_iff_right.2 hvw), ?_,
    fun x _ y _ hxy => g4 (gt_of_strongLT hxy), fun k y _ hp => ?_⟩⟩
  · exact (g1.comp (Continuous.prodMk (continuous_pi fun i => continuous_apply _)
      (f1.comp (continuous_pi fun i => continuous_apply _)))).continuousOn
  · have hk : E (firstGoods (D.x k), f (secondGoods (D.x k))) = M.x k := by
      funext o
      rcases o with - | i
      exacts [f4 k, rfl]
    have h1 := G6 k (E (firstGoods y, f (secondGoods y))) (Set.mem_univ _)
    have h2 := f6 k (secondGoods y) (Set.mem_univ _)
    have h3 : f ((secondData D).x k) = V k := f4 k
    have h4 : M.p k ⬝ᵥ (E (firstGoods y, f (secondGoods y)) - M.x k) =
        firstGoods (D.p k) ⬝ᵥ (firstGoods y - firstGoods (D.x k)) +
          (f (secondGoods y) - V k) / mu k := by
      simp only [M, macroData, E, dotProduct, Fintype.sum_option, Pi.sub_apply,
        Option.elim_none, Option.elim_some]
      ring
    rw [h3, smul_dotProduct, smul_eq_mul] at h2
    have h5 : (f (secondGoods y) - V k) / mu k ≤
        secondGoods (D.p k) ⬝ᵥ (secondGoods y - secondGoods (D.x k)) := by
      rw [div_le_iff₀' (h.sub_mult_pos k)]
      exact sub_le_iff_le_add'.2 h2
    rw [dotProduct_groups, dotProduct_groups (D.p k) (D.x k)] at hp
    rw [smul_dotProduct, smul_eq_mul, h4] at h1
    rw [dotProduct_sub] at h1 h5
    simp only [hk]
    refine h1.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (h.mult_pos k).le ?_))
    linarith

/-! ### (III) implies (I) -/

/-- The theorem of the alternative for one observation: multipliers `lam, th > 0` with
`dU ≤ lam a + th c` and `th c ≤ lam b` exist if no weights satisfy the opposite inequalities with
one of them strict. Weights with sum at most one are enough. -/
theorem separable_multipliers [Fintype κ] {dU a b c : κ → ℝ}
    (h : ∀ w w' : κ → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ w' j) → ∑ j, w j ≤ 1 → ∑ j, w' j ≤ 1 →
      0 ≤ ∑ j, w j * dU j → ∑ j, w j * a j + ∑ j, w' j * b j ≤ 0 →
      ∑ j, w j * c j ≤ ∑ j, w' j * c j →
      ∑ j, w j * dU j = 0 ∧ ∑ j, w j * a j + ∑ j, w' j * b j = 0 ∧
        ∑ j, w j * c j = ∑ j, w' j * c j) :
    ∃ lam th : ℝ, 0 < lam ∧ 0 < th ∧ (∀ j, dU j ≤ lam * a j + th * c j) ∧
      ∀ j, th * c j ≤ lam * b j := by
  have H := motzkin_strict_weak (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ))
    (Sum.elim (fun j => ![-dU j, a j, c j]) fun j => ![0, b j, -c j])
  obtain ⟨θ, h1, h2⟩ := H.2 (by
    rintro ⟨η, m, hη, hm, ⟨i, hi⟩, h0⟩
    have e : ∀ i : Fin 3, ∑ j, η j * (Pi.single j 1 : Fin 3 → ℝ) i = η i := fun i => by
      simp [Pi.single_apply]
    simp only [e, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h0
    have h00 := h0 0
    have h01 := h0 1
    have h02 := h0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_neg, mul_zero, Finset.sum_neg_distrib, Finset.sum_const_zero,
      add_zero] at h00 h01 h02
    have s1 : 0 ≤ ∑ j, m (Sum.inl j) := Finset.sum_nonneg fun j _ => hm _
    have s2 : 0 ≤ ∑ j, m (Sum.inr j) := Finset.sum_nonneg fun j _ => hm _
    set N := 1 + ∑ j, m (Sum.inl j) + ∑ j, m (Sum.inr j) with hN
    have hN0 : 0 < N := by linarith
    have hNi := inv_pos.2 hN0
    have e2 : ∀ (v d : κ → ℝ), ∑ j, N⁻¹ * v j * d j = N⁻¹ * ∑ j, v j * d j := fun v d => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have := h (fun j => N⁻¹ * m (Sum.inl j)) (fun j => N⁻¹ * m (Sum.inr j))
      (fun j => mul_nonneg hNi.le (hm _)) (fun j => mul_nonneg hNi.le (hm _))
      (by rw [← Finset.mul_sum, inv_mul_le_iff₀ hN0]; linarith)
      (by rw [← Finset.mul_sum, inv_mul_le_iff₀ hN0]; linarith)
      (by rw [e2]; exact mul_nonneg hNi.le (by linarith [hη 0]))
      (by
        rw [e2, e2, ← mul_add]
        exact mul_nonpos_of_nonneg_of_nonpos hNi.le (by linarith [hη 1]))
      (by rw [e2, e2]; exact mul_le_mul_of_nonneg_left (by linarith [hη 2]) hNi.le)
    rw [e2, e2, e2, e2, e2, ← mul_add] at this
    obtain ⟨t1, t2, t3⟩ := this
    have t1' := (mul_eq_zero.1 t1).resolve_left hNi.ne'
    have t2' := (mul_eq_zero.1 t2).resolve_left hNi.ne'
    have t3' := mul_left_cancel₀ hNi.ne' t3
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      linarith
    · simp only [Fin.mk_one] at hi
      linarith
    · simp only [Fin.reduceFinMk] at hi
      linarith)
  have p0 := h1 0
  have p1 := h1 1
  have p2 := h1 2
  simp only [single_dotProduct, one_mul] at p0 p1 p2
  have q1 := fun j => h2 (Sum.inl j)
  have q2 := fun j => h2 (Sum.inr j)
  simp only [Sum.elim_inl, Sum.elim_inr, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at q1 q2
  refine ⟨θ 1 / θ 0, θ 2 / θ 0, div_pos p1 p0, div_pos p2 p0, fun j => ?_, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ p0]
    linarith [q1 j]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right p0]
    linarith [q2 j]

/-- In a convex set, if a constant increase of all goods by `d` is possible, so is a smaller one. -/
theorem convex_add_const_mem {σ : Type*} {X : Set (σ → ℝ)} (hX : Convex ℝ X) {x : σ → ℝ}
    {d e : ℝ} (hx : x ∈ X) (he : 0 < e) (hed : e ≤ d) (hd : (x + fun _ => d) ∈ X) :
    (x + fun _ => e) ∈ X := by
  have hd0 := he.trans_le hed
  have := hX hx hd (sub_nonneg.2 ((div_le_one hd0).2 hed)) (div_pos he hd0).le
    (sub_add_cancel 1 (e / d))
  convert this using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype ι₁] [Fintype ι₂] in
/-- The product of two convex consumption spaces is a consumption space. -/
theorem isConsumptionSpace_productSpace (h₁ : IsConsumptionSpace X₁) (h₂ : IsConsumptionSpace X₂)
    (c₁ : Convex ℝ X₁) (c₂ : Convex ℝ X₂) : IsConsumptionSpace (productSpace X₁ X₂) := by
  refine ⟨fun x hx => ?_, fun x hx ε hε => ?_⟩
  · rintro (i | i)
    exacts [h₁.nonneg _ hx.1 i, h₂.nonneg _ hx.2 i]
  · obtain ⟨d, hd, hdε, hd'⟩ := h₁.add_mem _ hx.1 ε hε
    obtain ⟨e, he, -, he'⟩ := h₂.add_mem _ hx.2 ε hε
    have hm := lt_min hd he
    exact ⟨min d e, hm, (min_le_left _ _).trans_lt hdε,
      convex_add_const_mem c₁ hx.1 hm (min_le_left _ _) hd',
      convex_add_const_mem c₂ hx.2 hm (min_le_right _ _) he'⟩

/-- **(III) implies (I)**, for one base observation `k`: the multipliers. -/
theorem SeparableRationalizes.exists_multipliers [Finite κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) (k : κ) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ j, g (firstGoods (D.x j)) (f (secondGoods (D.x j))) ≤
        g (firstGoods (D.x k)) (f (secondGoods (D.x k))) +
          lam * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
          lam / mu * (f (secondGoods (D.x j)) - f (secondGoods (D.x k)))) ∧
      ∀ j, f (secondGoods (D.x j)) ≤ f (secondGoods (D.x k)) +
        mu * (secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k))) := by
  have := Fintype.ofFinite κ
  let q : κ → (ι₁ → ℝ) × ℝ := fun j => (firstGoods (D.x j), f (secondGoods (D.x j)))
  let u : (ι₁ ⊕ ι₂ → ℝ) → ℝ := fun z => g (firstGoods z) (f (secondGoods z))
  have hq : ∀ j, q j ∈ X₁ ×ˢ (f '' X₂) := fun j => ⟨(D.mem j).1, _, (D.mem j).2, rfl⟩
  obtain ⟨lam, th, hlam, hth, h1, h2⟩ := separable_multipliers
    (dU := fun j => u (D.x j) - u (D.x k))
    (a := fun j => firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k)))
    (b := fun j => secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k)))
    (c := fun j => f (secondGoods (D.x j)) - f (secondGoods (D.x k))) (by
      intro w w' hw hw' hs hs' hU hcost hV
      obtain ⟨m1, k1⟩ := concave_perturbation h.agg_concave (hq k) hq hw hs
      obtain ⟨m2, k2⟩ := concave_perturbation h.sub_concave (D.mem k).2
        (fun j => (D.mem j).2) hw' hs'
      set r := q k + ∑ j, w j • (q j - q k) with hr
      set y₂ := secondGoods (D.x k) + ∑ j, w' j • (secondGoods (D.x j) - secondGoods (D.x k))
      have hr2 : r.2 = f (secondGoods (D.x k)) +
          ∑ j, w j * (f (secondGoods (D.x j)) - f (secondGoods (D.x k))) := by
        rw [hr, Prod.snd_add, Prod.snd_sum]
        rfl
      have hr1 : r.1 = firstGoods (D.x k) +
          ∑ j, w j • (firstGoods (D.x j) - firstGoods (D.x k)) := by
        rw [hr, Prod.fst_add, Prod.fst_sum]
        rfl
      have hle : r.2 ≤ f y₂ := by
        rw [hr2]
        exact (add_le_add le_rfl hV).trans k2
      have hy : Sum.elim r.1 y₂ ∈ productSpace X₁ X₂ := ⟨m1.1, m2⟩
      have hfy : f y₂ ∈ f '' X₂ := ⟨_, m2, rfl⟩
      have hp : D.p k ⬝ᵥ Sum.elim r.1 y₂ = D.p k ⬝ᵥ D.x k +
          (∑ j, w j * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
            ∑ j, w' j * (secondGoods (D.p k) ⬝ᵥ
              (secondGoods (D.x j) - secondGoods (D.x k)))) := by
        rw [dotProduct_groups, dotProduct_groups (D.p k) (D.x k)]
        change firstGoods (D.p k) ⬝ᵥ r.1 + secondGoods (D.p k) ⬝ᵥ y₂ = _
        simp only [hr1, y₂, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        ring
      have hlow : u (D.x k) + ∑ j, w j * (u (D.x j) - u (D.x k)) ≤ g r.1 r.2 := k1
      have hmono : g r.1 r.2 ≤ g r.1 (f y₂) :=
        (h.agg_strictMono _ m1.1).monotoneOn m1.2 hfy hle
      have hopt : g r.1 (f y₂) ≤ u (D.x k) := h.rationalizes k _ hy (by linarith)
      refine ⟨by linarith, le_antisymm hcost (not_lt.1 fun hlt => ?_),
        le_antisymm hV (not_lt.1 fun hlt => ?_)⟩
      · obtain ⟨z, hz, hyz, hzp⟩ := exists_affordable_gt hX hy
          (show D.p k ⬝ᵥ Sum.elim r.1 y₂ < D.p k ⬝ᵥ D.x k by linarith)
        have h3 := h.monotonic z hz _ hy hyz
        have h4 : u z ≤ u (D.x k) := h.rationalizes k z hz hzp.le
        change g r.1 (f y₂) < u z at h3
        linarith
      · have h3 : g r.1 r.2 < g r.1 (f y₂) := h.agg_strictMono _ m1.1 m1.2 hfy (by linarith)
        linarith)
  refine ⟨lam, lam / th, hlam, div_pos hlam hth, fun j => ?_, fun j => ?_⟩
  · have := h1 j
    rw [div_div_cancel₀ hlam.ne']
    simp only [u] at this
    linarith
  · have := h2 j
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hth, mul_comm]
    exact this

/-- Finitely many numbers become positive after adding a constant. -/
theorem exists_shift_pos [Finite κ] (v : κ → ℝ) : ∃ c, ∀ k, 0 < v k + c := by
  obtain ⟨b, hb⟩ := (Set.finite_range v).bddBelow
  exact ⟨1 - b, fun k => by linarith [hb ⟨k, rfl⟩]⟩

/-- (III) implies (I) in Theorem 4.4. -/
theorem SeparableRationalizes.exists_numbers [Finite κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) :
    ∃ U V lam mu, SeparableNumbers D U V lam mu := by
  choose lam mu hlam hmu h1 h2 using fun k => h.exists_multipliers hX k
  obtain ⟨c, hc⟩ := exists_shift_pos fun k => g (firstGoods (D.x k)) (f (secondGoods (D.x k)))
  obtain ⟨e, he⟩ := exists_shift_pos fun k => f (secondGoods (D.x k))
  refine ⟨_, _, lam, mu, hc, he, hlam, hmu, fun k l => ?_, fun k l => ?_⟩
  · rw [add_sub_add_right_eq_sub]
    linarith [h1 l k]
  · linarith [h2 l k]

/-! ### Theorem 4.4 -/

/-- **Theorem 4.4, corrected** (Varian; Chambers-Echenique, p. 64). Let `X = X₁ × X₂` be the product
of two convex consumption spaces, with at least one good, and `D` a finite dataset with at least
one observation. The following are equivalent:
(I) there are strictly positive `U`, `V`, `lam`, `mu` satisfying (4.1) and (4.2);
(II) the data on the second group satisfy GARP, and (4.2) has a strictly positive solution
`(V, mu)` such that the data `((p₁ k, 1 / mu k), (x₁ k, V k))` satisfy GARP;
(III) `D` has a continuous and monotonic rationalization `u (x₁, x₂) = g x₁ (f x₂)`, separable in
`X₂`, with concave `f` and `g`, and so concave;
(III') there is such a `u` for which `f`, `g` and `u` are moreover continuous, concave and strictly
increasing on the whole space. -/
theorem theorem_4_4 [Finite κ] [Nonempty κ] [Nonempty (ι₁ ⊕ ι₂)] (h₁ : IsConsumptionSpace X₁)
    (h₂ : IsConsumptionSpace X₂) (c₁ : Convex ℝ X₁) (c₂ : Convex ℝ X₂)
    (D : Dataset κ (productSpace X₁ X₂)) :
    [∃ U V lam mu, SeparableNumbers D U V lam mu,
      (secondData D).GARP ∧ ∃ (V mu : κ → ℝ) (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k),
        (∀ k l, V k ≤ V l +
          mu l * (secondGoods (D.p l) ⬝ᵥ (secondGoods (D.x k) - secondGoods (D.x l)))) ∧
        (macroData D V mu hV hmu).GARP,
      ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), SeparableRationalizes f g D,
      ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), Continuous f ∧ ConcaveOn ℝ Set.univ f ∧
        StrictMono f ∧ Continuous (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        ConcaveOn ℝ Set.univ (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        StrictMono (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        StrictMono (fun z : ι₁ ⊕ ι₂ → ℝ => g (firstGoods z) (f (secondGoods z))) ∧
        SeparableRationalizes f g D].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨U, V, lam, mu, h⟩
    refine ⟨?_, V, mu, h.sub_pos, h.sub_mult_pos, h.ineq_4_2,
      (macroData_garp_iff D _ _).2 ⟨U, lam, h.value_pos, h.mult_pos, h.ineq_4_1⟩⟩
    rw [Dataset.garp_iff_matrixGARP]
    exact AfriatNumbers.matrixGARP ((afriatNumbers_excess_iff (secondData D) V mu).2
      ⟨h.sub_pos, h.sub_mult_pos, h.ineq_4_2⟩)
  tfae_have 2 → 1 := by
    rintro ⟨-, V, mu, hV, hmu, h, hG⟩
    obtain ⟨U, lam, h1, h2, h3⟩ := (macroData_garp_iff D hV hmu).1 hG
    exact ⟨U, V, lam, mu, h1, hV, h2, hmu, h3, h⟩
  tfae_have 1 → 4 := fun ⟨_, _, _, _, h⟩ => h.exists_utility c₁ c₂
  tfae_have 4 → 3 := fun ⟨f, g, _, _, _, _, _, _, _, h⟩ => ⟨f, g, h⟩
  tfae_have 3 → 1 := fun ⟨_, _, h⟩ =>
    h.exists_numbers (isConsumptionSpace_productSpace h₁ h₂ c₁ c₂)
  tfae_finish

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 4.4: the printed statement and examples

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (p. 64) and §4.3 (pp. 69-70).

* `theorem_4_4_printed_false`: with "separable in `X₁`", as printed, statement (III) of Theorem 4.4
  does not imply (I) or (II).
* `theorem_4_4_instance`: data that satisfy the statements of Theorem 4.4.
* `claim_4_3_quah`: data with a separable, continuous and strictly increasing rationalization, but
  without one with concave aggregator and concave subutility. The book reports from Quah (2013) that
  such data exist; the example here is a new one.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- Data for one good in the first group and two goods in the second, with bundles `(a, b, c)` and
prices `(q, r, s)`. -/
def separableExample {n : ℕ} (a b c q r s : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 < q k) (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k) :
    Dataset (Fin n) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) where
  x := fun k => Sum.elim (fun _ => a k) ![b k, c k]
  p := fun k => Sum.elim (fun _ => q k) ![r k, s k]
  mem := fun k => ⟨fun _ => ha k, Fin.forall_fin_two.2 ⟨hb k, hc k⟩⟩
  price_pos := by
    rintro k (i | i)
    · exact hq k
    · fin_cases i
      exacts [hr k, hs k]

theorem separableExample_ineq {n : ℕ} {a b c q r s : Fin n → ℝ} {ha hb hc hq hr hs}
    {U V lam mu : Fin n → ℝ}
    (h : SeparableNumbers (separableExample a b c q r s ha hb hc hq hr hs) U V lam mu)
    (k l : Fin n) :
    U k ≤ U l + lam l * (q l * (a k - a l)) + lam l / mu l * (V k - V l) ∧
      V k ≤ V l + mu l * (r l * (b k - b l) + s l * (c k - c l)) := by
  have h1 := h.ineq_4_1 k l
  have h2 := h.ineq_4_2 k l
  simp only [separableExample, firstGoods, secondGoods, dotProduct, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  exact ⟨h1, h2⟩

theorem separableExample_budget {n : ℕ} {a b c q r s : Fin n → ℝ} {ha hb hc hq hr hs}
    (k : Fin n) (y : Fin 1 ⊕ Fin 2 → ℝ) :
    (separableExample a b c q r s ha hb hc hq hr hs).p k ⬝ᵥ y =
      q k * y (Sum.inl 0) + (r k * y (Sum.inr 0) + s k * y (Sum.inr 1)) := by
  simp only [separableExample, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The data that refute the printed Theorem 4.4: `x = (0; 0, 1)` at prices `(1; 1, 2)` and
`x = (10; 1, 0)` at prices `(1; 2, 1)`. -/
def printedSeparableData :
    Dataset (Fin 2) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) :=
  separableExample ![0, 10] ![0, 1] ![1, 0] ![1, 1] ![1, 2] ![2, 1]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])

/-- **Theorem 4.4 is false as printed** (Chambers-Echenique, p. 64). With one good in the first
group every utility that is strictly increasing in it is separable in `X₁`. The data
`printedSeparableData` satisfy GARP, so they have a concave, continuous, strictly increasing
rationalization that is separable in `X₁`, and statement (III) as printed holds. But the data on the
second group violate GARP, and the inequalities (4.1), (4.2) have no solution: (I) and (II)
fail. -/
theorem theorem_4_4_printed_false :
    (∃ u : (Fin 1 ⊕ Fin 2 → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      UtilitySeparableInFirst {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x} u ∧
      printedSeparableData.UtilityRationalizes u) ∧
    ¬ (secondData printedSeparableData).GARP ∧
    ¬ ∃ U V lam mu, SeparableNumbers printedSeparableData U V lam mu := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, h5, -⟩ := afriatUtility_spec printedSeparableData (U := ![1, 13])
      (lam := ![2, 1]) (by simp [Fin.forall_fin_succ]) (by
        simp only [Fin.forall_fin_two, dotProduct_sub, printedSeparableData,
          separableExample_budget]
        simp only [separableExample, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num)
    refine ⟨_, h1, h2, h3, ⟨fun x => x 0, fun y x₂ => afriatUtility printedSeparableData _ _
      (Sum.elim (fun _ => y) x₂), fun x₂ _ y _ y' _ hy => h3 ?_, fun x _ x₂ _ => ?_⟩, h5⟩
    · refine Pi.lt_def.2 ⟨?_, Sum.inl 0, hy⟩
      rintro (i | i)
      exacts [hy.le, le_rfl]
    · congr 2
      funext i
      rw [Subsingleton.elim i 0]
  · refine h.warp 0 1 ?_ ?_ <;>
    · simp only [secondData, printedSeparableData, separableExample, secondGoods, dotProduct,
        Fin.sum_univ_two, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rintro ⟨U, V, lam, mu, h⟩
    have h1 := (separableExample_ineq h 0 1).2
    have h2 := (separableExample_ineq h 1 0).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have := h.sub_mult_pos 0
    have := h.sub_mult_pos 1
    linarith

/-- An instance of the statements of Theorem 4.4: the bundles `(1; 2, 1)` at prices `(1; 1, 2)` and
`(2; 1, 2)` at prices `(1; 2, 1)`. -/
theorem theorem_4_4_instance :
    ∃ D : Dataset (Fin 2) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}),
      D.x 0 ≠ D.x 1 ∧ (∃ U V lam mu, SeparableNumbers D U V lam mu) ∧
        ∃ f g, SeparableRationalizes f g D := by
  let D := separableExample ![1, 2] ![2, 1] ![1, 2] ![1, 1] ![1, 2] ![2, 1]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
  have h : ∃ U V lam mu, SeparableNumbers D U V lam mu := by
    refine ⟨![1, 2], 1, 1, 1, by simp [Fin.forall_fin_succ], fun _ => one_pos, fun _ => one_pos,
      fun _ => one_pos, ?_, ?_⟩ <;>
    · simp only [Fin.forall_fin_two, D, separableExample, firstGoods, secondGoods, dotProduct,
        Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply]
      norm_num
  refine ⟨D, fun he => ?_, h, ((theorem_4_4 (isConsumptionSpace_nonneg _)
    (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0) D).out 1 3).1 h⟩
  have := congrFun he (Sum.inl 0)
  simp [D, separableExample] at this

/-- Data for `claim_4_3_quah`: `(10; 0, 0)` at `(1; 3, 12)`, `(2; 0, 0)` at `(1; 3, 6)`,
`(0; 1, 0)` at `(1; 3, 12)` and `(0; 0, 1)` at `(1; 3, 12)`. -/
def quahData :
    Dataset (Fin 4) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) :=
  separableExample ![10, 2, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] ![1, 1, 1, 1] ![3, 3, 3, 3]
    ![12, 6, 12, 12]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])

/-- **Concavity does not come for free with separability** (Chambers-Echenique, pp. 64 and 69-70,
from Quah). The data `quahData` are rationalized by the continuous and strictly increasing utility
`a + f (b, c)`, `f (b, c) = 3 b + 12 c²`, which is separable in the second group, but by no utility
as in Theorem 4.4 (III), with concave aggregator and concave subutility. -/
theorem claim_4_3_quah :
    (∃ (f : (Fin 2 → ℝ) → ℝ) (g : (Fin 1 → ℝ) → ℝ → ℝ), Continuous f ∧
      StrictMonoOn f {x : Fin 2 → ℝ | 0 ≤ x} ∧
      Continuous (fun q : (Fin 1 → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun q : (Fin 1 → ℝ) × ℝ => g q.1 q.2) ∧
      quahData.UtilityRationalizes fun z => g (firstGoods z) (f (secondGoods z))) ∧
    ¬ ∃ f g, SeparableRationalizes f g quahData := by
  constructor
  · refine ⟨fun x => 3 * x 0 + 12 * x 1 ^ 2, fun x v => x 0 + v, by fun_prop, ?_, by fun_prop,
      ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
      have h0 := hle 0
      have h1 : x 1 ^ 2 ≤ y 1 ^ 2 := pow_le_pow_left₀ (hx 1) (hle 1) 2
      revert hi
      simp only
      fin_cases i <;> intro hi
      · have : x 0 < y 0 := hi
        linarith
      · have : x 1 ^ 2 < y 1 ^ 2 := pow_lt_pow_left₀ hi (hx 1) two_ne_zero
        linarith
    · intro q r hqr
      simp only
      rcases Prod.lt_iff.1 hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
        rw [Subsingleton.elim i 0] at hi
        linarith
      · linarith [h1 0]
    · intro k y hy hp
      have a0 : 0 ≤ y (Sum.inl 0) := hy.1 0
      have b0 : 0 ≤ y (Sum.inr 0) := hy.2 0
      have c0 : 0 ≤ y (Sum.inr 1) := hy.2 1
      rw [quahData, separableExample_budget, separableExample_budget] at hp
      revert hp
      simp only [quahData, separableExample, firstGoods, secondGoods, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> intro hp <;> nlinarith
  · rintro ⟨f, g, h⟩
    obtain ⟨U, V, lam, mu, h⟩ := h.exists_numbers (isConsumptionSpace_productSpace
      (isConsumptionSpace_nonneg _) (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0))
    have I := separableExample_ineq h
    have m : ∀ k, 0 < lam k / mu k := fun k => div_pos (h.mult_pos k) (h.sub_mult_pos k)
    have e : ∀ k, lam k = lam k / mu k * mu k := fun k =>
      (div_mul_cancel₀ _ (h.sub_mult_pos k).ne').symm
    have i1 := (I 0 1).2
    have i2 := (I 1 0).2
    have i3 := (I 2 0).2
    have i4 := (I 3 1).2
    have i5 := (I 0 3).2
    have i6 := (I 1 2).2
    have j1 := (I 3 0).1
    have j2 := (I 0 3).1
    have j3 := (I 2 1).1
    have j4 := (I 1 2).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at i1 i2 i3 i4 i5 i6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at j1 j2 j3 j4
    have s1 := mul_le_mul_of_nonneg_left i5 (m 3).le
    have s2 := mul_le_mul_of_nonneg_left i6 (m 2).le
    have p0 := h.sub_mult_pos 0
    have p1 := h.sub_mult_pos 1
    have q2 := mul_pos (m 2) (h.sub_mult_pos 2)
    have q3 := mul_pos (m 3) (h.sub_mult_pos 3)
    have k1 : 0 < lam 0 / mu 0 * (V 3 - V 0 - 10 * mu 0) := by
      linarith [e 0, e 3]
    have k2 : 0 < lam 1 / mu 1 * (V 2 - V 1 - 2 * mu 1) := by
      linarith [e 1, e 2]
    have k1' := (mul_pos_iff_of_pos_left (m 0)).1 k1
    have k2' := (mul_pos_iff_of_pos_left (m 1)).1 k2
    linarith

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rational demand functions at income one

Chambers and Echenique, *Revealed Preference Theory*, Section 4.2.4 (pp. 66-67): demand functions
`d(p, m)`, the two definitions of a rational demand function, the normalisation `m = 1`, and the
revealed preference characterisation of rational demand functions that the two theorems of the
section need.

A demand function at income one is a function `d : (ι → ℝ) → ι → ℝ`; only its values at strictly
positive prices matter. The book defines rational demand twice: on p. 66 through a locally
nonsatiated preference and on p. 67 through a monotonic one. The two definitions are equivalent
(`claim_4_2_4_rational_iff`), and both are equivalent to the strong axiom for `d`. With two goods
the weak axiom for `d` is enough (`gross_rational_iff_weakAxiom`). That follows from Theorem 3.4 by
turning the price of one observation a little, which makes a weak comparison strict.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

/-- The nonnegative bundles `ℝⁿ₊`. -/
abbrev Orthant (ι : Type*) : Set (ι → ℝ) := {x | 0 ≤ x}

variable {κ ι : Type*} [Fintype ι]

/-- The preference `R` on `ℝⁿ₊` generates the demand function `d` at income one (pp. 66-67): at all
strictly positive prices `d p` is the unique maximal element of the budget. -/
def GeneratesDemand (R : Orthant ι → Orthant ι → Prop) (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∃ y : Orthant ι, (y : ι → ℝ) = d p ∧ demand R p 1 = {y}

/-- A **rational demand function** at income one (p. 67): a monotonic preference generates it. -/
def RationalDemand (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∃ R : Orthant ι → Orthant ι → Prop, IsPreference R ∧ MonotonicPref R ∧ GeneratesDemand R d

/-- The preference `R` generates the demand function `d(p, m)` at all nonnegative incomes. -/
def GeneratesIncomeDemand (R : Orthant ι → Orthant ι → Prop) (d : (ι → ℝ) → ℝ → ι → ℝ) : Prop :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ m, 0 ≤ m →
    ∃ y : Orthant ι, (y : ι → ℝ) = d p m ∧ demand R p m = {y}

/-! ### The normalisation of income -/

/-- Demand depends only on the budget. -/
theorem gross_demand_smul (R : Orthant ι → Orthant ι → Prop) (p : ι → ℝ) (m : ℝ) {t : ℝ}
    (ht : 0 < t) : demand R (t • p) (t * m) = demand R p m := by
  ext x
  simp only [demand, smul_dotProduct, smul_eq_mul, Set.mem_ofPred_eq, mul_le_mul_iff_right₀ ht,
    mul_lt_mul_iff_right₀ ht]

/-- **Homogeneity** (Chambers-Echenique, p. 67): a demand function generated by a preference is
homogeneous of degree zero in prices and income. -/
theorem claim_4_2_4_homogeneous {R : Orthant ι → Orthant ι → Prop} {d : (ι → ℝ) → ℝ → ι → ℝ}
    (h : GeneratesIncomeDemand R d) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) {t : ℝ}
    (ht : 0 < t) : d (t • p) (t * m) = d p m := by
  obtain ⟨y, hy, h1⟩ := h p hp m hm
  obtain ⟨z, hz, h2⟩ := h (t • p) (fun i => mul_pos ht (hp i)) (t * m) (mul_nonneg ht.le hm)
  rw [gross_demand_smul R p m ht, h1, Set.singleton_eq_singleton_iff] at h2
  rw [← hy, ← hz, h2]

/-- At income zero only the zero bundle is affordable. -/
theorem gross_demand_zero (R : Orthant ι → Orthant ι → Prop) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    demand R p 0 = {⟨0, le_refl (0 : ι → ℝ)⟩} := by
  have key : ∀ y : Orthant ι, p ⬝ᵥ (y : ι → ℝ) ≤ 0 → y = ⟨0, le_refl (0 : ι → ℝ)⟩ := by
    intro y hy
    refine Subtype.ext ?_
    by_contra hne
    have h1 := strong_dot_lt hp (lt_of_le_of_ne y.2 (Ne.symm hne))
    rw [dotProduct_zero] at h1
    exact h1.not_ge hy
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, fun y hy => ?_⟩, fun y hy => key y hy.1⟩
  by_contra hle
  rw [key y (not_lt.1 hle)] at hy
  exact hy.2 hy.1

/-- **The normalisation `m = 1` loses no generality** (p. 67): a preference generates the demand
function `d` at income one iff it generates the demand function that is `d (p / m)` at positive
incomes and zero at income zero. -/
theorem claim_4_2_4_normalization (R : Orthant ι → Orthant ι → Prop) (d : (ι → ℝ) → ι → ℝ) :
    GeneratesDemand R d ↔
      GeneratesIncomeDemand R fun p m => if m = 0 then 0 else d (m⁻¹ • p) := by
  constructor
  · intro h p hp m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨_, by simp, gross_demand_zero R hp⟩
    · obtain ⟨y, hy, h1⟩ := h (m⁻¹ • p) fun i => mul_pos (inv_pos.2 hm) (hp i)
      refine ⟨y, by simp [hm.ne', hy], ?_⟩
      rw [← h1, ← gross_demand_smul R p m (inv_pos.2 hm), inv_mul_cancel₀ hm.ne']
  · intro h p hp
    obtain ⟨y, hy, h1⟩ := h p hp 1 zero_le_one
    exact ⟨y, by simpa using hy, h1⟩

/-! ### The axioms of revealed preference for a demand function -/

/-- The demand function spends the income on nonnegative bundles. -/
def ExhaustsIncome (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → 0 ≤ d p ∧ p ⬝ᵥ d p = 1

/-- The weak axiom for a demand function: two bundles that are affordable at the prices of each
other are equal. -/
def DemandWeakAxiom (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p q : ι → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → p ⬝ᵥ d q ≤ 1 → q ⬝ᵥ d p ≤ 1 → d p = d q

/-- All pairs of prices and demands, as a dataset. -/
def demandData (d : (ι → ℝ) → ι → ℝ) (h : ExhaustsIncome d) :
    Dataset {p : ι → ℝ // ∀ i, 0 < p i} (Orthant ι) where
  x p := d p
  p p := p
  mem p := (h p p.2).1
  price_pos p := p.2

/-- A strong rationalization of all demands generates the demand function. -/
theorem gross_generates {R : Orthant ι → Orthant ι → Prop} (hR : IsPreference R)
    {d : (ι → ℝ) → ι → ℝ} (h : ExhaustsIncome d)
    (hs : (demandData d h).StronglyRationalizes R) : GeneratesDemand R d := by
  intro p hp
  have h1 := (claim_3_2_demand_singleton (demandData d h) hR).1 hs ⟨p, hp⟩
  have h2 : p ⬝ᵥ d p = 1 := (h p hp).2
  refine ⟨⟨d p, (h p hp).1⟩, rfl, ?_⟩
  simp only [demandData, h2] at h1
  exact h1

/-- A demand function generated by a locally nonsatiated preference spends the income. -/
theorem gross_exhausts {R : Orthant ι → Orthant ι → Prop} (hl : LocallyNonsatiated R)
    {d : (ι → ℝ) → ι → ℝ} (h : GeneratesDemand R d) : ExhaustsIncome d := by
  intro p hp
  obtain ⟨y, hy, h1⟩ := h p hp
  have h2 : y ∈ demand R p 1 := by rw [h1]; rfl
  rw [← hy]
  exact ⟨y.2, claim_3_1_income_exhausted hl h2⟩

/-- A demand function generated by a locally nonsatiated preference satisfies the strong axiom. -/
theorem gross_sarp {R : Orthant ι → Orthant ι → Prop} (hR : IsPreference R)
    {d : (ι → ℝ) → ι → ℝ} (h : ExhaustsIncome d) (hg : GeneratesDemand R d) :
    (demandData d h).SARP := by
  refine Dataset.StronglyRationalizes.sarp hR ((claim_3_2_demand_singleton _ hR).2 ?_)
  rintro ⟨p, hp⟩
  obtain ⟨y, hy, h1⟩ := hg p hp
  have h2 : p ⬝ᵥ d p = 1 := (h p hp).2
  have h3 : y = ⟨d p, (h p hp).1⟩ := Subtype.ext hy
  simp only [demandData, h2]
  rw [← h3]
  exact h1

/-- The strong axiom for a demand function gives a strictly monotonic preference. -/
theorem gross_generates_of_sarp {d : (ι → ℝ) → ι → ℝ} (h : ExhaustsIncome d)
    (hs : (demandData d h).SARP) : ∃ R : Orthant ι → Orthant ι → Prop,
      IsPreference R ∧ StrictlyMonotonicPref R ∧ GeneratesDemand R d := by
  obtain ⟨R, hR, hm, h1⟩ := (remark_3_10 _).2 hs
  exact ⟨R, hR, hm, gross_generates hR h h1⟩

omit [Fintype ι] in
/-- The nonnegative orthant contains all bundles above its members. -/
theorem gross_isUpperSet : IsUpperSet (Orthant ι) := fun _ _ h hx => le_trans (α := ι → ℝ) hx h

/-- **The two definitions of rational demand agree** (Chambers-Echenique, pp. 66-67). For a demand
function the following are equivalent: a locally nonsatiated preference generates it; a monotonic
preference generates it; a strictly monotonic preference generates it; it spends the income and
satisfies the strong axiom. -/
theorem claim_4_2_4_rational_iff [Nonempty ι] (d : (ι → ℝ) → ι → ℝ) : List.TFAE
    [∃ R : Orthant ι → Orthant ι → Prop,
        IsPreference R ∧ LocallyNonsatiated R ∧ GeneratesDemand R d,
      RationalDemand d,
      ∃ R : Orthant ι → Orthant ι → Prop,
        IsPreference R ∧ StrictlyMonotonicPref R ∧ GeneratesDemand R d,
      ∃ h : ExhaustsIncome d, (demandData d h).SARP] := by
  tfae_have 1 → 4 := fun ⟨_, hR, hl, h⟩ => ⟨gross_exhausts hl h, gross_sarp hR _ h⟩
  tfae_have 4 → 3 := fun ⟨h, hs⟩ => gross_generates_of_sarp h hs
  tfae_have 3 → 2 := fun ⟨R, hR, hm, h⟩ => ⟨R, hR, hm.monotonicPref, h⟩
  tfae_have 2 → 1 := fun ⟨R, hR, hm, h⟩ =>
    ⟨R, hR, hm.locallyNonsatiated gross_isUpperSet, h⟩
  tfae_finish

/-- A rational demand function spends the income. -/
theorem RationalDemand.exhausts {d : (ι → ℝ) → ι → ℝ} (h : RationalDemand d) :
    ExhaustsIncome d := by
  obtain ⟨R, _, hm, hg⟩ := h
  exact gross_exhausts (hm.locallyNonsatiated gross_isUpperSet) hg

/-- A rational demand function satisfies the weak axiom. -/
theorem RationalDemand.weakAxiom {d : (ι → ℝ) → ι → ℝ} (h : RationalDemand d) :
    DemandWeakAxiom d := by
  have he := h.exhausts
  obtain ⟨R, hR, _, hg⟩ := h
  intro p q hp hq h1 h2
  by_contra hne
  refine gross_sarp hR he hg (d p) (d q)
    (ReflTransGen.single ⟨⟨p, hp⟩, rfl, ?_⟩) ⟨⟨⟨q, hq⟩, rfl, ?_⟩, Ne.symm hne⟩
  · exact h1.trans (he p hp).2.ge
  · exact h2.trans (he q hq).2.ge

/-! ### Two goods: the weak axiom gives the strong axiom -/

/-- With two goods the strict form of WARP (different bundles are not affordable at the prices of
each other) implies SARP. A cycle is made into a violation of WARP and GARP for a finite dataset
by turning the price of its last member slightly towards the first one. -/
theorem sarp_of_strictWarp_two_goods {X : Set (Fin 2 → ℝ)} (D : Dataset κ X)
    (hW : ∀ k l, D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k → D.x k ≠ D.x l →
      D.p l ⬝ᵥ D.x l < D.p l ⬝ᵥ D.x k) : D.SARP := by
  classical
  rw [Dataset.SARP, claim_1_3_acyclic_iff_no_cycle]
  rintro ⟨L, x, hL, hR, ⟨kL, hkL, hle⟩, hne⟩
  have hex : ∀ i : Fin L, ∃ k, x i = D.x k ∧
      (∀ _ : (i : ℕ) + 1 < L, D.p k ⬝ᵥ x (i + 1) ≤ D.p k ⬝ᵥ D.x k) ∧
      ((i : ℕ) = L - 1 → k = kL) := by
    intro i
    by_cases h : (i : ℕ) + 1 < L
    · obtain ⟨k, hk, h1⟩ := hR i h
      exact ⟨k, hk, fun _ => h1, fun h2 => by lia⟩
    · have hi : (i : ℕ) = L - 1 := by have := i.2; lia
      exact ⟨kL, hi ▸ hkL, fun h' => absurd h' h, fun _ => rfl⟩
  choose k hk hstep hlast using hex
  -- the direction in which the last price is turned
  let v : Fin 2 → ℝ := x (L - 1) - x 0
  have hv : 0 < v ⬝ᵥ v := by
    have h1 : v ≠ 0 := sub_ne_zero.2 hne
    have h2 : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact lt_of_le_of_ne h2 fun h => h1 (dotProduct_self_eq_zero.1 h.symm)
  have hlin : ∀ (z : Fin 2 → ℝ) (ε : ℝ), (D.p kL + ε • v) ⬝ᵥ z = D.p kL ⬝ᵥ z + ε * (v ⬝ᵥ z) :=
    fun z ε => by rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hev : ∀ a b : ℝ, 0 < a → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < a + ε * b := by
    intro a b ha
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using ha))
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 2, 0 < D.p kL i + ε * v i :=
    Filter.eventually_all.2 fun i => hev _ _ (D.price_pos kL i)
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : Fin L,
      D.p kL ⬝ᵥ D.x kL < D.p kL ⬝ᵥ x j →
        (D.p kL + ε • v) ⬝ᵥ D.x kL < (D.p kL + ε • v) ⬝ᵥ x j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h : D.p kL ⬝ᵥ D.x kL < D.p kL ⬝ᵥ x j
    · filter_upwards [hev (D.p kL ⬝ᵥ x j - D.p kL ⬝ᵥ D.x kL) (v ⬝ᵥ x j - v ⬝ᵥ D.x kL)
        (sub_pos.2 h)] with ε hε _
      rw [hlin, hlin]
      linarith
    · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, ⟨hpos, hkeep⟩, hε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  let D' : Dataset (Fin L) (Set.univ : Set (Fin 2 → ℝ)) :=
    { x := fun i => x i
      p := fun i => if (i : ℕ) = L - 1 then D.p kL + ε • v else D.p (k i)
      mem := fun _ => trivial
      price_pos := fun i j => by
        split_ifs
        · simpa using hpos j
        · exact D.price_pos _ _ }
  have hstrict : ∀ i j : Fin L, D.p (k i) ⬝ᵥ x i < D.p (k i) ⬝ᵥ x j →
      D'.p i ⬝ᵥ D'.x i < D'.p i ⬝ᵥ D'.x j := by
    intro i j h
    by_cases hi : (i : ℕ) = L - 1
    · have h3 := hk i
      rw [hlast i hi] at h h3
      simp only [D', hi, ↓reduceIte]
      rw [h3] at h
      rw [hi] at h3
      rw [h3]
      exact hkeep j h
    · simpa only [D', hi, ↓reduceIte] using h
  have hwarp : D'.WARP := by
    intro i j hij
    rw [not_lt]
    by_cases he : x i = x j
    · exact le_of_eq (congrArg (D'.p j ⬝ᵥ ·) he.symm)
    · refine (hstrict j i ?_).le
      have h3 : D.p (k i) ⬝ᵥ x j ≤ D.p (k i) ⬝ᵥ x i := not_lt.1 fun h => (hstrict i j h).not_ge hij
      rw [hk i, hk j] at h3 he ⊢
      exact hW _ _ h3 he
  refine (claim_1_3_acyclic_iff_no_cycle.1 (theorem_3_4 D' |>.2 hwarp)) ⟨L, x, hL, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨i, by lia⟩, rfl, ?_⟩
    have h3 : ¬ i = L - 1 := by lia
    have h4 := hstep ⟨i, by lia⟩ hi
    rw [← hk ⟨i, by lia⟩] at h4
    simpa only [D', h3, ↓reduceIte] using h4
  · refine ⟨⟨L - 1, by lia⟩, rfl, ?_⟩
    simp only [D', ↓reduceIte]
    rw [hlin, hlin, hkL]
    have h3 : v ⬝ᵥ v = v ⬝ᵥ D.x kL - v ⬝ᵥ x 0 := by rw [← hkL, ← dotProduct_sub]
    have h4 := mul_pos hε hv
    rw [h3] at h4
    linarith

/-- **With two goods the weak axiom characterises rational demand functions.** -/
theorem gross_rational_iff_weakAxiom (d : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    RationalDemand d ↔ ExhaustsIncome d ∧ DemandWeakAxiom d := by
  refine ⟨fun h => ⟨h.exhausts, h.weakAxiom⟩, fun ⟨h, hW⟩ => ?_⟩
  have key : RationalDemand d ↔ ∃ h : ExhaustsIncome d, (demandData d h).SARP :=
    (claim_4_2_4_rational_iff d).out 2 4
  refine key.2 ⟨h, sarp_of_strictWarp_two_goods _ ?_⟩
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h1 h2
  have h3 : p ⬝ᵥ d p = 1 := (h p hp).2
  have h4 : q ⬝ᵥ d q = 1 := (h q hq).2
  simp only [demandData] at h1 h2 ⊢
  rw [h3] at h1
  rw [h4]
  exact not_le.1 fun h5 => h2 (hW p q hp hq h1 h5)

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Gross complements

Chambers and Echenique, *Revealed Preference Theory*, Section 4.2.4 (pp. 66-68): gross complements
for two goods, the two necessary conditions of Figure 4.3, and Theorem 4.8 (Chambers, Echenique and
Shmaya, 2010), which the book states without proof.

The proof of sufficiency is our own. Write `s = p₁ x₁` for the expenditure on good 1. For two
observations `(p, x)`, `(q, y)` the two conditions of the theorem together say
(`gross_compat_of_conditions`)

  if `x₁ > y₁` and `x₂ < y₂` then `p₁ x₁ ≤ q₁ y₁`,

the relation `GrossCompat`. Given observations with this property and a new price `p`, an
observation `(q, y)` allows exactly the expenditures between the smallest and the largest of
`p₁ y₁`, `q₁ y₁` and `1 - p₂ y₂`. Two such intervals always meet, so all of them have a common
point: the data can be extended to the price `p`. Zorn's lemma extends them to all prices, and
`GrossCompat` for all prices gives gross complements and the weak axiom, hence a rational demand
function by `gross_rational_iff_weakAxiom`. Finiteness of the data is not needed.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- **Gross complements** (p. 66): demand at income one is weakly decreasing in the price vector. -/
def GrossComplements {ι : Type*} (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p q : ι → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → p ≤ q → d q ≤ d p

/-- Gross complements at one income and at all incomes are the same (pp. 66-67). -/
theorem claim_4_2_4_complements_income {ι : Type*} (d : (ι → ℝ) → ι → ℝ) :
    GrossComplements d ↔ ∀ m : ℝ, 0 ≤ m →
      GrossComplements fun p => if m = 0 then 0 else d (m⁻¹ • p) := by
  constructor
  · intro h m hm p q hp hq hpq
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · simp only [hm.ne', ↓reduceIte]
      exact h _ _ (fun i => mul_pos (inv_pos.2 hm) (hp i)) (fun i => mul_pos (inv_pos.2 hm) (hq i))
        (smul_le_smul_of_nonneg_left hpq (inv_pos.2 hm).le)
  · intro h
    simpa using h 1 zero_le_one

/-- The value of a bundle of two goods, with the goods in either order. -/
theorem gross_dot {i j : Fin 2} (h : i ≠ j) (p x : Fin 2 → ℝ) :
    p ⬝ᵥ x = p i * x i + p j * x j := by
  rw [dotProduct, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl | exact add_comm _ _

/-! ### Necessity: the arguments of Figure 4.3 -/

/-- **The first necessary condition** (Chambers-Echenique, p. 67, Figure 4.3(a)-(b)): the
coordinatewise maximum of two demands is affordable in the larger budget of the prices `p ⊓ q`, and
in every budget larger than both. -/
theorem claim_4_2_4_larger_budget {ι : Type*} [Fintype ι] {d : (ι → ℝ) → ι → ℝ}
    (he : ExhaustsIncome d) (hc : GrossComplements d) {p q r : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i) (hrp : r ≤ p) (hrq : r ≤ q) :
    r ⬝ᵥ (d p ⊔ d q) ≤ 1 :=
  (strong_dot_le hr (sup_le (hc r p hr hp hrp) (hc r q hr hq hrq))).trans (he r hr).2.le

/-- **The second necessary condition** (Chambers-Echenique, p. 67, Figure 4.3(c)-(d)): if the bundle
at `q` is affordable at `p` and good `i` is dearer at `p`, then no less of the other good is bought
at `p`. Otherwise demand at the dotted prices `r` (the price `q i` of good `i`, and the bundle
`d p` on the budget line) would be larger than `d q` and violate the weak axiom with `d p`. -/
theorem claim_4_2_4_no_opposite_changes {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hW : DemandWeakAxiom d) (hc : GrossComplements d) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {i j : Fin 2} (hij : i ≠ j) (h1 : p ⬝ᵥ d q ≤ 1) (h2 : q i < p i) :
    d q j ≤ d p j := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hx0, hx⟩ := he p hp
  obtain ⟨hy0, hy⟩ := he q hq
  rw [gross_dot hij] at h1 hx hy
  have hxi : 0 ≤ d p i := hx0 i
  have hxj : 0 ≤ d p j := hx0 j
  rcases le_or_gt (q j) (p j) with h3 | h3
  · have hle : q ≤ p := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      exacts [h2.le, h3]
    have h4 : d p i ≤ d q i := hc q p hq hp hle i
    have h5 := mul_lt_mul_of_pos_left hlt (hp j)
    have h6 := mul_le_mul_of_nonneg_left h4 (hp i).le
    linarith
  · have h4 : 1 < q ⬝ᵥ d p := by
      by_contra h
      have := hW p q hp hq (by rw [gross_dot hij]; exact h1) (not_lt.1 h)
      exact hlt.ne (congrFun this j)
    rw [gross_dot hij] at h4
    have hqx : q i * d p i ≤ p i * d p i := mul_le_mul_of_nonneg_right h2.le hxi
    have hxj' : 0 < d p j := by
      refine lt_of_le_of_ne hxj fun h => ?_
      rw [← h] at hx h4
      linarith
    have hsmall : q i * d p i < 1 := by
      have := mul_pos (hp j) hxj'
      linarith
    let r : Fin 2 → ℝ := fun n => if n = i then q i else (1 - q i * d p i) / d p j
    have hri : r i = q i := by simp [r]
    have hrj : r j = (1 - q i * d p i) / d p j := by simp [r, hij.symm]
    have hrj' : r j * d p j = 1 - q i * d p i := by rw [hrj]; field_simp
    have hr : ∀ n, 0 < r n := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      · rw [hri]; exact hq _
      · rw [hrj]; exact div_pos (by linarith) hxj'
    have hrq : r ≤ q := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      · exact hri.le
      · refine le_of_mul_le_mul_right ?_ hxj'
        linarith
    have h5 : d q j ≤ d r j := hc r q hr hq hrq j
    have h6 : r ⬝ᵥ d p ≤ 1 := by rw [gross_dot hij, hri]; linarith
    have hz := (he r hr).2
    rw [gross_dot hij, hri] at hz
    have hpr : p j ≤ r j := le_of_mul_le_mul_right (by linarith) hxj'
    have h7 : r j * (d r j - d p j) = q i * (d p i - d r i) := by linarith
    have h8 : 0 < d r j - d p j := by linarith
    have h9 : 0 < d p i - d r i := by
      by_contra h
      have e1 := mul_nonpos_of_nonneg_of_nonpos (hq i).le (not_lt.1 h)
      have e2 := mul_pos (hr j) h8
      linarith
    have h10 := mul_le_mul_of_nonneg_right hpr h8.le
    have h11 := mul_le_mul_of_nonneg_right h2.le h9.le
    have h12 : p ⬝ᵥ d r ≤ 1 := by
      rw [gross_dot hij]
      linarith
    have h13 := hW p r hp hr h12 h6
    rw [h13] at hlt
    exact hlt.not_ge h5

/-! ### The two conditions on data -/

variable {κ : Type*}

/-- The first condition of Theorem 4.8 (p. 68). -/
def GrossConditionOne (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, (D.p k ⊓ D.p l) ⬝ᵥ (D.x k ⊔ D.x l) ≤ 1

/-- The second condition of Theorem 4.8 (p. 68). -/
def GrossConditionTwo (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, ∀ i j : Fin 2, i ≠ j → D.p k ⬝ᵥ D.x l ≤ 1 → D.p l i < D.p k i → D.x l j ≤ D.x k j

/-- **The second condition strengthens WARP** (Chambers-Echenique, p. 67), for data with incomes
equal to one. -/
theorem claim_4_2_4_strengthens_warp (D : Dataset κ (Orthant (Fin 2)))
    (h1 : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h : GrossConditionTwo D) : D.WARP := by
  intro k l hkl hlk
  rw [h1] at hkl hlk
  have hx := h1 k
  have hy := h1 l
  have hx0 : ∀ i, 0 ≤ D.x k i := D.mem k
  have hy0 : ∀ i, 0 ≤ D.x l i := D.mem l
  obtain ⟨i, hi⟩ : ∃ i, D.p l i < D.p k i := by
    by_contra hc
    push Not at hc
    have : D.p k ⬝ᵥ D.x k ≤ D.p l ⬝ᵥ D.x k :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (hx0 i)
    linarith
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    fin_cases i
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  have h2 := h k l i j hij hkl hi
  rw [gross_dot hij] at hkl hlk hx hy
  rcases le_or_gt (D.p l j) (D.p k j) with h3 | h3
  · have e1 := mul_le_mul_of_nonneg_right h3 (hy0 j)
    have e2 := mul_le_mul_of_nonneg_right hi.le (hy0 i)
    have e3 : (D.p k i - D.p l i) * D.x l i = 0 := by nlinarith
    have e4 : D.x l i = 0 := (mul_eq_zero.1 e3).resolve_left (sub_pos.2 hi).ne'
    rw [e4] at hy
    have e5 := mul_le_mul_of_nonneg_left h2 (D.price_pos l j).le
    have e6 := mul_nonneg (D.price_pos l i).le (hx0 i)
    linarith
  · have h4 := h l k j i hij.symm (by rw [gross_dot hij]; exact hlk.le) h3
    have e1 := mul_le_mul_of_nonneg_right h3.le (sub_nonneg.2 h2)
    have e2 := mul_le_mul_of_nonneg_right hi.le (sub_nonneg.2 h4)
    linarith

/-- Compatibility of the observation `(a.1, a.2)` of prices and bundle with `(b.1, b.2)`: whenever
`a` has more of good 1 and less of good 2, it spends no more on good 1. -/
def GrossCompat (a b : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  b.2 0 < a.2 0 → a.2 1 < b.2 1 → a.1 0 * a.2 0 ≤ b.1 0 * b.2 0

/-- An observation with strictly positive prices, a nonnegative bundle and income one. -/
def GrossObservation (a : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  (∀ i, 0 < a.1 i) ∧ 0 ≤ a.2 ∧ a.1 0 * a.2 0 + a.1 1 * a.2 1 = 1

/-- The two conditions of Theorem 4.8 give compatibility. -/
theorem gross_compat_of_conditions {D : Dataset κ (Orthant (Fin 2))}
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h1 : GrossConditionOne D) (h2 : GrossConditionTwo D) (k l : κ) :
    GrossCompat (D.p k, D.x k) (D.p l, D.x l) := by
  intro hx0 hx1
  simp only at hx0 hx1 ⊢
  by_contra hs
  rw [not_le] at hs
  have hk := h k
  have hl := h l
  have c1 := h1 k l
  have c2 := h2 k l 0 1 (by decide)
  have c3 := h2 l k 1 0 (by decide)
  have p0 := D.price_pos k 0
  have p1 := D.price_pos k 1
  have q0 := D.price_pos l 0
  have q1 := D.price_pos l 1
  simp only [dotProduct, Fin.sum_univ_two, Pi.inf_apply, Pi.sup_apply] at hk hl c1 c2 c3
  rw [sup_eq_left.2 hx0.le, sup_eq_right.2 hx1.le] at c1
  have e1 := mul_lt_mul_of_pos_left hx1 p1
  have e0 := mul_lt_mul_of_pos_left hx0 q0
  rcases le_or_gt (D.p k 0) (D.p l 0) with a | a <;>
    rcases le_or_gt (D.p k 1) (D.p l 1) with b | b
  · rw [inf_eq_left.2 a, inf_eq_left.2 b] at c1
    linarith
  · rw [inf_eq_left.2 a, inf_eq_right.2 b.le] at c1
    linarith
  · rcases b.eq_or_lt with b | b
    · rw [inf_eq_right.2 a.le, ← b, inf_idem] at c1
      rw [← b] at hl
      linarith
    · have f1 := not_le.1 fun hc => (c2 hc a).not_gt hx1
      have f2 := not_le.1 fun hc => (c3 hc b).not_gt hx0
      have g1 := mul_lt_mul_of_pos_right b (sub_pos.2 hx1)
      have g2 := mul_lt_mul_of_pos_right a (sub_pos.2 hx0)
      linarith
  · rw [inf_eq_right.2 a.le, inf_eq_right.2 b.le] at c1
    linarith

/-! ### Extension to all prices -/

/-- **One more price.** A set of pairwise compatible observations can be extended to any price. -/
theorem gross_extend {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (hS : ∀ a ∈ S, GrossObservation a)
    (hc : ∀ a ∈ S, ∀ b ∈ S, GrossCompat a b) {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ x : Fin 2 → ℝ, GrossObservation (p, x) ∧
      ∀ a ∈ S, GrossCompat (p, x) a ∧ GrossCompat a (p, x) := by
  let lo : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun a => min (min (p 0 * a.2 0) (a.1 0 * a.2 0)) (1 - p 1 * a.2 1)
  let hi : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun a => max (max (p 0 * a.2 0) (a.1 0 * a.2 0)) (1 - p 1 * a.2 1)
  have hlohi : ∀ a ∈ S, ∀ b ∈ S, lo a ≤ hi b := by
    intro a ha b hb
    by_contra hlt
    simp only [lo, hi, not_le, max_lt_iff, lt_min_iff] at hlt
    obtain ⟨⟨⟨⟨a1, -⟩, -⟩, ⟨-, a2⟩, -⟩, ⟨-, -⟩, a3⟩ := hlt
    exact (hc a ha b hb (lt_of_mul_lt_mul_left a1 (hp 0).le)
      (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)).not_gt a2
  have hsh : ∀ a ∈ S, 0 ≤ a.1 0 * a.2 0 ∧ a.1 0 * a.2 0 ≤ 1 := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hS a ha
    have : 0 ≤ a.1 1 * a.2 1 := mul_nonneg (h1 1).le (h2 1)
    exact ⟨mul_nonneg (h1 0).le (h2 0), by linarith⟩
  let T : Set ℝ := insert 0 (lo '' S)
  have hT1 : ∀ t ∈ T, t ≤ 1 := by
    rintro t (rfl | ⟨a, ha, rfl⟩)
    · exact zero_le_one
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hsh a ha).2
  have hT0 : T.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hbdd : BddAbove T := ⟨1, hT1⟩
  have hs0 : 0 ≤ sSup T := le_csSup hbdd (Set.mem_insert _ _)
  have hs1 : sSup T ≤ 1 := csSup_le hT0 hT1
  have hslo : ∀ a ∈ S, lo a ≤ sSup T := fun a ha =>
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  have hshi : ∀ b ∈ S, sSup T ≤ hi b := by
    intro b hb
    refine csSup_le hT0 ?_
    rintro t (rfl | ⟨a, ha, rfl⟩)
    · exact (hsh b hb).1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact hlohi a ha b hb
  generalize sSup T = s at hs0 hs1 hslo hshi
  have hx0 : p 0 * (s / p 0) = s := by field_simp [(hp 0).ne']
  have hx1 : p 1 * ((1 - s) / p 1) = 1 - s := by field_simp [(hp 1).ne']
  refine ⟨![s / p 0, (1 - s) / p 1], ⟨hp, ?_, ?_⟩, fun a ha => ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact div_nonneg hs0 (hp 0).le
    · exact div_nonneg (sub_nonneg.2 hs1) (hp 1).le
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1]
    ring
  · intro h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0] at h0 h1 ⊢
    have h0 := mul_lt_mul_of_pos_left h0 (hp 0)
    have h1 := mul_lt_mul_of_pos_left h1 (hp 1)
    rw [hx0] at h0
    rw [hx1] at h1
    have := hshi a ha
    simp only [hi, le_max_iff] at this
    rcases this with (h | h) | h
    · exact absurd h h0.not_ge
    · exact h
    · linarith
  · intro h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0] at h0 h1 ⊢
    have h0 := mul_lt_mul_of_pos_left h0 (hp 0)
    have h1 := mul_lt_mul_of_pos_left h1 (hp 1)
    rw [hx0] at h0
    rw [hx1] at h1
    have := hslo a ha
    simp only [lo, min_le_iff] at this
    rcases this with (h | h) | h
    · exact absurd h h0.not_ge
    · exact h
    · linarith

/-- Compatible observations at the same prices have the same bundle. -/
theorem gross_compat_unique {p x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (p, y)) (h1 : GrossCompat (p, x) (p, y))
    (h2 : GrossCompat (p, y) (p, x)) : x = y := by
  obtain ⟨hp, -, hx⟩ := hx
  obtain ⟨-, -, hy⟩ := hy
  simp only [GrossCompat] at *
  have h0 : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with h | h | h
    · have e := mul_lt_mul_of_pos_left h (hp 0)
      exact absurd (h2 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)) e.not_ge
    · exact h
    · have e := mul_lt_mul_of_pos_left h (hp 0)
      exact absurd (h1 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)) e.not_ge
  rw [h0] at hx
  have h3 : x 1 = y 1 := mul_left_cancel₀ (hp 1).ne' (by linarith)
  funext i
  fin_cases i
  exacts [h0, h3]

/-- Compatible observations extend to a demand function with pairwise compatible values. -/
theorem gross_exists_demand {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hS : ∀ a ∈ S, GrossObservation a) (hc : ∀ a ∈ S, ∀ b ∈ S, GrossCompat a b) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, (∀ p, (∀ i, 0 < p i) → GrossObservation (p, d p)) ∧
      (∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → GrossCompat (p, d p) (q, d q)) ∧
      ∀ a ∈ S, d a.1 = a.2 := by
  classical
  obtain ⟨M, hSM, hM⟩ := zorn_subset_nonempty
    {T : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) |
      (∀ a ∈ T, GrossObservation a) ∧ ∀ a ∈ T, ∀ b ∈ T, GrossCompat a b}
    (by
      intro C hC hchain _
      refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun T hT => Set.subset_sUnion_of_mem hT⟩
      · rintro a ⟨T, hT, ha⟩
        exact (hC hT).1 a ha
      · rintro a ⟨T, hT, ha⟩ b ⟨U, hU, hb⟩
        rcases hchain.total hT hU with h | h
        · exact (hC hU).2 a (h ha) b hb
        · exact (hC hT).2 a ha b (h hb))
    S ⟨hS, hc⟩
  obtain ⟨hM1, hM2⟩ := hM.prop
  have hall : ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → ∃ x, (p, x) ∈ M := by
    intro p hp
    obtain ⟨x, hx, hxc⟩ := gross_extend hM1 hM2 hp
    refine ⟨x, ?_⟩
    have h1 : insert (p, x) M ⊆ M := by
      refine hM.le_of_ge ⟨?_, ?_⟩ (Set.subset_insert _ _)
      · rintro a (rfl | ha)
        exacts [hx, hM1 a ha]
      · rintro a (rfl | ha) b (rfl | hb)
        · exact fun h => absurd h (lt_irrefl _)
        · exact (hxc b hb).1
        · exact (hxc a ha).2
        · exact hM2 a ha b hb
    exact h1 (Set.mem_insert _ _)
  choose! d hd using hall
  refine ⟨d, fun p hp => hM1 _ (hd p hp), fun p q hp hq => hM2 _ (hd p hp) _ (hd q hq), ?_⟩
  rintro ⟨p, x⟩ ha
  have h1 := hS _ ha
  exact gross_compat_unique (hM1 _ (hd p h1.1)) h1 (hM2 _ (hd p h1.1) _ (hSM ha))
    (hM2 _ (hSM ha) _ (hd p h1.1))

/-- Compatibility gives monotonicity in prices. -/
theorem gross_compat_mono {p q x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (q, y)) (h1 : GrossCompat (p, x) (q, y))
    (h2 : GrossCompat (q, y) (p, x)) (hpq : p ≤ q) : y ≤ x := by
  obtain ⟨hp, hx0, hx⟩ := hx
  obtain ⟨hq, hy0, hy⟩ := hy
  simp only [GrossCompat] at *
  have e0 := mul_le_mul_of_nonneg_right (hpq 0) (hy0 0)
  have e1 := mul_le_mul_of_nonneg_right (hpq 1) (hy0 1)
  simp only at e0 e1
  have a0 : y 0 ≤ x 0 := by
    by_contra h
    rw [not_le] at h
    have e := mul_lt_mul_of_pos_left h (hp 0)
    have := h2 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)
    linarith
  have a1 : y 1 ≤ x 1 := by
    by_contra h
    rw [not_le] at h
    have e := mul_lt_mul_of_pos_left h (hp 1)
    have := h1 (lt_of_mul_lt_mul_left (by linarith) (hp 0).le) h
    linarith
  intro i
  fin_cases i
  exacts [a0, a1]

/-- Compatibility gives one half of the weak axiom: if both bundles are affordable at both prices,
the first does not have more of good 1. -/
theorem gross_compat_weak {p q x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (q, y)) (h1 : GrossCompat (p, x) (q, y))
    (a1 : p 0 * y 0 + p 1 * y 1 ≤ 1) (a2 : q 0 * x 0 + q 1 * x 1 ≤ 1) : x 0 ≤ y 0 := by
  obtain ⟨hp, hx0, hx⟩ := hx
  obtain ⟨hq, hy0, hy⟩ := hy
  simp only [GrossCompat] at *
  have b1 : 0 ≤ x 1 := hx0 1
  by_contra h
  rw [not_le] at h
  have e0 := mul_lt_mul_of_pos_left h (hq 0)
  have h3 : x 1 < y 1 := lt_of_mul_lt_mul_left (by linarith) (hq 1).le
  have h4 := h1 h h3
  have c0 : p 0 < q 0 := by
    by_contra hc
    have hpos : 0 ≤ x 0 := hx0 0
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpos
    linarith
  have c1 : q 1 < p 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) b1
    have := mul_lt_mul_of_pos_left h3 (hq 1)
    linarith
  have f0 := mul_lt_mul_of_pos_right c0 (sub_pos.2 h)
  have f1 := mul_lt_mul_of_pos_right c1 (sub_pos.2 h3)
  linarith

/-- Compatibility at all prices gives a rational demand function with gross complements. -/
theorem gross_rational_of_compat {d : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h1 : ∀ p, (∀ i, 0 < p i) → GrossObservation (p, d p))
    (h2 : ∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → GrossCompat (p, d p) (q, d q)) :
    RationalDemand d ∧ GrossComplements d := by
  refine ⟨(gross_rational_iff_weakAxiom d).2 ⟨fun p hp => ⟨(h1 p hp).2.1, ?_⟩, ?_⟩, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two]
    exact (h1 p hp).2.2
  · intro p q hp hq a1 a2
    rw [dotProduct, Fin.sum_univ_two] at a1 a2
    have hx := h1 p hp
    have hy := h1 q hq
    have h0 : d p 0 = d q 0 := le_antisymm (gross_compat_weak hx hy (h2 p q hp hq) a1 a2)
      (gross_compat_weak hy hx (h2 q p hq hp) a2 a1)
    have ex := hx.2.2
    have ey := hy.2.2
    simp only at ex ey
    have h3 : d p 1 = d q 1 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ (hq 1)) (le_of_mul_le_mul_left ?_ (hp 1))
      · rw [h0] at a2
        linarith
      · rw [← h0] at a1
        linarith
    funext i
    fin_cases i
    exacts [h0, h3]
  · exact fun p q hp hq hpq =>
      gross_compat_mono (h1 p hp) (h1 q hq) (h2 p q hp hq) (h2 q p hq hp) hpq

/-- Sufficiency in Theorem 4.8, for any set of observations. -/
theorem theorem_4_8_sufficiency (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h1 : GrossConditionOne D) (h2 : GrossConditionTwo D) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨d, hd1, hd2, hd3⟩ := gross_exists_demand (S := Set.range fun k => (D.p k, D.x k))
    (by
      rintro _ ⟨k, rfl⟩
      refine ⟨D.price_pos k, D.mem k, ?_⟩
      have := h k
      rwa [dotProduct, Fin.sum_univ_two] at this)
    (by
      rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
      exact gross_compat_of_conditions h h1 h2 k l)
  obtain ⟨a, b⟩ := gross_rational_of_compat hd1 hd2
  exact ⟨d, a, b, fun k => hd3 _ ⟨k, rfl⟩⟩

/-- Necessity in Theorem 4.8. -/
theorem theorem_4_8_necessity (D : Dataset κ (Orthant (Fin 2)))
    {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (hr : RationalDemand d) (hc : GrossComplements d)
    (hd : ∀ k, d (D.p k) = D.x k) : GrossConditionOne D ∧ GrossConditionTwo D := by
  constructor
  · intro k l
    rw [← hd k, ← hd l]
    exact claim_4_2_4_larger_budget hr.exhausts hc (D.price_pos k) (D.price_pos l)
      (fun i => lt_min (D.price_pos k i) (D.price_pos l i)) inf_le_left inf_le_right
  · intro k l i j hij h1 h2
    rw [← hd l] at h1 ⊢
    rw [← hd k]
    exact claim_4_2_4_no_opposite_changes hr.exhausts hr.weakAxiom hc (D.price_pos k)
      (D.price_pos l) hij h1 h2

/-- **Theorem 4.8** (Chambers-Echenique, p. 68; Chambers, Echenique and Shmaya). For two goods and
observations with incomes equal to one there is a rational demand function with gross complements
that contains the data iff for all `k`, `l`: `(p^k ⊓ p^l) · (x^k ⊔ x^l) ≤ 1`; and for `i ≠ j`, if
`p^k · x^l ≤ 1` and `p^k_i > p^l_i`, then `x^k_j ≥ x^l_j`. The number of observations is
arbitrary. -/
theorem theorem_4_8 (D : Dataset κ (Orthant (Fin 2))) (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (D.p k) = D.x k) ↔
    ∀ k l, (D.p k ⊓ D.p l) ⬝ᵥ (D.x k ⊔ D.x l) ≤ 1 ∧
      ∀ i j : Fin 2, i ≠ j → D.p k ⬝ᵥ D.x l ≤ 1 → D.p l i < D.p k i → D.x l j ≤ D.x k j := by
  constructor
  · rintro ⟨d, hr, hc, hd⟩ k l
    obtain ⟨h1, h2⟩ := theorem_4_8_necessity D hr hc hd
    exact ⟨h1 k l, h2 k l⟩
  · intro hh
    exact theorem_4_8_sufficiency D h (fun k l => (hh k l).1) fun k l => (hh k l).2

/-! ### The examples of Figure 4.3 -/

/-- Two observations of two goods with given strictly positive prices and nonnegative bundles. -/
def grossPair (p q x y : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Dataset Bool (Orthant (Fin 2)) where
  x b := if b then y else x
  p b := if b then q else p
  mem b := by cases b <;> simp [hx, hy]
  price_pos b i := by cases b <;> simp [hp i, hq i]

/-- Data that satisfy the strong axiom extend to a rational demand function (used on p. 68): finite
data with incomes equal to one, any number of goods. -/
theorem claim_4_2_4_extension {ι : Type*} [Fintype ι] [Finite κ] [Nonempty κ] [Nonempty ι]
    (D : Dataset κ (Orthant ι)) (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (hs : D.SARP) :
    ∃ d : (ι → ℝ) → ι → ℝ, RationalDemand d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := theorem_3_12_whole_space D hs
  have hbest : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∃ x : ι → ℝ, 0 ≤ x ∧ p ⬝ᵥ x ≤ 1 ∧
      ∀ y : ι → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ 1 → u y ≤ u x := by
    intro p hp
    have hclosed : IsClosed {x : ι → ℝ | 0 ≤ x ∧ p ⬝ᵥ x ≤ 1} :=
      (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const)
    have hsub : {x : ι → ℝ | 0 ≤ x ∧ p ⬝ᵥ x ≤ 1} ⊆ Set.Icc 0 fun i => 1 / p i := by
      rintro x ⟨hx, hx1⟩
      refine ⟨hx, fun i => (le_div_iff₀ (hp i)).2 ?_⟩
      have : p i * x i ≤ p ⬝ᵥ x := Finset.single_le_sum (f := fun i => p i * x i)
        (fun j _ => mul_nonneg (hp j).le (hx j)) (Finset.mem_univ i)
      linarith [mul_comm (p i) (x i)]
    obtain ⟨x, ⟨hx, hx1⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isMaxOn
      ⟨0, le_rfl, by simp⟩ hu1.continuousOn
    exact ⟨x, hx, hx1, fun y hy hy1 => hmax ⟨hy, hy1⟩⟩
  choose! d hd0 hd1 hd2 using hbest
  have huniq : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ y : ι → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ 1 → u (d p) ≤ u y →
      y = d p := by
    intro p hp y hy hy1 hle
    by_contra hne
    have h1 := hu2.2 (Set.mem_univ y) (Set.mem_univ (d p)) hne one_half_pos one_half_pos
      (add_halves 1)
    have h2 := hd2 p hp ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • d p)
      (add_nonneg (smul_nonneg one_half_pos.le hy) (smul_nonneg one_half_pos.le (hd0 p hp)))
      (by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        linarith [hd1 p hp])
    simp only [smul_eq_mul] at h1
    linarith
  refine ⟨d, ⟨fun x y => u y ≤ u x, represents_self (fun x : Orthant ι => u x) |>.isPreference,
    fun x y hxy => ?_, fun p hp => ⟨⟨d p, hd0 p hp⟩, rfl, ?_⟩⟩, fun k => ?_⟩
  · have := hu3 (lt_of_strongLT hxy)
    exact ⟨this.le, this.not_ge⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hd1 p hp, fun y hy => ?_⟩, fun y hy => ?_⟩
    · by_contra hle
      exact hy.2 (hd2 p hp y y.2 (not_lt.1 hle))
    · refine Subtype.ext (huniq p hp y y.2 hy.1 ?_)
      by_contra hlt
      exact (hy.2 ⟨d p, hd0 p hp⟩ ⟨(not_le.1 hlt).le, hlt⟩).not_ge (hd1 p hp)
  · symm
    refine huniq _ (D.price_pos k) _ (D.mem k) (h k).le ?_
    by_cases he : d (D.p k) = D.x k
    · rw [he]
    · exact (hu4 k _ (by rw [h k]; exact hd1 _ (D.price_pos k)) he).le

/-- The data of Figure 4.3(a), with numbers: prices `(1/4, 1)` and `(1, 1/4)`, bundles
`(12/5, 2/5)` and `(2/5, 12/5)`. -/
noncomputable def figure_4_3_a : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 4, 1] ![1, 1 / 4] ![12 / 5, 2 / 5] ![2 / 5, 12 / 5]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.3(a)-(b)** (pp. 67-68): the two bundles are not comparable (WARP and even the second
condition hold), but the first condition fails, so no rational demand function with gross
complements contains the data. -/
theorem claim_4_2_4_figure_4_3_a : (∀ k, figure_4_3_a.p k ⬝ᵥ figure_4_3_a.x k = 1) ∧
    figure_4_3_a.WARP ∧ GrossConditionTwo figure_4_3_a ∧ ¬ GrossConditionOne figure_4_3_a ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (figure_4_3_a.p k) = figure_4_3_a.x k := by
  have h0 : ∀ k, figure_4_3_a.p k ⬝ᵥ figure_4_3_a.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two]
  have h2 : GrossConditionTwo figure_4_3_a := by
    intro k l i j _ h1 h2
    cases k <;> cases l <;>
      first
        | exact absurd h2 (lt_irrefl _)
        | norm_num [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two] at h1
  have h1 : ¬ GrossConditionOne figure_4_3_a := by
    intro h
    have := h false true
    simp only [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two, Pi.inf_apply,
      Pi.sup_apply] at this
    norm_num at this
  exact ⟨h0, claim_4_2_4_strengthens_warp _ h0 h2, h2, h1,
    fun ⟨d, hr, hc, hd⟩ => h1 (theorem_4_8_necessity _ hr hc hd).1⟩

/-- The data of Figure 4.3(c), with numbers: prices `(1/2, 1)` and `(1, 1/2)`, bundles
`(1/2, 3/4)` and `(13/20, 7/10)`. -/
noncomputable def figure_4_3_c : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 2, 1] ![1, 1 / 2] ![1 / 2, 3 / 4] ![13 / 20, 7 / 10]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.3(c)-(d)** (pp. 67-68): from the first to the second observation good 1 becomes
dearer and more of it is bought, good 2 becomes cheaper and less of it is bought. WARP and the first
condition hold, the second condition fails, so no rational demand function with gross complements
contains the data. The two conditions of Theorem 4.8 are therefore independent. -/
theorem claim_4_2_4_figure_4_3_c : (∀ k, figure_4_3_c.p k ⬝ᵥ figure_4_3_c.x k = 1) ∧
    figure_4_3_c.WARP ∧ GrossConditionOne figure_4_3_c ∧ ¬ GrossConditionTwo figure_4_3_c ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (figure_4_3_c.p k) = figure_4_3_c.x k := by
  have h0 : ∀ k, figure_4_3_c.p k ⬝ᵥ figure_4_3_c.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two]
  have hw : figure_4_3_c.WARP := by
    intro k l
    cases k <;> cases l <;> norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two]
  have h1 : GrossConditionOne figure_4_3_c := by
    intro k l
    cases k <;> cases l <;> simp only [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two,
      Pi.inf_apply, Pi.sup_apply] <;> norm_num
  have h2 : ¬ GrossConditionTwo figure_4_3_c := by
    intro h
    have := h true false 0 1 (by decide)
    norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two] at this
  exact ⟨h0, hw, h1, h2, fun ⟨d, hr, hc, hd⟩ => h2 (theorem_4_8_necessity _ hr hc hd).2⟩

/-- An instance of Theorem 4.8: prices `(1/2, 1/2)` and `(1, 1/2)`, bundles `(1, 1)` and
`(2/3, 2/3)`. -/
theorem theorem_4_8_instance : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
    RationalDemand d ∧ GrossComplements d ∧
      d ![1 / 2, 1 / 2] = ![1, 1] ∧ d ![1, 1 / 2] = ![2 / 3, 2 / 3] := by
  let D : Dataset Bool (Orthant (Fin 2)) :=
    grossPair ![1 / 2, 1 / 2] ![1, 1 / 2] ![1, 1] ![2 / 3, 2 / 3]
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  obtain ⟨d, h1, h2, h3⟩ := theorem_4_8_sufficiency D
    (by intro k; cases k <;> norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
    (by
      intro k l
      cases k <;> cases l <;> simp only [D, grossPair, dotProduct, Fin.sum_univ_two,
        Pi.inf_apply, Pi.sup_apply] <;> norm_num)
    (by
      intro k l i j _
      cases k <;> cases l <;> fin_cases i <;> fin_cases j <;>
        norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
  exact ⟨d, h1, h2, h3 false, h3 true⟩

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Gross substitutes

Chambers and Echenique, *Revealed Preference Theory*, Section 4.2.4 (pp. 67-69): gross substitutes
for two goods, the argument of Figure 4.4, and Theorem 4.9 (Chambers, Echenique and Shmaya, 2011),
which the book states without proof.

The proof is our own. At income one, gross substitutes say that the expenditure `s = p₁ d₁(p)` on
good 1 falls in `p₁` and rises in `p₂` (`gross_substitutes_iff_share`). Every function `s` with
values in `[0, 1]` and this property comes from a demand function that satisfies the weak axiom,
hence from a rational one. The condition of the theorem says that the observed expenditures have
the property, and finitely many values with it are interpolated by a smooth function with it
(`gross_smooth_share`).

"Increases" is read as weakly increases, as the book's "weakly decreasing" for complements;
"smooth" is infinitely often differentiable on the strictly positive prices.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand
open scoped ContDiff

/-- **Gross substitutes** (p. 67) for two goods at income one: demand for each good is weakly
increasing in the price of the other good. -/
def GrossSubstitutes (d : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ p q : Fin 2 → ℝ, (∀ n, 0 < p n) → (∀ n, 0 < q n) → ∀ i j : Fin 2, i ≠ j →
    p i = q i → p j ≤ q j → d p i ≤ d q i

/-- Gross substitutes at one income and at all incomes are the same (p. 67). -/
theorem claim_4_2_4_substitutes_income (d : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    GrossSubstitutes d ↔ ∀ m : ℝ, 0 ≤ m →
      GrossSubstitutes fun p => if m = 0 then 0 else d (m⁻¹ • p) := by
  constructor
  · intro h m hm p q hp hq i j hij h1 h2
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · simp only [hm.ne', ↓reduceIte]
      have hm' := inv_pos.2 hm
      refine h _ _ (fun n => mul_pos hm' (hp n)) (fun n => mul_pos hm' (hq n)) i j hij ?_ ?_
      · simp [h1]
      · exact mul_le_mul_of_nonneg_left h2 hm'.le
  · intro h
    simpa using h 1 zero_le_one

/-- A function of two prices that falls in the first and rises in the second. -/
def ShareMonotone (P : Set (Fin 2 → ℝ)) (s : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p 0 ≤ q 0 → q 1 ≤ p 1 → s q ≤ s p

/-- Gross substitutes in terms of the expenditure on good 1. -/
theorem gross_substitutes_iff_share {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d) :
    GrossSubstitutes d ↔ ShareMonotone {p | ∀ i, 0 < p i} fun p => p 0 * d p 0 := by
  have hb : ∀ p, (∀ i, 0 < p i) → p 0 * d p 0 + p 1 * d p 1 = 1 := by
    intro p hp
    have := (he p hp).2
    rwa [dotProduct, Fin.sum_univ_two] at this
  constructor
  · intro h p hp q hq h0 h1
    have hr : ∀ i, 0 < (![q 0, p 1] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i
      exacts [hq 0, hp 1]
    have e1 : d p 1 ≤ d ![q 0, p 1] 1 := h p _ hp hr 1 0 (by decide) rfl h0
    have e2 : d q 0 ≤ d ![q 0, p 1] 0 := h q _ hq hr 0 1 (by decide) rfl h1
    have e3 := hb _ hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e3
    have e4 := mul_le_mul_of_nonneg_left e1 (hp 1).le
    have e5 := mul_le_mul_of_nonneg_left e2 (hq 0).le
    have e6 := hb p hp
    simp only
    linarith
  · intro h p q hp hq i j hij h1 h2
    have ep := hb p hp
    have eq := hb q hq
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by lia
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h q hq p hp h1.ge h2
      simp only [h1] at this
      exact le_of_mul_le_mul_left this (hq 0)
    · have := h p hp q hq h2 h1.ge
      simp only at this
      rw [h1] at ep
      exact le_of_mul_le_mul_left (by linarith) (hq 1)

/-! ### Necessity: the argument of Figure 4.4 -/

/-- **The argument of Figure 4.4** (Chambers-Echenique, pp. 68-69). Let good 1 be cheaper at `p` and
good 2 at `q`, and let `r = (p₁, q₂)` be the dotted prices. Gross substitutes put the demand at `r`
on the segment with at most `d₁(p)` of good 1 and on the segment with at most `d₂(q)` of good 2;
since it is on the budget line, the segments meet, `1 ≤ p₁ d₁(p) + q₂ d₂(q)`. -/
theorem claim_4_2_4_segments {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hs : GrossSubstitutes d) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h0 : p 0 ≤ q 0) (h1 : q 1 ≤ p 1) :
    d ![p 0, q 1] 0 ≤ d p 0 ∧ d ![p 0, q 1] 1 ≤ d q 1 ∧ 1 ≤ p 0 * d p 0 + q 1 * d q 1 := by
  have hr : ∀ i, 0 < (![p 0, q 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    exacts [hp 0, hq 1]
  have e1 : d ![p 0, q 1] 0 ≤ d p 0 := hs _ p hr hp 0 1 (by decide) rfl h1
  have e2 : d ![p 0, q 1] 1 ≤ d q 1 := hs _ q hr hq 1 0 (by decide) rfl h0
  have e3 := (he _ hr).2
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e3
  have e4 := mul_le_mul_of_nonneg_left e1 (hp 0).le
  have e5 := mul_le_mul_of_nonneg_left e2 (hq 1).le
  exact ⟨e1, e2, by linarith⟩

variable {κ : Type*}

/-- The condition of Theorem 4.9 (p. 69). -/
def GrossSubstitutesCondition (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, D.p k 0 ≤ D.p l 0 → D.p l 1 ≤ D.p k 1 → D.p l 0 * D.x l 0 ≤ D.p k 0 * D.x k 0

/-- Necessity in Theorem 4.9. Only the budget identity of the demand function is used, not that it
is rational or smooth, and the number of observations is arbitrary. -/
theorem theorem_4_9_necessity (D : Dataset κ (Orthant (Fin 2))) {d : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (he : ExhaustsIncome d) (hs : GrossSubstitutes d) (hd : ∀ k, d (D.p k) = D.x k) :
    GrossSubstitutesCondition D := by
  intro k l h0 h1
  have := (gross_substitutes_iff_share he).1 hs _ (D.price_pos k) _ (D.price_pos l) h0 h1
  simpa only [hd] using this

/-! ### Demand functions from expenditures -/

/-- The demand function with the expenditure `s p` on good 1. -/
noncomputable def shareDemand (s : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![s p / p 0, (1 - s p) / p 1]

/-- The two expenditures. -/
theorem shareDemand_spend (s : (Fin 2 → ℝ) → ℝ) {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    p 0 * shareDemand s p 0 = s p ∧ p 1 * shareDemand s p 1 = 1 - s p := by
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  constructor <;> simp only [shareDemand, Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp

/-- It spends the income. -/
theorem shareDemand_exhausts {s : (Fin 2 → ℝ) → ℝ} (h0 : ∀ p, 0 ≤ s p) (h1 : ∀ p, s p ≤ 1) :
    ExhaustsIncome (shareDemand s) := by
  intro p hp
  obtain ⟨a, b⟩ := shareDemand_spend s hp
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg (h0 p) (hp 0).le
    · exact div_nonneg (sub_nonneg.2 (h1 p)) (hp 1).le
  · rw [dotProduct, Fin.sum_univ_two, a, b]
    ring

/-- The weak axiom in terms of expenditures: if `σ`, `τ` are the expenditures on good 1 at `p`, `q`
and both bundles are affordable at both prices, then not `p₁ < q₁` and `q₂ < p₂`. -/
theorem gross_share_weak {p₀ p₁ q₀ q₁ x₀ x₁ y₀ y₁ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁)
    (h0 : p₀ < q₀) (h1 : q₁ < p₁) (hx : p₀ * x₀ + p₁ * x₁ = 1) (hy : q₀ * y₀ + q₁ * y₁ = 1)
    (hs : q₀ * y₀ ≤ p₀ * x₀) (a1 : p₀ * y₀ + p₁ * y₁ ≤ 1) (a2 : q₀ * x₀ + q₁ * x₁ ≤ 1)
    (hp0 : 0 < p₀) (hq1 : 0 < q₁) : False := by
  have hq0 : 0 < q₀ := hp0.trans h0
  have b0 : y₀ ≤ x₀ := by
    refine le_of_mul_le_mul_left (hs.trans ?_) hq0
    exact mul_le_mul_of_nonneg_right h0.le hx0
  have b1 : x₁ ≤ y₁ := by
    refine le_of_mul_le_mul_left (a := q₁) ?_ hq1
    have := mul_le_mul_of_nonneg_right h1.le hx1
    linarith
  have c0 := mul_le_mul_of_nonneg_right h0.le (sub_nonneg.2 b0)
  have c1 := mul_le_mul_of_nonneg_right h1.le (sub_nonneg.2 b1)
  -- all inequalities are equalities, so the bundles agree
  have d0 : (q₀ - p₀) * (x₀ - y₀) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 b0))
    linarith
  have d1 : (p₁ - q₁) * (y₁ - x₁) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 b1))
    linarith
  have e0 : x₀ = y₀ := by
    linarith [(mul_eq_zero.1 d0).resolve_left (sub_pos.2 h0).ne']
  have e1 : y₁ = x₁ := by
    linarith [(mul_eq_zero.1 d1).resolve_left (sub_pos.2 h1).ne']
  subst e0 e1
  have f0 : (q₀ - p₀) * x₀ = 0 := by
    refine le_antisymm (by linarith) (mul_nonneg (sub_nonneg.2 h0.le) hx0)
  have f1 : x₀ = 0 := (mul_eq_zero.1 f0).resolve_left (sub_pos.2 h0).ne'
  subst f1
  have g1 : (p₁ - q₁) * y₁ = 0 := by linarith
  have g2 : y₁ = 0 := (mul_eq_zero.1 g1).resolve_left (sub_pos.2 h1).ne'
  subst g2
  linarith

/-- **Gross substitutes alone give rationality**: a demand function of two goods that spends the
income and has gross substitutes is rational. -/
theorem gross_substitutes_rational {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hs : GrossSubstitutes d) : RationalDemand d := by
  refine (gross_rational_iff_weakAxiom d).2 ⟨he, ?_⟩
  have hm := (gross_substitutes_iff_share he).1 hs
  have hb : ∀ p, (∀ i, 0 < p i) → p 0 * d p 0 + p 1 * d p 1 = 1 := by
    intro p hp
    have := (he p hp).2
    rwa [dotProduct, Fin.sum_univ_two] at this
  -- the case of comparable prices
  have key : ∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → p 0 ≤ q 0 → p 1 ≤ q 1 →
      q 0 * d p 0 + q 1 * d p 1 ≤ 1 → d p = d q := by
    intro p q hp hq h0 h1 a2
    have x0 : 0 ≤ d p 0 := (he p hp).1 0
    have x1 : 0 ≤ d p 1 := (he p hp).1 1
    have y0 : 0 ≤ d q 0 := (he q hq).1 0
    have y1 : 0 ≤ d q 1 := (he q hq).1 1
    have ep := hb p hp
    have eq := hb q hq
    have g0 := mul_nonneg (sub_nonneg.2 h0) x0
    have g1 := mul_nonneg (sub_nonneg.2 h1) x1
    have f0 : (q 0 - p 0) * d p 0 = 0 := by linarith
    have f1 : (q 1 - p 1) * d p 1 = 0 := by linarith
    have hout : d p 0 = d q 0 ∧ d p 1 = d q 1 := by
      rcases mul_eq_zero.1 f0 with z0 | z0 <;> rcases mul_eq_zero.1 f1 with z1 | z1
      · have : p = q := by
          funext i
          fin_cases i
          exacts [(sub_eq_zero.1 z0).symm, (sub_eq_zero.1 z1).symm]
        rw [this]
        exact ⟨rfl, rfl⟩
      · -- all is spent on good 1, and `q` has the same price of good 1
        have z0 := sub_eq_zero.1 z0
        have := hm q hq p hp z0.le h1
        simp only at this
        rw [z1] at ep ⊢
        have h2 : q 1 * d q 1 = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hq 1).le y1)
        have h3 := (mul_eq_zero.1 h2).resolve_left (hq 1).ne'
        rw [h3] at eq ⊢
        rw [z0] at eq
        exact ⟨mul_left_cancel₀ (hp 0).ne' (by linarith), rfl⟩
      · have z1 := sub_eq_zero.1 z1
        have := hm p hp q hq h0 z1.le
        simp only at this
        rw [z0] at ep this ⊢
        have h2 : q 0 * d q 0 = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hq 0).le y0)
        have h3 := (mul_eq_zero.1 h2).resolve_left (hq 0).ne'
        rw [h3] at eq ⊢
        rw [z1] at eq
        exact ⟨rfl, mul_left_cancel₀ (hp 1).ne' (by linarith)⟩
      · rw [z0, z1] at ep
        norm_num at ep
    funext i
    fin_cases i
    exacts [hout.1, hout.2]
  intro p q hp hq a1 a2
  rw [dotProduct, Fin.sum_univ_two] at a1 a2
  have x0 : 0 ≤ d p 0 := (he p hp).1 0
  have x1 : 0 ≤ d p 1 := (he p hp).1 1
  have y0 : 0 ≤ d q 0 := (he q hq).1 0
  have y1 : 0 ≤ d q 1 := (he q hq).1 1
  rcases le_or_gt (p 0) (q 0) with h0 | h0 <;> rcases le_or_gt (p 1) (q 1) with h1 | h1
  · exact key p q hp hq h0 h1 a2
  · rcases h0.eq_or_lt with h0' | h0'
    · exact (key q p hq hp h0'.ge h1.le a1).symm
    · exact (gross_share_weak x0 x1 h0' h1 (hb p hp) (hb q hq) (hm p hp q hq h0 h1.le) a1 a2
        (hp 0) (hq 1)).elim
  · rcases h1.eq_or_lt with h1' | h1'
    · exact (key q p hq hp h0.le h1'.ge a1).symm
    · exact (gross_share_weak y0 y1 h0 h1' (hb q hq) (hb p hp) (hm q hq p hp h0.le h1) a2 a1
        (hq 0) (hp 1)).elim
  · exact (key q p hq hp h0.le h1.le a1).symm

/-! ### Smooth interpolation -/

/-- One smooth step: if the price vector `a` is not weakly below `b` in good 1 and weakly above it
in good 2, a smooth function with the monotonicity of expenditures is one at `b`, zero at `a`. -/
theorem gross_smooth_step {a b : Fin 2 → ℝ} (h : ¬ (a 0 ≤ b 0 ∧ b 1 ≤ a 1)) :
    ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ShareMonotone Set.univ g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p, g p ≤ 1) ∧ g b = 1 ∧ g a = 0 := by
  by_cases h0 : a 0 ≤ b 0
  · have h1 : a 1 < b 1 := not_le.1 fun h1 => h ⟨h0, h1⟩
    have h2 : 0 < b 1 - a 1 := sub_pos.2 h1
    refine ⟨fun p => Real.smoothTransition ((p 1 - a 1) / (b 1 - a 1)), ?_, ?_,
      fun p => Real.smoothTransition.nonneg _, fun p => Real.smoothTransition.le_one _, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · intro p _ q _ _ hq
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) h2.le)
    · exact Real.smoothTransition.one_of_one_le (div_self h2.ne').ge
    · simp
  · have h1 : b 0 < a 0 := not_le.1 h0
    have h2 : 0 < a 0 - b 0 := sub_pos.2 h1
    refine ⟨fun p => Real.smoothTransition ((a 0 - p 0) / (a 0 - b 0)), ?_, ?_,
      fun p => Real.smoothTransition.nonneg _, fun p => Real.smoothTransition.le_one _, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · intro p _ q _ hq _
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) h2.le)
    · exact Real.smoothTransition.one_of_one_le (div_self h2.ne').ge
    · simp

/-- A smooth step that is one at `b` and zero at finitely many other price vectors. -/
theorem gross_smooth_steps {A : Type*} (P : A → Fin 2 → ℝ) (b : Fin 2 → ℝ) (S : Finset A)
    (h : ∀ a ∈ S, ¬ (P a 0 ≤ b 0 ∧ b 1 ≤ P a 1)) :
    ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ShareMonotone Set.univ g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p, g p ≤ 1) ∧ g b = 1 ∧ ∀ a ∈ S, g (P a) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, contDiff_const, fun _ _ _ _ _ _ => le_rfl, fun _ => zero_le_one,
      fun _ => le_rfl, rfl, by simp⟩
  | insert a S _ ih =>
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := gross_smooth_step (h a (Finset.mem_insert_self a S))
    refine ⟨fun p => f p * g p, f1.mul g1, ?_, fun p => mul_nonneg (f3 p) (g3 p),
      fun p => (mul_le_of_le_one_left (g3 p) (f4 p)).trans (g4 p), by simp [f5, g5], ?_⟩
    · intro p hp q hq h0 h1
      exact mul_le_mul (f2 p hp q hq h0 h1) (g2 p hp q hq h0 h1) (g3 q) (f3 p)
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simp [f6]
      · simp [g6 c hc]

/-- **Smooth monotone interpolation.** Finitely many nonnegative values that fall in the first and
rise in the second price are interpolated by a smooth function with the same property, which stays
between zero and the largest value. The induction adds the values in increasing order: a new
largest value `v` turns `f` into `f + (v - f) g`, where `g` is a smooth step. -/
theorem gross_smooth_share {A : Type*} (P : A → Fin 2 → ℝ) (v : A → ℝ) (S : Finset A)
    (hv : ∀ a ∈ S, 0 ≤ v a)
    (h : ∀ a ∈ S, ∀ b ∈ S, P a 0 ≤ P b 0 → P b 1 ≤ P a 1 → v b ≤ v a) :
    ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ShareMonotone Set.univ f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ M, 0 ≤ M → (∀ a ∈ S, v a ≤ M) → ∀ p, f p ≤ M) ∧ ∀ a ∈ S, f (P a) = v a := by
  classical
  induction S using Finset.induction_on_max_value v with
  | empty =>
    exact ⟨fun _ => 0, contDiff_const, fun _ _ _ _ _ _ => le_rfl, fun _ => le_rfl,
      fun _ hM _ _ => hM, by simp⟩
  | insert a S _ hmax ih =>
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := ih (fun b hb => hv b (Finset.mem_insert_of_mem hb))
      fun b hb c hc => h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    have ha := Finset.mem_insert_self a S
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := gross_smooth_steps P (P a) (S.filter fun b => v b < v a)
      (by
        intro b hb hle
        rw [Finset.mem_filter] at hb
        exact (h b (Finset.mem_insert_of_mem hb.1) a ha hle.1 hle.2).not_gt hb.2)
    have hfa := f4 (v a) (hv a ha) hmax
    refine ⟨fun p => f p + (v a - f p) * g p, f1.add ((contDiff_const.sub f1).mul g1), ?_, ?_, ?_,
      ?_⟩
    · intro p hp q hq h0 h1
      have e1 := mul_nonneg (sub_nonneg.2 (g4 q)) (sub_nonneg.2 (f2 p hp q hq h0 h1))
      have e2 := mul_nonneg (sub_nonneg.2 (g2 p hp q hq h0 h1)) (sub_nonneg.2 (hfa p))
      simp only
      linarith
    · exact fun p => add_nonneg (f3 p) (mul_nonneg (sub_nonneg.2 (hfa p)) (g3 p))
    · intro M _ hM p
      have e1 := mul_nonneg (sub_nonneg.2 (g4 p)) (sub_nonneg.2 (hfa p))
      have := hM a ha
      simp only
      linarith
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · simp [g5]
      · simp only [f5 b hb]
        rcases (hmax b hb).eq_or_lt with he | hlt
        · rw [he]
          ring
        · rw [g6 b (Finset.mem_filter.2 ⟨hb, hlt⟩)]
          ring

/-! ### Theorem 4.9 -/

/-- Sufficiency in Theorem 4.9. -/
theorem theorem_4_9_sufficiency [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (hc : GrossSubstitutesCondition D) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k := by
  have := Fintype.ofFinite κ
  have hb : ∀ k, D.p k 0 * D.x k 0 + D.p k 1 * D.x k 1 = 1 := by
    intro k
    have := h k
    rwa [dotProduct, Fin.sum_univ_two] at this
  have hx : ∀ k i, 0 ≤ D.x k i := D.mem
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := gross_smooth_share D.p (fun k => D.p k 0 * D.x k 0)
    Finset.univ (fun k _ => mul_nonneg (D.price_pos k 0).le (hx k 0)) fun k _ l _ => hc k l
  have s6 := s4 1 zero_le_one fun k _ => by
    linarith [hb k, mul_nonneg (D.price_pos k 1).le (hx k 1)]
  have he := shareDemand_exhausts s3 s6
  have hs : GrossSubstitutes (shareDemand s) := by
    refine (gross_substitutes_iff_share he).2 fun p hp q hq h0 h1 => ?_
    simp only [(shareDemand_spend s hp).1, (shareDemand_spend s hq).1]
    exact s2 p trivial q trivial h0 h1
  refine ⟨shareDemand s, gross_substitutes_rational he hs, ?_, hs, fun k => ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact s1.contDiffOn.div (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn fun p hp => (hp 0).ne'
    · exact (contDiff_const.sub s1).contDiffOn.div (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn
        fun p hp => (hp 1).ne'
  · obtain ⟨a, b⟩ := shareDemand_spend s (D.price_pos k)
    rw [s5 k (Finset.mem_univ k)] at a b
    have h0 : shareDemand s (D.p k) 0 = D.x k 0 := mul_left_cancel₀ (D.price_pos k 0).ne' a
    have h1 : shareDemand s (D.p k) 1 = D.x k 1 :=
      mul_left_cancel₀ (D.price_pos k 1).ne' (by linarith [hb k])
    funext i
    fin_cases i
    exacts [h0, h1]

/-- **Theorem 4.9** (Chambers-Echenique, p. 69; Chambers, Echenique and Shmaya). For two goods and
finitely many observations with incomes equal to one there is a smooth and rational demand function
with gross substitutes that contains the data iff, whenever `p^k_1 ≤ p^l_1` and `p^l_2 ≤ p^k_2`,
`p^l_1 x^l_1 ≤ p^k_1 x^k_1`. -/
theorem theorem_4_9 [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k) ↔
    ∀ k l, D.p k 0 ≤ D.p l 0 → D.p l 1 ≤ D.p k 1 → D.p l 0 * D.x l 0 ≤ D.p k 0 * D.x k 0 :=
  ⟨fun ⟨_, hr, _, hs, hd⟩ => theorem_4_9_necessity D hr.exhausts hs hd,
    theorem_4_9_sufficiency D h⟩

/-- **"Smoothness comes for free"** (Chambers-Echenique, p. 69): if a rational demand function with
gross substitutes contains the finite data, a smooth one does. -/
theorem claim_4_2_4_smooth_free [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1)
    (hd : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧ GrossSubstitutes d ∧
      ∀ k, d (D.p k) = D.x k) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨d, hr, hs, hd⟩ := hd
  exact theorem_4_9_sufficiency D h (theorem_4_9_necessity D hr.exhausts hs hd)

/-! ### The example of Figure 4.4 -/

/-- The data of Figure 4.4, with numbers: prices `(1/4, 1)` and `(1, 1/4)`, bundles `(8/5, 3/5)` and
`(3/5, 8/5)`. -/
noncomputable def figure_4_4 : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 4, 1] ![1, 1 / 4] ![8 / 5, 3 / 5] ![3 / 5, 8 / 5]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.4** (Chambers-Echenique, pp. 68-69): the data satisfy the weak axiom and extend to a
rational demand function, but no demand function with gross substitutes contains them. -/
theorem claim_4_2_4_figure_4_4 : (∀ k, figure_4_4.p k ⬝ᵥ figure_4_4.x k = 1) ∧ figure_4_4.WARP ∧
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ ∀ k, d (figure_4_4.p k) = figure_4_4.x k) ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      ExhaustsIncome d ∧ GrossSubstitutes d ∧ ∀ k, d (figure_4_4.p k) = figure_4_4.x k := by
  have h0 : ∀ k, figure_4_4.p k ⬝ᵥ figure_4_4.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_4, grossPair, dotProduct, Fin.sum_univ_two]
  have hs : figure_4_4.SARP := by
    refine sarp_of_strictWarp_two_goods _ fun k l h1 h2 => ?_
    cases k <;> cases l <;>
      first
        | exact absurd rfl h2
        | norm_num [figure_4_4, grossPair, dotProduct, Fin.sum_univ_two] at h1
  refine ⟨h0, hs.garp.warp, claim_4_2_4_extension _ h0 hs, ?_⟩
  rintro ⟨d, he, hg, hd⟩
  have := theorem_4_9_necessity _ he hg hd false true
  norm_num [figure_4_4, grossPair] at this

/-- An instance of Theorem 4.9: prices `(1/2, 1/2)` and `(1, 1/2)`, bundles `(1, 1)` and
`(1/4, 3/2)`. -/
theorem theorem_4_9_instance : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
    ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧
      d ![1 / 2, 1 / 2] = ![1, 1] ∧ d ![1, 1 / 2] = ![1 / 4, 3 / 2] := by
  let D : Dataset Bool (Orthant (Fin 2)) :=
    grossPair ![1 / 2, 1 / 2] ![1, 1 / 2] ![1, 1] ![1 / 4, 3 / 2]
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  obtain ⟨d, h1, h2, h3, h4⟩ := theorem_4_9_sufficiency D
    (by intro k; cases k <;> norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
    (by intro k l; cases k <;> cases l <;> norm_num [D, grossPair])
  exact ⟨d, h1, h2, h3, h4 false, h4 true⟩

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nested budgets and the power of the test of GARP

Chambers and Echenique, *Revealed Preference Theory*, pp. 71 and 74-75 (Figure 5.3(a)): with nested
budgets no choices violate GARP.

Taken literally the claim is false: two nested budgets can have a point of an axis in common, and
then there are choices that violate WARP (`claim_5_2_nested_printed_false`). It is true if the
smaller budget does not reach the larger budget line (`claim_5_2_nested`, the case of
Figure 5.3(a)), and also if all chosen bundles are strictly positive (`claim_5_2_nested_interior`).
The extreme case of the text, incomes that vary with constant relative prices, is
`claim_5_2_common_prices`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The budget set of nonnegative bundles at prices `p` and income `m`. -/
def powerBudget (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) := {y | 0 ≤ y ∧ p ⬝ᵥ y ≤ m}

/-- The budget set of observation `k`; the income is the expenditure. -/
abbrev observedBudget (D : Dataset κ (Orthant ι)) (k : κ) : Set (ι → ℝ) :=
  powerBudget (D.p k) (D.p k ⬝ᵥ D.x k)

/-- The budget `(p, m)` is inside the budget `(q, n)` and does not reach its budget line. -/
def StrictlyInside (p : ι → ℝ) (m : ℝ) (q : ι → ℝ) (n : ℝ) : Prop :=
  ∀ y ∈ powerBudget p m, q ⬝ᵥ y < n

/-- If the bundle of `k` costs less than the income of `l`, the budget of `l` is not inside the
budget of `k`. -/
theorem power_not_subset (D : Dataset κ (Orthant ι)) {k l : κ}
    (h : D.p l ⬝ᵥ D.x k < D.p l ⬝ᵥ D.x l) : ¬ observedBudget D l ⊆ observedBudget D k := by
  intro hsub
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp [dotProduct] at h
  have hs : 0 < ∑ i, D.p l i := Finset.sum_pos (fun i _ => D.price_pos l i) Finset.univ_nonempty
  have hs' : 0 < ∑ i, D.p k i := Finset.sum_pos (fun i _ => D.price_pos k i) Finset.univ_nonempty
  let δ := (D.p l ⬝ᵥ D.x l - D.p l ⬝ᵥ D.x k) / ∑ i, D.p l i
  have hδ : 0 < δ := div_pos (sub_pos.2 h) hs
  have hval : ∀ q : ι → ℝ, q ⬝ᵥ (D.x k + fun _ => δ) = q ⬝ᵥ D.x k + (∑ i, q i) * δ := by
    intro q
    rw [dotProduct_add]
    simp only [dotProduct, Finset.sum_mul]
  have h1 : (D.x k + fun _ => δ) ∈ observedBudget D l := by
    refine ⟨add_nonneg (D.mem k) fun _ => hδ.le, ?_⟩
    rw [hval, mul_div_cancel₀ _ hs.ne']
    linarith
  have h2 := (hsub h1).2
  rw [hval] at h2
  have := mul_pos hs' hδ
  linarith

/-- If a bundle is revealed preferred only to bundles from smaller budgets, GARP holds. -/
theorem power_garp_of_subset (D : Dataset κ (Orthant ι))
    (h : ∀ k l, D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k → observedBudget D l ⊆ observedBudget D k) :
    D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro k l hkl hlk
  refine power_not_subset D (Dataset.excess_neg_iff.1 hlk) ?_
  clear hlk
  induction hkl with
  | refl => exact subset_rfl
  | tail _ hbc ih => exact (h _ _ (Dataset.excess_nonpos_iff.1 hbc)).trans ih

/-- **Nested budgets have no power** (Chambers-Echenique, pp. 71, 74, Figure 5.3(a)): if of any two
budgets that differ one is inside the other and does not reach its budget line, then no choices on
the budget lines violate GARP. -/
theorem claim_5_2_nested (D : Dataset κ (Orthant ι))
    (h : ∀ k l, observedBudget D k = observedBudget D l ∨
      StrictlyInside (D.p k) (D.p k ⬝ᵥ D.x k) (D.p l) (D.p l ⬝ᵥ D.x l) ∨
      StrictlyInside (D.p l) (D.p l ⬝ᵥ D.x l) (D.p k) (D.p k ⬝ᵥ D.x k)) : D.GARP := by
  refine power_garp_of_subset D fun k l hkl => ?_
  rcases h k l with h | h | h
  · exact h.ge
  · exact absurd (h _ ⟨D.mem l, hkl⟩) (lt_irrefl _)
  · exact fun y hy => ⟨hy.1, (h y hy).le⟩

/-- **Nested budgets and strictly positive bundles**: if of any two budgets one is inside the other,
possibly with common points on the axes, then no strictly positive choices violate GARP. -/
theorem claim_5_2_nested_interior (D : Dataset κ (Orthant ι)) (hx : ∀ k i, 0 < D.x k i)
    (h : ∀ k l, observedBudget D k ⊆ observedBudget D l ∨
      observedBudget D l ⊆ observedBudget D k) : D.GARP := by
  classical
  refine power_garp_of_subset D fun k l hkl => ?_
  rcases h k l with h | h
  swap
  · exact h
  by_cases hne : Nonempty ι
  swap
  · rw [not_nonempty_iff] at hne
    exact fun y hy => ⟨hy.1, by simp [dotProduct]⟩
  have hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k := fun k =>
    Finset.sum_pos (fun i _ => mul_pos (D.price_pos k i) (hx k i)) Finset.univ_nonempty
  have hk := hm k
  have hl := hm l
  set mk := D.p k ⬝ᵥ D.x k with hmk
  set ml := D.p l ⬝ᵥ D.x l with hml
  -- the corners of the smaller budget are in the larger one
  have hcorner : ∀ i, 0 ≤ ml * D.p k i - mk * D.p l i := by
    intro i
    have h1 : Pi.single i (mk / D.p k i) ∈ observedBudget D k := by
      refine ⟨Pi.single_nonneg.2 (div_nonneg hk.le (D.price_pos k i).le), ?_⟩
      rw [dotProduct_single, mul_div_cancel₀ _ (D.price_pos k i).ne']
    have h2 := (h h1).2
    rw [dotProduct_single, mul_div_assoc', div_le_iff₀ (D.price_pos k i)] at h2
    linarith
  have hsum : ∑ i, (ml * D.p k i - mk * D.p l i) * D.x l i ≤ 0 := by
    have h1 : ∑ i, (ml * D.p k i - mk * D.p l i) * D.x l i = ml * D.p k ⬝ᵥ D.x l - mk * ml := by
      rw [hml]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left hkl hl.le]
  have hzero : ∀ i, ml * D.p k i = mk * D.p l i := by
    intro i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hcorner i) (hx l i).le).1 (le_antisymm hsum (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hcorner i) (hx l i).le)) i (Finset.mem_univ i)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hx l i).ne')
  rintro y ⟨hy0, hy⟩
  refine ⟨hy0, le_of_mul_le_mul_left ?_ hl⟩
  have h1 : ml * D.p k ⬝ᵥ y = mk * D.p l ⬝ᵥ y := by
    simp only [dotProduct, Finset.mul_sum, ← mul_assoc, hzero]
  rw [h1, mul_comm ml]
  exact mul_le_mul_of_nonneg_left hy hk.le

/-- **Incomes vary and relative prices do not** (Chambers-Echenique, pp. 72, 74): if all price
vectors are multiples of one of them, no choices violate GARP. -/
theorem claim_5_2_common_prices (D : Dataset κ (Orthant ι)) {q : ι → ℝ} {c : κ → ℝ}
    (hc : ∀ k, 0 < c k) (h : ∀ k, D.p k = c k • q) : D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  have key : ∀ k y, D.p k ⬝ᵥ y = c k * q ⬝ᵥ y := fun k y => by
    rw [h, smul_dotProduct, smul_eq_mul]
  intro k l hkl hlk
  have h1 : q ⬝ᵥ D.x l ≤ q ⬝ᵥ D.x k := by
    clear hlk
    induction hkl with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      have := Dataset.excess_nonpos_iff.1 hbc
      rw [key, key] at this
      exact (le_of_mul_le_mul_left this (hc _)).trans ih
  have h2 := Dataset.excess_neg_iff.1 hlk
  rw [key, key] at h2
  exact (lt_of_mul_lt_mul_left h2 (hc l).le).not_ge h1

/-- Two nested budgets with the common point `(1, 0)`: prices `(1, 1)` and `(1, 1/2)`, incomes one,
bundles `(0, 1)` and `(1, 0)`. -/
noncomputable def touchingData : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 1] ![1, 1 / 2] ![0, 1] ![1, 0]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **The claim on nested budgets as printed is false** (Chambers-Echenique, p. 71): the first
budget of `touchingData` is inside the second one, and the choices violate WARP. -/
theorem claim_5_2_nested_printed_false :
    observedBudget touchingData false ⊆ observedBudget touchingData true ∧
      ¬ touchingData.WARP ∧ ¬ touchingData.GARP := by
  have hW : ¬ touchingData.WARP := by
    intro h
    refine h false true ?_ ?_ <;>
      norm_num [touchingData, grossPair, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hW, fun h => hW h.warp⟩
  rintro y ⟨hy0, hy⟩
  refine ⟨hy0, ?_⟩
  have h1 : 0 ≤ y 1 := hy0 1
  simp only [touchingData, grossPair, dotProduct, Fin.sum_univ_two] at hy ⊢
  norm_num at hy ⊢
  linarith

/-- An instance of `claim_5_2_nested`: prices `(1, 2)` and `(2, 1)`, incomes 12 and 36, so that the
budget lines do not meet. -/
theorem claim_5_2_nested_instance :
    StrictlyInside (![1, 2] : Fin 2 → ℝ) 12 ![2, 1] 36 := by
  rintro y ⟨hy0, hy⟩
  have h0 : 0 ≤ y 0 := hy0 0
  have h1 : 0 ≤ y 1 := hy0 1
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hy ⊢
  linarith

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficiency indices: Afriat and Varian

Chambers and Echenique, *Revealed Preference Theory*, Sections 5.1.1 and 5.1.2 (pp. 72-73).

Observation `k` with its expenditure deflated by `θ k` is revealed preferred to the bundles that
cost at most `θ k * (p k · x k)`. Afriat's index AEI is the supremum of the common factors
`e ∈ [0, 1]` for which the pair of deflated relations is acyclic. Varian's index VEI is the least
distance to `(1, …, 1)` of the vectors `θ ∈ [0, 1]^K` for which it is acyclic.

What is proved: the pair is acyclic for `e = 0` and, for finite data, for all small `e > 0`; the
factors with acyclic relations form an interval; `AEI = 1` if GARP holds; for two observations
that violate WARP both indices are given by the larger of the two cost ratios; and
`1 - AEI ≤ VEI ≤ √K (1 - AEI)`.

Two points are not in the text. The supremum need not be attained, and `AEI = 1` (or `VEI = 0`) does
not imply GARP (`claim_5_1_1_one_not_garp`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The deflated revealed preference relation `R_θ` (pp. 72-73). -/
def DeflatedRevealed (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y ≤ θ k * D.p k ⬝ᵥ D.x k

/-- The deflated strict revealed preference relation `P_θ` (pp. 72-73). -/
def DeflatedStrict (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y < θ k * D.p k ⬝ᵥ D.x k

/-- The pair `⟨R_θ, P_θ⟩` is acyclic: the data deflated by `θ` satisfy GARP. -/
def DeflatedGARP (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) : Prop :=
  AcyclicPair (DeflatedRevealed D θ) (DeflatedStrict D θ)

/-- The common factors in `[0, 1]` for which the deflated relations are acyclic. -/
def efficientFactors (D : Dataset κ (Orthant ι)) : Set ℝ :=
  {e | 0 ≤ e ∧ e ≤ 1 ∧ DeflatedGARP D fun _ => e}

/-- **Afriat's efficiency index** (p. 72). -/
noncomputable def afriatIndex (D : Dataset κ (Orthant ι)) : ℝ := sSup (efficientFactors D)

/-- The Euclidean distance of `θ` from the vector of ones. -/
noncomputable def deflationDistance [Fintype κ] (θ : κ → ℝ) : ℝ := √(∑ k, (1 - θ k) ^ 2)

/-- The distances of the vectors `θ ∈ [0, 1]^K` for which the deflated relations are acyclic. -/
def efficientDistances [Fintype κ] (D : Dataset κ (Orthant ι)) : Set ℝ :=
  {r | ∃ θ : κ → ℝ, (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) ∧ DeflatedGARP D θ ∧ r = deflationDistance θ}

/-- **Varian's efficiency index** (p. 73). -/
noncomputable def varianIndex [Fintype κ] (D : Dataset κ (Orthant ι)) : ℝ :=
  sInf (efficientDistances D)

/-! ### Basic properties of the deflated relations -/

/-- Expenditures are nonnegative. -/
theorem efficiency_cost_nonneg (D : Dataset κ (Orthant ι)) (k l : κ) : 0 ≤ D.p k ⬝ᵥ D.x l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (D.mem l i)

/-- The deflated relations as a condition on the matrix of costs. -/
theorem deflatedGARP_iff_matrix (D : Dataset κ (Orthant ι)) (θ : κ → ℝ) :
    DeflatedGARP D θ ↔
      MatrixGARP fun k l => D.p k ⬝ᵥ D.x l - θ k * D.p k ⬝ᵥ D.x k := by
  constructor
  · intro h k l hkl hlk
    refine h (D.x k) (D.x l) (ReflTransGen.lift D.x (fun a b hab => ?_) _ _ hkl)
      ⟨l, rfl, sub_neg.1 hlk⟩
    exact ⟨a, rfl, sub_nonpos.1 hab⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.x k ∧
        ReflTransGen (fun k l => D.p k ⬝ᵥ D.x l - θ k * D.p k ⬝ᵥ D.x k ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hab _ ih =>
        obtain ⟨b, hb, hbl⟩ := ih
        obtain ⟨a, ha, hc⟩ := hab
        rw [hb] at hc
        exact ⟨a, ha, ReflTransGen.head (sub_nonpos.2 hc) hbl⟩
    obtain ⟨k, rfl, hkl⟩ := key
    exact h k l hkl (sub_neg.2 hs)

/-- Without deflation the condition is GARP. -/
theorem deflatedGARP_one (D : Dataset κ (Orthant ι)) :
    (DeflatedGARP D fun _ => 1) ↔ D.GARP := by
  have h1 : (DeflatedRevealed D fun _ => 1) = D.Revealed := by
    funext x y
    simp only [DeflatedRevealed, Dataset.Revealed, one_mul]
  have h2 : (DeflatedStrict D fun _ => 1) = D.StrictlyRevealed := by
    funext x y
    simp only [DeflatedStrict, Dataset.StrictlyRevealed, one_mul]
  rw [DeflatedGARP, h1, h2, Dataset.GARP]

/-- More deflation keeps the relations acyclic. -/
theorem DeflatedGARP.anti {D : Dataset κ (Orthant ι)} {θ η : κ → ℝ} (h : DeflatedGARP D θ)
    (hle : ∀ k, η k ≤ θ k) : DeflatedGARP D η :=
  AcyclicPair.of_extends h ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy.trans
      (mul_le_mul_of_nonneg_right (hle k) (efficiency_cost_nonneg D k k))⟩,
    fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy.trans_le
      (mul_le_mul_of_nonneg_right (hle k) (efficiency_cost_nonneg D k k))⟩⟩

/-- With complete deflation the relations are acyclic; in particular the set `Θ` of p. 73 is not
empty. -/
theorem claim_5_1_2_theta_nonempty (D : Dataset κ (Orthant ι)) : DeflatedGARP D fun _ => 0 := by
  rw [deflatedGARP_iff_matrix]
  intro k l _ hlk
  have := efficiency_cost_nonneg D l k
  linarith

/-- **For small `e` the pair `⟨R_e, P_e⟩` is acyclic** (Chambers-Echenique, p. 72), for finite
data. -/
theorem claim_5_1_1_small [Finite κ] (D : Dataset κ (Orthant ι)) :
    ∃ e₀, 0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ e ≤ e₀, DeflatedGARP D fun _ => e := by
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k l,
      0 < D.p k ⬝ᵥ D.x l → e * D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ D.x l := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
    by_cases h : 0 < D.p k ⬝ᵥ D.x l
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc : Continuous fun e : ℝ => e * D.p k ⬝ᵥ D.x k := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using h))] with e he _
      exact he
    · exact Filter.Eventually.of_forall fun e he => absurd he h
  obtain ⟨e, ⟨he, he1⟩, he0⟩ := ((hev.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (gt_mem_nhds (zero_lt_one' ℝ)))).and self_mem_nhdsWithin).exists
  refine ⟨e, he0, he1.le, fun e' he' => DeflatedGARP.anti (θ := fun _ => e) ?_ fun _ => he'⟩
  rw [deflatedGARP_iff_matrix]
  -- every comparison is with the zero bundle
  have hstep : ∀ k l, D.p k ⬝ᵥ D.x l - e * D.p k ⬝ᵥ D.x k ≤ 0 → D.x l = 0 := by
    intro k l h
    by_contra hne
    have h1 := strong_dot_lt (D.price_pos k) (lt_of_le_of_ne (D.mem l) (Ne.symm hne))
    rw [dotProduct_zero] at h1
    linarith [he k l h1]
  intro k l hkl hlk
  have hk := hstep l k hlk.le
  have hl : D.x l = 0 := by
    rcases ReflTransGen.cases_tail hkl with h | ⟨c, _, h⟩
    · rw [h, hk]
    · exact hstep c l h
  simp only [hk, hl, dotProduct_zero, mul_zero, sub_zero] at hlk
  exact hlk.false

/-! ### Afriat's index -/

theorem efficientFactors_zero (D : Dataset κ (Orthant ι)) : (0 : ℝ) ∈ efficientFactors D :=
  ⟨le_rfl, zero_le_one, claim_5_1_2_theta_nonempty D⟩

theorem efficientFactors_bddAbove (D : Dataset κ (Orthant ι)) : BddAbove (efficientFactors D) :=
  ⟨1, fun _ h => h.2.1⟩

/-- The index is in `[0, 1]`. -/
theorem afriatIndex_mem (D : Dataset κ (Orthant ι)) : 0 ≤ afriatIndex D ∧ afriatIndex D ≤ 1 :=
  ⟨le_csSup (efficientFactors_bddAbove D) (efficientFactors_zero D),
    csSup_le ⟨0, efficientFactors_zero D⟩ fun _ h => h.2.1⟩

/-- For finite data the index is positive. -/
theorem afriatIndex_pos [Finite κ] (D : Dataset κ (Orthant ι)) : 0 < afriatIndex D := by
  obtain ⟨e, h0, h1, h⟩ := claim_5_1_1_small D
  exact h0.trans_le (le_csSup (efficientFactors_bddAbove D) ⟨h0.le, h1, h e le_rfl⟩)

/-- **The factors with acyclic relations form an interval**: every factor below the index gives
acyclic relations, no factor above it does. -/
theorem claim_5_1_1_interval (D : Dataset κ (Orthant ι)) :
    Set.Ico 0 (afriatIndex D) ⊆ efficientFactors D ∧
      efficientFactors D ⊆ Set.Icc 0 (afriatIndex D) := by
  constructor
  · rintro e ⟨h0, h1⟩
    obtain ⟨f, hf, hef⟩ := exists_lt_of_lt_csSup ⟨0, efficientFactors_zero D⟩ h1
    exact ⟨h0, hef.le.trans hf.2.1, hf.2.2.anti fun _ => hef.le⟩
  · exact fun e he => ⟨he.1, le_csSup (efficientFactors_bddAbove D) he⟩

/-- GARP gives the index one. -/
theorem claim_5_1_1_garp_one {D : Dataset κ (Orthant ι)} (h : D.GARP) : afriatIndex D = 1 :=
  le_antisymm (afriatIndex_mem D).2 (le_csSup (efficientFactors_bddAbove D)
    ⟨zero_le_one, le_rfl, (deflatedGARP_one D).2 h⟩)

/-- The index is one iff every proper deflation gives acyclic relations. -/
theorem claim_5_1_1_eq_one_iff (D : Dataset κ (Orthant ι)) :
    afriatIndex D = 1 ↔ ∀ e, 0 ≤ e → e < 1 → DeflatedGARP D fun _ => e := by
  constructor
  · intro h e h0 h1
    exact ((claim_5_1_1_interval D).1 ⟨h0, h ▸ h1⟩).2.2
  · intro h
    refine le_antisymm (afriatIndex_mem D).2 (le_of_forall_lt fun e he => ?_)
    obtain ⟨f, hf1, hf2⟩ := exists_between (max_lt he zero_lt_one)
    exact ((le_max_left _ _).trans_lt hf1).trans_le (le_csSup (efficientFactors_bddAbove D)
      ⟨(le_max_right _ _).trans hf1.le, hf2.le, h f ((le_max_right _ _).trans hf1.le) hf2⟩)

/-! ### Varian's index -/

theorem deflationDistance_nonneg [Fintype κ] (θ : κ → ℝ) : 0 ≤ deflationDistance θ :=
  Real.sqrt_nonneg _

theorem efficientDistances_bddBelow [Fintype κ] (D : Dataset κ (Orthant ι)) :
    BddBelow (efficientDistances D) := ⟨0, by
  rintro _ ⟨θ, -, -, rfl⟩
  exact deflationDistance_nonneg θ⟩

/-- The distance of a constant vector. -/
theorem deflationDistance_const [Fintype κ] {e : ℝ} (he : e ≤ 1) :
    deflationDistance (fun _ : κ => e) = √(Fintype.card κ) * (1 - e) := by
  rw [deflationDistance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sub_nonneg.2 he)]

/-- Every coordinate is at most the distance away from one. -/
theorem deflationDistance_coord [Fintype κ] (θ : κ → ℝ) (k : κ) :
    1 - θ k ≤ deflationDistance θ :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => (1 - θ k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- **Varian's index is well defined**: the infimum is over a nonempty set of nonnegative
numbers, and it lies between 0 and `√K`. -/
theorem claim_5_1_2_well_defined [Fintype κ] (D : Dataset κ (Orthant ι)) :
    (efficientDistances D).Nonempty ∧ 0 ≤ varianIndex D ∧
      varianIndex D ≤ √(Fintype.card κ) := by
  have h0 : √(Fintype.card κ) ∈ efficientDistances D :=
    ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, claim_5_1_2_theta_nonempty D, by
      rw [deflationDistance_const zero_le_one, sub_zero, mul_one]⟩
  refine ⟨⟨_, h0⟩, le_csInf ⟨_, h0⟩ ?_, csInf_le (efficientDistances_bddBelow D) h0⟩
  rintro _ ⟨θ, -, -, rfl⟩
  exact deflationDistance_nonneg θ

/-- GARP gives the index zero. -/
theorem claim_5_1_2_garp_zero [Fintype κ] {D : Dataset κ (Orthant ι)} (h : D.GARP) :
    varianIndex D = 0 := by
  refine le_antisymm (csInf_le (efficientDistances_bddBelow D)
    ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, (deflatedGARP_one D).2 h, ?_⟩)
    (claim_5_1_2_well_defined D).2.1
  rw [deflationDistance_const le_rfl, sub_self, mul_zero]

/-- **The two indices are equivalent up to a factor**: `1 - AEI ≤ VEI ≤ √K (1 - AEI)`. -/
theorem claim_5_1_2_compare [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    1 - afriatIndex D ≤ varianIndex D ∧
      varianIndex D ≤ √(Fintype.card κ) * (1 - afriatIndex D) := by
  constructor
  · refine le_csInf (claim_5_1_2_well_defined D).1 ?_
    rintro _ ⟨θ, hθ, h, rfl⟩
    obtain ⟨k, hk⟩ := Finite.exists_min θ
    have h1 : θ k ≤ afriatIndex D := le_csSup (efficientFactors_bddAbove D)
      ⟨(hθ k).1, (hθ k).2, h.anti hk⟩
    linarith [deflationDistance_coord θ k]
  · have h1 : ∀ e ∈ efficientFactors D, varianIndex D ≤ √(Fintype.card κ) * (1 - e) := by
      intro e he
      exact csInf_le (efficientDistances_bddBelow D)
        ⟨fun _ => e, fun _ => ⟨he.1, he.2.1⟩, he.2.2, (deflationDistance_const he.2.1).symm⟩
    have hK : 0 < √(Fintype.card κ : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have h2 : afriatIndex D ≤ 1 - varianIndex D / √(Fintype.card κ) := by
      refine csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_
      have := (div_le_iff₀' hK).2 (h1 e he)
      linarith
    rw [← div_le_iff₀' hK]
    linarith

/-- Varian's index is zero iff Afriat's index is one. -/
theorem claim_5_1_2_zero_iff [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    varianIndex D = 0 ↔ afriatIndex D = 1 := by
  obtain ⟨h1, h2⟩ := claim_5_1_2_compare D
  constructor
  · intro h
    linarith [(afriatIndex_mem D).2]
  · intro h
    rw [h, sub_self, mul_zero] at h2
    exact le_antisymm h2 (claim_5_1_2_well_defined D).2.1

/-! ### Two observations -/

/-- GARP for a matrix with two rows. -/
theorem matrixGARP_bool (a : Bool → Bool → ℝ) (h : ∀ k, 0 ≤ a k k) :
    MatrixGARP a ↔ ∀ k, a k (!k) ≤ 0 → ¬ a (!k) k < 0 := by
  constructor
  · exact fun hG k h1 h2 => hG k (!k) (ReflTransGen.single h1) h2
  · intro hG k l hkl hlk
    by_cases hne : k = l
    · subst hne
      exact hlk.not_ge (h k)
    · have h1 : k ≠ l → a k l ≤ 0 := by
        clear hlk hne
        induction hkl using ReflTransGen.head_induction_on with
        | refl => exact fun h => absurd rfl h
        | @head b c hbc _ ih =>
          intro hbl
          by_cases hcl : c = l
          · exact hcl ▸ hbc
          · have : c = b := by revert hbl hcl; cases b <;> cases c <;> cases l <;> simp
            exact this ▸ ih hcl
      have hl : l = !k := by revert hne; cases k <;> cases l <;> simp
      subst hl
      exact hG k (h1 hne) hlk

/-- The cost of the other bundle relative to the expenditure of observation `k`. -/
noncomputable def costRatio (D : Dataset Bool (Orthant ι)) (k : Bool) : ℝ :=
  D.p k ⬝ᵥ D.x (!k) / D.p k ⬝ᵥ D.x k

/-- Deflated relations of two observations with positive expenditures. -/
theorem deflatedGARP_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    {θ : Bool → ℝ} (hθ : ∀ k, θ k ≤ 1) :
    DeflatedGARP D θ ↔ ∀ k, costRatio D k ≤ θ k → ¬ costRatio D (!k) < θ (!k) := by
  rw [deflatedGARP_iff_matrix, matrixGARP_bool]
  · refine forall_congr' fun k => ?_
    have h1 : D.p k ⬝ᵥ D.x (!k) - θ k * D.p k ⬝ᵥ D.x k ≤ 0 ↔ costRatio D k ≤ θ k := by
      rw [sub_nonpos, costRatio, div_le_iff₀ (hm k)]
    have h2 : D.p (!k) ⬝ᵥ D.x k - θ (!k) * D.p (!k) ⬝ᵥ D.x (!k) < 0 ↔
        costRatio D (!k) < θ (!k) := by
      rw [sub_neg, costRatio, div_lt_iff₀ (hm (!k)), Bool.not_not]
    rw [h1, h2]
  · intro k
    have := mul_le_mul_of_nonneg_right (hθ k) (hm k).le
    linarith

/-- **AEI of two observations**: if both cost ratios are at most one, that is if each bundle is
affordable at the other prices, the index is the larger ratio. The cycle breaks at its weakest
link (p. 73). -/
theorem claim_5_1_1_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    (h : ∀ k, costRatio D k ≤ 1) :
    afriatIndex D = max (costRatio D false) (costRatio D true) := by
  have h0 : ∀ k, 0 ≤ costRatio D k := fun k => div_nonneg (efficiency_cost_nonneg D _ _) (hm k).le
  have hbelow : ∀ e, 0 ≤ e → e < max (costRatio D false) (costRatio D true) →
      e ∈ efficientFactors D := by
    intro e he0 he
    have he1 : e ≤ 1 := he.le.trans (max_le (h _) (h _))
    refine ⟨he0, he1, (deflatedGARP_two D hm fun _ => he1).2 fun k h1 h2 => ?_⟩
    refine he.not_ge ?_
    cases k
    exacts [max_le h1 h2.le, max_le h2.le h1]
  refine le_antisymm (csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_)
    (le_of_forall_lt fun e he => ?_)
  · by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    exact (deflatedGARP_two D hm fun _ => he.2.1).1 he.2.2 false hlt.1.le hlt.2
  · by_cases h1 : 0 ≤ e
    · obtain ⟨f, hf1, hf2⟩ := exists_between he
      exact hf1.trans_le (le_csSup (efficientFactors_bddAbove D) (hbelow f (h1.trans hf1.le) hf2))
    · exact (not_le.1 h1).trans_le (afriatIndex_mem D).1

/-- **VEI of two observations**: under the same hypothesis it is one minus the larger ratio, the
distance to the nearest break of the cycle. -/
theorem claim_5_1_2_two (D : Dataset Bool (Orthant ι)) (hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k)
    (h : ∀ k, costRatio D k ≤ 1) :
    varianIndex D = 1 - max (costRatio D false) (costRatio D true) := by
  have h0 : ∀ k, 0 ≤ costRatio D k := fun k => div_nonneg (efficiency_cost_nonneg D _ _) (hm k).le
  refine le_antisymm ?_ ?_
  · -- deflate only the observation with the larger ratio, by a little more than the ratio
    have key : ∀ k, costRatio D (!k) ≤ costRatio D k → varianIndex D ≤ 1 - costRatio D k := by
      intro k hk
      by_cases hz : costRatio D k = 0
      · -- then the other bundle is zero, which has no positive expenditure
        exfalso
        have h1 := (div_eq_zero_iff.1 hz).resolve_right (hm k).ne'
        have h2 : D.x (!k) = 0 := by
          by_contra hne
          have := strong_dot_lt (D.price_pos k) (lt_of_le_of_ne (D.mem (!k)) (Ne.symm hne))
          rw [dotProduct_zero, h1] at this
          exact this.false
        have h3 := hm (!k)
        rw [h2, dotProduct_zero] at h3
        exact h3.false
      have hpos := lt_of_le_of_ne (h0 k) (Ne.symm hz)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let f := max 0 (costRatio D k - δ)
      have hf1 : f < costRatio D k := max_lt hpos (by linarith)
      have hf0 : 0 ≤ f := le_max_left _ _
      have hfδ : costRatio D k - δ ≤ f := le_max_right _ _
      let θ : Bool → ℝ := fun l => if l = k then f else 1
      have hθk : θ k = f := by simp [θ]
      have hθn : θ (!k) = 1 := by simp [θ]
      have hθ : ∀ l, 0 ≤ θ l ∧ θ l ≤ 1 := by
        intro l
        simp only [θ]
        split_ifs
        exacts [⟨hf0, hf1.le.trans (h k)⟩, ⟨zero_le_one, le_rfl⟩]
      have h1 : DeflatedGARP D θ := by
        refine (deflatedGARP_two D hm fun l => (hθ l).2).2 fun l h1 h2 => ?_
        have : l = k ∨ l = !k := by cases l <;> cases k <;> simp
        rcases this with rfl | rfl
        · rw [hθk] at h1
          exact hf1.not_ge h1
        · rw [Bool.not_not, hθk] at h2
          exact hf1.not_gt h2
      have h2 : deflationDistance θ = 1 - f := by
        have : ∑ l, (1 - θ l) ^ 2 = (1 - f) ^ 2 := by
          rw [Fintype.sum_bool]
          cases k <;> simp [θ]
        rw [deflationDistance, this, Real.sqrt_sq]
        linarith [h k]
      refine (csInf_le (efficientDistances_bddBelow D) ⟨θ, hθ, h1, h2.symm⟩).trans ?_
      linarith
    rcases le_total (costRatio D false) (costRatio D true) with hle | hle
    · rw [max_eq_right hle]
      exact key true hle
    · rw [max_eq_left hle]
      exact key false hle
  · refine le_csInf (claim_5_1_2_well_defined D).1 ?_
    rintro _ ⟨θ, hθ, hG, rfl⟩
    have h1 := (deflatedGARP_two D hm fun k => (hθ k).2).1 hG false
    have c0 := deflationDistance_coord θ false
    have c1 := deflationDistance_coord θ true
    have m0 := le_max_left (costRatio D false) (costRatio D true)
    have m1 := le_max_right (costRatio D false) (costRatio D true)
    by_cases h2 : costRatio D false ≤ θ false
    · have := not_lt.1 (h1 h2)
      simp only [Bool.not_false] at this
      linarith
    · linarith

/-! ### The figures, and an index of one without GARP -/

/-- Two bundles bought at prices `(1, 2)` and `(2, 1)`. -/
def crossingData (x y : Fin 2 → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 2] ![2, 1] x y (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) hx hy

/-- Both indices for two bundles at the prices `(1, 2)` and `(2, 1)` with incomes 12. -/
theorem crossing_indices {a b c d r s : ℝ} (hx : (0 : Fin 2 → ℝ) ≤ ![a, b])
    (hy : (0 : Fin 2 → ℝ) ≤ ![c, d]) (h1 : a + 2 * b = 12) (h2 : 2 * c + d = 12)
    (h3 : c + 2 * d = 12 * r) (h4 : 2 * a + b = 12 * s) (hr : r ≤ 1) (hs : s ≤ 1) :
    afriatIndex (crossingData ![a, b] ![c, d] hx hy) = max r s ∧
      varianIndex (crossingData ![a, b] ![c, d] hx hy) = 1 - max r s := by
  have e1 : costRatio (crossingData ![a, b] ![c, d] hx hy) false = r := by
    simp only [costRatio, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [h1, h3]
    ring
  have e2 : costRatio (crossingData ![a, b] ![c, d] hx hy) true = s := by
    simp only [costRatio, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [h2, h4]
    ring
  have hm : ∀ k, 0 < (crossingData ![a, b] ![c, d] hx hy).p k ⬝ᵥ
      (crossingData ![a, b] ![c, d] hx hy).x k := by
    intro k
    cases k <;> simp only [crossingData, grossPair, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hle : ∀ k, costRatio (crossingData ![a, b] ![c, d] hx hy) k ≤ 1 := by
    intro k
    cases k
    exacts [e1 ▸ hr, e2 ▸ hs]
  rw [claim_5_1_1_two _ hm hle, claim_5_1_2_two _ hm hle, e1, e2]
  exact ⟨rfl, rfl⟩

/-- Nonnegativity of explicit bundles. -/
theorem efficiency_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (0 : Fin 2 → ℝ) ≤ ![a, b] := by
  intro i
  fin_cases i
  exacts [ha, hb]

/-- **Figure 5.1** (Chambers-Echenique, p. 72), with numbers: prices `(1, 2)`, `(2, 1)`, incomes 12.
The bundles `(3, 9/2)`, `(9/2, 3)` violate GARP with index `7/8`; the bundles `(1, 11/2)`,
`(11/2, 1)` further away from the crossing of the budget lines have index `5/8`: the violation is
more severe. -/
theorem claim_5_1_1_figure_5_1 :
    afriatIndex (crossingData ![3, 9 / 2] ![9 / 2, 3]
      (efficiency_nonneg (by norm_num) (by norm_num))
      (efficiency_nonneg (by norm_num) (by norm_num))) = 7 / 8 ∧
    afriatIndex (crossingData ![1, 11 / 2] ![11 / 2, 1]
      (efficiency_nonneg (by norm_num) (by norm_num))
      (efficiency_nonneg (by norm_num) (by norm_num))) = 5 / 8 := by
  constructor
  · rw [(crossing_indices (r := 7 / 8) (s := 7 / 8) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1, max_self]
  · rw [(crossing_indices (r := 5 / 8) (s := 5 / 8) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1, max_self]

/-- The data `{(x, p), (x', p')}` of Figure 5.2, with numbers: `x = (2, 5)`, `x' = (9/2, 3)`. -/
noncomputable def figure_5_2_x : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![2, 5] ![9 / 2, 3] (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- The data `{(z, p), (x', p')}` of Figure 5.2, with numbers: `z = (1, 11/2)`, `x' = (9/2, 3)`. -/
noncomputable def figure_5_2_z : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![1, 11 / 2] ![9 / 2, 3] (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- **Figure 5.2** (Chambers-Echenique, p. 73): AEI is the same for the two violations, and so is
VEI. The index is the factor at which `x'` is on the deflated budget line of the other
observation. -/
theorem claim_5_1_3_figure_5_2_indices :
    (afriatIndex figure_5_2_x = 7 / 8 ∧ afriatIndex figure_5_2_z = 7 / 8) ∧
      varianIndex figure_5_2_x = 1 / 8 ∧ varianIndex figure_5_2_z = 1 / 8 := by
  have h1 := crossing_indices (a := 2) (b := 5) (c := 9 / 2) (d := 3) (r := 7 / 8) (s := 3 / 4)
    (efficiency_nonneg (by norm_num) (by norm_num)) (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := crossing_indices (a := 1) (b := 11 / 2) (c := 9 / 2) (d := 3) (r := 7 / 8)
    (s := 5 / 8) (efficiency_nonneg (by norm_num) (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_left (by norm_num)] at h1 h2
  refine ⟨⟨h1.1, h2.1⟩, h1.2.trans (by norm_num), h2.2.trans (by norm_num)⟩

/-- The data `x = (0, 6)` at prices `(1, 2)` and `x' = (4, 4)` at prices `(2, 1)`: `x'` is on the
budget line of `x`. -/
noncomputable def boundaryViolation : Dataset Bool (Orthant (Fin 2)) :=
  crossingData ![0, 6] ![4, 4] (efficiency_nonneg le_rfl (by norm_num))
    (efficiency_nonneg (by norm_num) (by norm_num))

/-- **An index of one does not mean GARP.** The data violate WARP, but AEI is one and VEI is zero:
after any deflation the violation disappears. The suprema and infima in the definitions are not
attained. -/
theorem claim_5_1_1_one_not_garp : ¬ boundaryViolation.WARP ∧ ¬ boundaryViolation.GARP ∧
    afriatIndex boundaryViolation = 1 ∧ varianIndex boundaryViolation = 0 ∧
    afriatIndex boundaryViolation ∉ efficientFactors boundaryViolation ∧
    varianIndex boundaryViolation ∉ efficientDistances boundaryViolation := by
  have hW : ¬ boundaryViolation.WARP := by
    intro h
    refine h false true ?_ ?_ <;>
      norm_num [boundaryViolation, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  have hG : ¬ boundaryViolation.GARP := fun h => hW h.warp
  have h1 := crossing_indices (a := 0) (b := 6) (c := 4) (d := 4) (r := 1) (s := 1 / 2)
    (efficiency_nonneg le_rfl (by norm_num)) (efficiency_nonneg (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_left (by norm_num), sub_self] at h1
  have h2 : afriatIndex boundaryViolation = 1 := h1.1
  have h3 : varianIndex boundaryViolation = 0 := h1.2
  refine ⟨hW, hG, h2, h3, ?_, ?_⟩
  · rw [h2]
    exact fun h => hG ((deflatedGARP_one _).1 h.2.2)
  · rw [h3]
    rintro ⟨θ, hθ, h, hd⟩
    refine hG ((deflatedGARP_one _).1 ?_)
    have : θ = fun _ => 1 := by
      funext k
      have := deflationDistance_coord θ k
      linarith [(hθ k).2]
    rwa [this] at h

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The smallest number of deleted observations

Chambers and Echenique, *Revealed Preference Theory*, p. 81: the measure of Houtman and Maks (1985),
the smallest number of observations one has to delete for the data to satisfy GARP.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The data without the observations in `S`. -/
def deleteObservations (D : Dataset κ (Orthant ι)) (S : Finset κ) :
    Dataset {k // k ∉ S} (Orthant ι) where
  x k := D.x k
  p k := D.p k
  mem k := D.mem k
  price_pos k := D.price_pos k

/-- The numbers of observations whose deletion can lead to GARP. -/
def deletionNumbers (D : Dataset κ (Orthant ι)) : Set ℕ :=
  {n | ∃ S : Finset κ, S.card = n ∧ (deleteObservations D S).GARP}

/-- The **Houtman-Maks measure** (p. 81). -/
noncomputable def houtmanMaks (D : Dataset κ (Orthant ι)) : ℕ := sInf (deletionNumbers D)

/-- Data with at most one observation satisfy GARP. -/
theorem deletion_garp_of_subsingleton [Subsingleton κ] (D : Dataset κ (Orthant ι)) : D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro k l _ h
  rw [Subsingleton.elim l k, Dataset.excess_self] at h
  exact h.false

/-- Deleting observations keeps GARP. -/
theorem deletion_garp {D : Dataset κ (Orthant ι)} (h : D.GARP) (S : Finset κ) :
    (deleteObservations D S).GARP :=
  AcyclicPair.of_extends h ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy⟩, fun _ _ ⟨k, hk, hy⟩ => ⟨k, hk, hy⟩⟩

/-- **The measure is well defined and attained** for finite data, and at most `K - 1`. -/
theorem claim_5_4_houtman_maks [Fintype κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    houtmanMaks D ∈ deletionNumbers D ∧ houtmanMaks D ≤ Fintype.card κ - 1 := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have h : Fintype.card κ - 1 ∈ deletionNumbers D := by
    refine ⟨Finset.univ.erase k₀, by simp, ?_⟩
    have : Subsingleton {k // k ∉ Finset.univ.erase k₀} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 = k₀ := by simpa using a.2
      have hb : b.1 = k₀ := by simpa using b.2
      rw [ha, hb]
    exact deletion_garp_of_subsingleton _
  exact ⟨Nat.sInf_mem ⟨_, h⟩, Nat.sInf_le h⟩

/-- **The measure is zero iff the data satisfy GARP.** -/
theorem claim_5_4_houtman_maks_zero [Finite κ] [Nonempty κ] (D : Dataset κ (Orthant ι)) :
    houtmanMaks D = 0 ↔ D.GARP := by
  have := Fintype.ofFinite κ
  constructor
  · intro h
    obtain ⟨S, hS, hG⟩ := (claim_5_4_houtman_maks D).1
    rw [h, Finset.card_eq_zero] at hS
    subst hS
    rw [Dataset.garp_iff_matrixGARP] at hG ⊢
    intro k l hkl hlk
    refine hG ⟨k, Finset.notMem_empty k⟩ ⟨l, Finset.notMem_empty l⟩ ?_ hlk
    exact ReflTransGen.lift (fun k => (⟨k, Finset.notMem_empty k⟩ : {k // k ∉ (∅ : Finset κ)}))
      (fun _ _ => id) _ _ hkl
  · exact fun h => Nat.le_zero.1 (Nat.sInf_le ⟨∅, Finset.card_empty, deletion_garp h ∅⟩)

/-- For two observations that violate GARP, as in Figure 5.2, the measure is one. -/
theorem claim_5_4_houtman_maks_figure_5_2 : houtmanMaks figure_5_2_x = 1 := by
  have h1 := (claim_5_4_houtman_maks figure_5_2_x).2
  have h2 : houtmanMaks figure_5_2_x ≠ 0 := by
    intro h
    have h3 := claim_5_1_1_garp_one ((claim_5_4_houtman_maks_zero _).1 h)
    rw [claim_5_1_3_figure_5_2_indices.1.1] at h3
    norm_num at h3
  rw [Fintype.card_bool] at h1
  lia

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The money pump index

Chambers and Echenique, *Revealed Preference Theory*, Section 5.1.3 (pp. 73-74): the index (5.1) of
a violation of GARP, its interpretation, and the comparison with AEI in Figure 5.2.

A violation is a cyclic sequence `k : Fin (n + 1) → κ` of observations, each revealed preferred to
the next one and at least one strictly; `l + 1` is the cyclic successor. The index lies strictly
between 0 and 1. It is an average of the numbers one minus the cost ratio of the links, weighted by
expenditures. A positive value of (5.1) for an arbitrary sequence is not a violation of GARP
(`claim_5_1_3_positive_not_violation`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι] {n : ℕ}

/-- The cyclic sequence `k` is a violation of GARP (p. 73). -/
structure IsViolation (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : Prop where
  weak : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ D.p (k l) ⬝ᵥ D.x (k l)
  strict : ∃ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) < D.p (k l) ⬝ᵥ D.x (k l)

/-- The money obtained by trading along the sequence, the numerator of (5.1). -/
def pumpedMoney (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : ℝ :=
  ∑ l, D.p (k l) ⬝ᵥ (D.x (k l) - D.x (k (l + 1)))

/-- The **money pump index** (5.1), p. 74. -/
noncomputable def moneyPumpIndex (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : ℝ :=
  pumpedMoney D k / ∑ l, D.p (k l) ⬝ᵥ D.x (k l)

/-! ### Cycles -/

/-- Going round the cycle leads from every position to every other one. -/
theorem pump_reach {R : Fin (n + 1) → Fin (n + 1) → Prop} (h : ∀ l, R l (l + 1))
    (a b : Fin (n + 1)) : ReflTransGen R a b := by
  have h1 : ReflTransGen R a (Fin.last n) := by
    induction a using Fin.reverseInduction with
    | last => exact ReflTransGen.refl
    | cast i ih => exact ReflTransGen.head (Fin.coeSucc_eq_succ (a := i) ▸ h i.castSucc) ih
  have h2 : ReflTransGen R 0 b := by
    induction b using Fin.induction with
    | zero => exact ReflTransGen.refl
    | succ i ih => exact ih.tail (Fin.coeSucc_eq_succ (a := i) ▸ h i.castSucc)
  exact (h1.tail (Fin.last_add_one n ▸ h (Fin.last n))).trans h2

/-- A cycle with a strict comparison violates GARP for a matrix. -/
theorem pump_not_matrixGARP {a : κ → κ → ℝ} {k : Fin (n + 1) → κ}
    (hw : ∀ l, a (k l) (k (l + 1)) ≤ 0) (hs : ∃ l, a (k l) (k (l + 1)) < 0) :
    ¬ MatrixGARP a := by
  obtain ⟨l, hl⟩ := hs
  intro h
  refine h (k (l + 1)) (k l) (ReflTransGen.lift k (fun a b hab => ?_) _ _
    (pump_reach (R := fun a b => b = a + 1) (fun _ => rfl) (l + 1) l)) hl
  subst hab
  exact hw a

/-- **GARP fails iff there is a cyclic sequence that violates it** (p. 73). -/
theorem claim_5_1_3_violation_iff (D : Dataset κ (Orthant ι)) :
    ¬ D.GARP ↔ ∃ (n : ℕ) (k : Fin (n + 1) → κ), IsViolation D k := by
  constructor
  · intro h
    rw [Dataset.claim_3_1_garp_iff_seq] at h
    push Not at h
    obtain ⟨L, k, hL, hw, i, hi, hne⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by lia⟩
    have hnext : ∀ l : Fin (n + 1), k ((l + 1 : Fin (n + 1)) : ℕ) = k ((l : ℕ) + 1) := by
      intro l
      rcases eq_or_ne l (Fin.last n) with rfl | hl
      · rw [Fin.last_add_one, Fin.val_zero, Fin.val_last, hL]
      · rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last l) hl)]
    refine ⟨n, fun l => k l, fun l => ?_, ⟨i, hi⟩, ?_⟩
    · rw [hnext]
      exact hw l l.2
    · rw [hnext]
      exact lt_of_le_of_ne (hw i hi) hne
  · rintro ⟨n, k, hw, hs⟩ h
    rw [Dataset.garp_iff_matrixGARP] at h
    exact pump_not_matrixGARP (fun l => Dataset.excess_nonpos_iff.2 (hw l))
      (hs.imp fun l => Dataset.excess_neg_iff.2) h

/-! ### Bounds -/

/-- The money is the total expenditure minus the total cost of the next bundles. -/
theorem pumpedMoney_eq (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) :
    pumpedMoney D k = ∑ l, D.p (k l) ⬝ᵥ D.x (k l) - ∑ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) := by
  simp only [pumpedMoney, dotProduct_sub, Finset.sum_sub_distrib]

/-- The total expenditure in a violation is positive. -/
theorem IsViolation.expenditure_pos {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < ∑ l, D.p (k l) ⬝ᵥ D.x (k l) := by
  obtain ⟨l, hl⟩ := h.strict
  exact Finset.sum_pos' (fun l _ => efficiency_cost_nonneg D _ _)
    ⟨l, Finset.mem_univ l, (efficiency_cost_nonneg D _ _).trans_lt hl⟩

/-- **The money pump** (Chambers-Echenique, p. 74): trading along a violation yields a positive
amount of money. -/
theorem claim_5_1_3_money_pump {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < pumpedMoney D k := by
  obtain ⟨l, hl⟩ := h.strict
  refine Finset.sum_pos' (fun l _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
  · rw [dotProduct_sub]
    exact sub_nonneg.2 (h.weak l)
  · rw [dotProduct_sub]
    exact sub_pos.2 hl

/-- **The index of a violation is strictly between 0 and 1** (Chambers-Echenique, p. 74: the money
as a fraction of total expenditure). -/
theorem claim_5_1_3_bounds {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < moneyPumpIndex D k ∧ moneyPumpIndex D k < 1 := by
  have hE := h.expenditure_pos
  refine ⟨div_pos (claim_5_1_3_money_pump h) hE, (div_lt_one hE).2 ?_⟩
  rw [pumpedMoney_eq, sub_lt_self_iff]
  obtain ⟨l, hl⟩ := h.strict
  refine Finset.sum_pos' (fun l _ => efficiency_cost_nonneg D _ _) ⟨l - 1, Finset.mem_univ _, ?_⟩
  rw [sub_add_cancel]
  have hne : D.x (k l) ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hl
    exact hl.not_ge (efficiency_cost_nonneg D _ _)
  have := strong_dot_lt (D.price_pos (k (l - 1))) (lt_of_le_of_ne (D.mem (k l)) hne.symm)
  rwa [dotProduct_zero] at this

/-- **The index treats all links equally** (p. 73): it lies between one minus the largest and one
minus the smallest cost ratio of the links. -/
theorem claim_5_1_3_average {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) {r s : ℝ}
    (hr : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ r * D.p (k l) ⬝ᵥ D.x (k l))
    (hs : ∀ l, s * D.p (k l) ⬝ᵥ D.x (k l) ≤ D.p (k l) ⬝ᵥ D.x (k (l + 1))) :
    1 - r ≤ moneyPumpIndex D k ∧ moneyPumpIndex D k ≤ 1 - s := by
  have hE := h.expenditure_pos
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hr l
  have h2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hs l
  rw [← Finset.mul_sum] at h1 h2
  rw [moneyPumpIndex, le_div_iff₀ hE, div_le_iff₀ hE, pumpedMoney_eq]
  constructor <;> linarith

/-- **AEI breaks a cycle at its weakest link** (Chambers-Echenique, p. 73): the index is at most the
largest cost ratio of the links of any violation. -/
theorem claim_5_1_3_weakest_link {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) {r : ℝ}
    (hr : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ r * D.p (k l) ⬝ᵥ D.x (k l)) :
    afriatIndex D ≤ r := by
  refine csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_
  by_contra hlt
  rw [not_le] at hlt
  refine pump_not_matrixGARP (k := k) (fun l => ?_) ?_ ((deflatedGARP_iff_matrix D _).1 he.2.2)
  · have := mul_le_mul_of_nonneg_right hlt.le (efficiency_cost_nonneg D (k l) (k l))
    linarith [hr l]
  · obtain ⟨l, hl⟩ := h.strict
    refine ⟨l, ?_⟩
    have := mul_lt_mul_of_pos_right hlt ((efficiency_cost_nonneg D _ _).trans_lt hl)
    linarith [hr l]

/-! ### Two observations -/

/-- The sequence of the two observations. -/
theorem pump_two (D : Dataset Bool (Orthant ι)) :
    pumpedMoney D ![false, true] = D.p false ⬝ᵥ (D.x false - D.x true) +
        D.p true ⬝ᵥ (D.x true - D.x false) ∧
      moneyPumpIndex D ![false, true] = (D.p false ⬝ᵥ (D.x false - D.x true) +
        D.p true ⬝ᵥ (D.x true - D.x false)) /
          (D.p false ⬝ᵥ D.x false + D.p true ⬝ᵥ D.x true) := by
  constructor <;> simp [moneyPumpIndex, pumpedMoney, Fin.sum_univ_two] <;> ring

/-- **The money pump for two observations** (Chambers-Echenique, p. 74). If the data violate WARP,
the outsider obtains `p · (x - x') + p' · (x' - x) > 0`, and the index is this amount as a fraction
of total expenditure. If each bundle is strictly inside the other budget, as in Figures 5.1 and 5.2,
both trades give a positive amount. -/
theorem claim_5_1_3_two (D : Dataset Bool (Orthant ι)) (h : ¬ D.WARP) :
    0 < D.p false ⬝ᵥ (D.x false - D.x true) + D.p true ⬝ᵥ (D.x true - D.x false) ∧
      0 < moneyPumpIndex D ![false, true] ∧
      ((∀ k, D.p k ⬝ᵥ D.x (!k) < D.p k ⬝ᵥ D.x k) →
        0 < D.p false ⬝ᵥ (D.x false - D.x true) ∧ 0 < D.p true ⬝ᵥ (D.x true - D.x false)) := by
  have hV : IsViolation D ![false, true] := by
    simp only [Dataset.WARP] at h
    push Not at h
    obtain ⟨k, l, h1, h2⟩ := h
    have hkl : l = !k := by
      rcases eq_or_ne k l with rfl | hne
      · exact absurd h2 (lt_irrefl _)
      · revert hne
        cases k <;> cases l <;> simp
    subst hkl
    cases k
    · refine ⟨fun l => ?_, 1, by simpa using h2⟩
      fin_cases l
      exacts [by simpa using h1, by simpa using h2.le]
    · refine ⟨fun l => ?_, 0, by simpa using h2⟩
      fin_cases l
      exacts [by simpa using h2.le, by simpa using h1]
  refine ⟨(pump_two D).1 ▸ claim_5_1_3_money_pump hV, (claim_5_1_3_bounds hV).1, fun hs => ?_⟩
  rw [dotProduct_sub, dotProduct_sub, sub_pos, sub_pos]
  exact ⟨hs false, hs true⟩

/-- **As printed, both amounts of the money pump are positive for all data that violate WARP**
(Chambers-Echenique, p. 74). That is false: one of them can be zero; only the sum is positive in
general. -/
theorem claim_5_1_3_two_printed_false : ¬ boundaryViolation.WARP ∧
    boundaryViolation.p false ⬝ᵥ (boundaryViolation.x false - boundaryViolation.x true) = 0 := by
  refine ⟨claim_5_1_1_one_not_garp.1, ?_⟩
  simp only [boundaryViolation, crossingData, grossPair, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply]
  norm_num

/-- **Figure 5.2** (Chambers-Echenique, p. 74), with the numbers of
`claim_5_1_3_figure_5_2_indices`: the index is `3/16` for `{(x, p), (x', p')}` and `1/4` for
`{(z, p), (x', p')}`, so the violation with `z` is worse, although AEI is the same. -/
theorem claim_5_1_3_figure_5_2 :
    IsViolation figure_5_2_x ![false, true] ∧ IsViolation figure_5_2_z ![false, true] ∧
    moneyPumpIndex figure_5_2_x ![false, true] = 3 / 16 ∧
    moneyPumpIndex figure_5_2_z ![false, true] = 1 / 4 ∧
    moneyPumpIndex figure_5_2_x ![false, true] < moneyPumpIndex figure_5_2_z ![false, true] ∧
    afriatIndex figure_5_2_x = afriatIndex figure_5_2_z := by
  have h1 : moneyPumpIndex figure_5_2_x ![false, true] = 3 / 16 := by
    rw [(pump_two _).2]
    simp only [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num
  have h2 : moneyPumpIndex figure_5_2_z ![false, true] = 1 / 4 := by
    rw [(pump_two _).2]
    simp only [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num
  refine ⟨⟨fun l => ?_, 0, ?_⟩, ⟨fun l => ?_, 0, ?_⟩, h1, h2, ?_, ?_⟩
  · fin_cases l <;>
      norm_num [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · norm_num [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · fin_cases l <;>
      norm_num [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · norm_num [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · rw [h1, h2]
    norm_num
  · rw [claim_5_1_3_figure_5_2_indices.1.1, claim_5_1_3_figure_5_2_indices.1.2]

/-- **A positive value of (5.1) alone does not show a violation.** For `(0, 6)` at prices `(1, 2)`
and `(1, 1)` at prices `(2, 1)` the expression is `2/5`, and the data satisfy GARP: the sequence is
not a cycle of revealed preference. -/
theorem claim_5_1_3_positive_not_violation :
    let D := crossingData ![0, 6] ![1, 1] (efficiency_nonneg le_rfl (by norm_num))
      (efficiency_nonneg zero_le_one zero_le_one)
    D.GARP ∧ moneyPumpIndex D ![false, true] = 2 / 5 := by
  intro D
  refine ⟨(theorem_3_4 D).2 fun k l => ?_, ?_⟩
  · cases k <;> cases l <;>
      norm_num [D, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · rw [(pump_two _).2]
    simp only [D, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bronars' index

Chambers and Echenique, *Revealed Preference Theory*, Section 5.2.1 (p. 75): the probability that
bundles chosen independently and uniformly at random on the budget lines violate GARP.

The uniform distribution on a budget line in `ℝⁿ` is the normalised `(n - 1)`-dimensional Hausdorff
measure of the line. With two goods it is the distribution of the bundle whose budget share of good
1 is uniform on `[0, 1]` (`claim_5_2_1_uniform_shares`), which is how the text describes the
simulation. The index is zero for nested budgets, and it is computed for two crossing budgets.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand MeasureTheory
open scoped ENNReal

variable {κ ι : Type*} [Fintype ι]

/-- The budget line: nonnegative bundles that cost exactly `m`. -/
def budgetLine (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) := {x | 0 ≤ x ∧ p ⬝ᵥ x = m}

/-- The **uniform distribution** on the budget line. -/
noncomputable abbrev budgetUniform (p : ι → ℝ) (m : ℝ) : Measure (ι → ℝ) :=
  ProbabilityTheory.cond (Measure.hausdorffMeasure ((Fintype.card ι : ℝ) - 1)) (budgetLine p m)

/-- The choices that violate GARP at the prices `p`. -/
def violatingChoices (p : κ → ι → ℝ) : Set (κ → ι → ℝ) :=
  {x | ¬ MatrixGARP fun k l => p k ⬝ᵥ (x l - x k)}

/-- **Bronars' index** (p. 75): the probability that independent uniform choices on the budget lines
violate GARP. -/
noncomputable def bronarsIndex [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) : ℝ≥0∞ :=
  Measure.pi (fun k => budgetUniform (p k) (m k)) (violatingChoices p)

/-- For a dataset, `violatingChoices` is the failure of GARP. -/
theorem power_violating_iff (D : Dataset κ (Orthant ι)) :
    D.x ∈ violatingChoices D.p ↔ ¬ D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  rfl

theorem budgetLine_measurable (p : ι → ℝ) (m : ℝ) : MeasurableSet (budgetLine p m) :=
  ((isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (continuous_const.dotProduct continuous_id) continuous_const)).measurableSet

/-- The index is a probability: at most one. -/
theorem claim_5_2_1_le_one [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) : bronarsIndex p m ≤ 1 := by
  refine (measure_mono (Set.subset_univ _)).trans ?_
  rw [Measure.pi_univ]
  exact Finset.prod_le_one fun k _ => prob_le_one

/-- Almost all choices are on the budget lines. -/
theorem power_ae_line [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) :
    ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (p k) (m k)), ∀ k, x k ∈ budgetLine (p k) (m k) :=
  ae_all_iff.2 fun k => Measure.tendsto_eval_ae_ae.eventually
    (ProbabilityTheory.ae_cond_mem (budgetLine_measurable (p k) (m k)))

/-- The dataset of choices on budget lines. -/
def lineData {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) {m : κ → ℝ} {x : κ → ι → ℝ}
    (hx : ∀ k, x k ∈ budgetLine (p k) (m k)) : Dataset κ (Orthant ι) where
  x := x
  p := p
  mem k := (hx k).1
  price_pos := hp

/-- **Bronars' index of nested budgets is zero** (Chambers-Echenique, pp. 74-75): if of any two
budgets that differ one is inside the other without reaching its budget line, the test of GARP has
no power. -/
theorem claim_5_2_1_nested_zero [Fintype κ] {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) {m : κ → ℝ}
    (h : ∀ k l, powerBudget (p k) (m k) = powerBudget (p l) (m l) ∨
      StrictlyInside (p k) (m k) (p l) (m l) ∨ StrictlyInside (p l) (m l) (p k) (m k)) :
    bronarsIndex p m = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ((power_ae_line p m).mono fun x hx => ?_)
  refine (power_violating_iff (lineData hp hx)).not.2 (not_not.2 (claim_5_2_nested _ fun k l => ?_))
  have hk : (lineData hp hx).p k ⬝ᵥ (lineData hp hx).x k = m k := (hx k).2
  have hl : (lineData hp hx).p l ⬝ᵥ (lineData hp hx).x l = m l := (hx l).2
  rw [observedBudget, observedBudget, hk, hl]
  exact h k l

/-! ### Budget shares -/

/-- The vectors of budget shares: nonnegative numbers with sum one. -/
def budgetShares (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = 1}

/-- **Bundles and budget shares** (Chambers-Echenique, p. 75): for a positive income every bundle on
the budget line comes from exactly one vector of budget shares, and every vector of shares gives a
bundle on the budget line. -/
theorem claim_5_2_1_shares {p : ι → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    (∀ s ∈ budgetShares ι, (fun i => s i * m / p i) ∈ budgetLine p m) ∧
      ∀ x ∈ budgetLine p m, ∃! s, s ∈ budgetShares ι ∧ x = fun i => s i * m / p i := by
  constructor
  · rintro s ⟨h0, h1⟩
    refine ⟨fun i => div_nonneg (mul_nonneg (h0 i) hm.le) (hp i).le, ?_⟩
    have : ∀ i, p i * (s i * m / p i) = s i * m := fun i => mul_div_cancel₀ _ (hp i).ne'
    simp only [dotProduct, this, ← Finset.sum_mul, h1, one_mul]
  · rintro x ⟨h0, h1⟩
    refine ⟨fun i => p i * x i / m, ⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · exact div_nonneg (mul_nonneg (hp i).le (h0 i)) hm.le
    · rw [← Finset.sum_div]
      exact (congrArg (· / m) h1).trans (div_self hm.ne')
    · funext i
      have := (hp i).ne'
      field_simp
    · rintro s ⟨-, rfl⟩
      funext i
      have := (hp i).ne'
      field_simp

/-- **The second method** (Chambers-Echenique, p. 75): the numbers `θ_l z_l / ∑ θ_h z_h` are budget
shares if `θ`, `z` are nonnegative and the sum is positive. -/
theorem claim_5_2_1_second_method {θ z : ι → ℝ} (hθ : 0 ≤ θ) (hz : 0 ≤ z)
    (h : 0 < ∑ i, θ i * z i) : (fun l => θ l * z l / ∑ i, θ i * z i) ∈ budgetShares ι :=
  ⟨fun l => div_nonneg (mul_nonneg (hθ l) (hz l)) h.le, by
    rw [← Finset.sum_div, div_self h.ne']⟩

/-! ### Two goods -/

/-- The bundle with budget share `s` of good 1. -/
noncomputable def shareBundle (p : Fin 2 → ℝ) (m s : ℝ) : Fin 2 → ℝ :=
  ![s * m / p 0, (1 - s) * m / p 1]

theorem shareBundle_eq (p : Fin 2 → ℝ) (m s : ℝ) :
    shareBundle p m s = AffineMap.lineMap (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] s := by
  funext i
  fin_cases i <;> simp [shareBundle, AffineMap.lineMap_apply] <;> ring

/-- The budget line is the segment of the bundles with shares in `[0, 1]`. -/
theorem budgetLine_eq_image {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    budgetLine p m = shareBundle p m '' Set.Icc 0 1 := by
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    rw [dotProduct, Fin.sum_univ_two] at hc
    have a0 : 0 ≤ p 0 * x 0 := mul_nonneg (hp 0).le (hx 0)
    have a1 : 0 ≤ p 1 * x 1 := mul_nonneg (hp 1).le (hx 1)
    refine ⟨p 0 * x 0 / m, ⟨div_nonneg a0 hm.le, (div_le_one hm).2 (by linarith)⟩, ?_⟩
    have e0 : p 0 * x 0 / m * m / p 0 = x 0 := by field_simp
    have e1 : (1 - p 0 * x 0 / m) * m / p 1 = x 1 := by
      rw [sub_mul, div_mul_cancel₀ _ hm.ne', one_mul, div_eq_iff h1]
      linarith
    funext i
    fin_cases i
    exacts [e0, e1]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact div_nonneg (mul_nonneg hs0 hm.le) (hp 0).le
      · exact div_nonneg (mul_nonneg (sub_nonneg.2 hs1) hm.le) (hp 1).le
    · simp only [shareBundle, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      ring

/-- **Uniform choice on the budget line is a uniform budget share** (Chambers-Echenique, p. 75), for
two goods: the probability of a set of bundles is the length of the set of shares in `[0, 1]` whose
bundle is in it. -/
theorem claim_5_2_1_uniform_shares {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m)
    (A : Set (Fin 2 → ℝ)) :
    budgetUniform p m A = volume (Set.Icc 0 1 ∩ shareBundle p m ⁻¹' A) := by
  have hdim : ((Fintype.card (Fin 2) : ℝ) - 1) = 1 := by norm_num
  have himage : ∀ s : Set ℝ, Measure.hausdorffMeasure 1 (shareBundle p m '' s) =
      nndist (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] • volume s := by
    intro s
    rw [← hausdorffMeasure_real, ← hausdorffMeasure_lineMap_image]
    exact congrArg _ (Set.image_congr fun s _ => shareBundle_eq p m s)
  have hne : (nndist (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, ne_eq, nndist_eq_zero]
    intro h
    have := congrFun h 0
    simp only [Matrix.cons_val_zero] at this
    exact (div_pos hm (hp 0)).ne this
  rw [ProbabilityTheory.cond_apply (budgetLine_measurable p m), hdim, budgetLine_eq_image hp hm,
    ← Set.image_inter_preimage, himage, himage, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc,
    ENNReal.inv_mul_cancel hne ENNReal.coe_ne_top, one_mul]

/-- The uniform distribution on a budget line of two goods is a probability measure. -/
theorem budgetUniform_univ {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    budgetUniform p m Set.univ = 1 := by
  rw [claim_5_2_1_uniform_shares hp hm, Set.preimage_univ, Set.inter_univ, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]

/-- Almost all bundles on a budget line of two goods are strictly positive. -/
theorem power_ae_pos {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ x ∂budgetUniform p m, ∀ i, 0 < x i := by
  rw [ae_iff, claim_5_2_1_uniform_shares hp hm]
  refine measure_mono_null (t := {0, 1}) ?_ ((Set.toFinite _).measure_zero _)
  rintro s ⟨⟨h0, h1⟩, h⟩
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  refine h fun i => ?_
  fin_cases i
  · exact div_pos (mul_pos (lt_of_le_of_ne h0 (Ne.symm hne.1)) hm) (hp 0)
  · exact div_pos (mul_pos (sub_pos.2 (lt_of_le_of_ne h1 hne.2)) hm) (hp 1)

/-- **Two goods: nested budgets in the weak sense.** Even if nested budget lines meet on an axis,
where the printed claim of p. 71 fails, violations of GARP have probability zero. -/
theorem claim_5_2_1_nested_two_goods [Fintype κ] {p : κ → Fin 2 → ℝ} (hp : ∀ k i, 0 < p k i)
    {m : κ → ℝ} (hm : ∀ k, 0 < m k)
    (h : ∀ k l, powerBudget (p k) (m k) ⊆ powerBudget (p l) (m l) ∨
      powerBudget (p l) (m l) ⊆ powerBudget (p k) (m k)) : bronarsIndex p m = 0 := by
  have hpos : ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (p k) (m k)), ∀ k i, 0 < x k i :=
    ae_all_iff.2 fun k => (Measure.tendsto_eval_ae_ae (i := k)
      (μ := fun k => budgetUniform (p k) (m k))).eventually (power_ae_pos (hp k) (hm k))
  refine measure_eq_zero_iff_ae_notMem.2 (((power_ae_line p m).and hpos).mono fun x ⟨hx, hx0⟩ => ?_)
  refine (power_violating_iff (lineData hp hx)).not.2
    (not_not.2 (claim_5_2_nested_interior _ hx0 fun k l => ?_))
  have hk : (lineData hp hx).p k ⬝ᵥ (lineData hp hx).x k = m k := (hx k).2
  have hl : (lineData hp hx).p l ⬝ᵥ (lineData hp hx).x l = m l := (hx l).2
  rw [observedBudget, observedBudget, hk, hl]
  exact h k l

/-- The prices `(1, 2)` and `(2, 1)`. -/
def crossingPrices (k : Bool) : Fin 2 → ℝ := if k then ![2, 1] else ![1, 2]

/-- **Bronars' index of two crossing budgets**: for the prices `(1, 2)`, `(2, 1)` and incomes 12 it
is exactly `1/9`. A violation needs a share of good 1 of at most one third in the first budget and
at least two thirds in the second. -/
theorem claim_5_2_1_crossing : bronarsIndex crossingPrices (fun _ => 12) = 1 / 9 := by
  have hp : ∀ k i, 0 < crossingPrices k i := by
    intro k i
    cases k <;> fin_cases i <;> norm_num [crossingPrices]
  let A : Bool → Set (Fin 2 → ℝ) := fun k => {x | crossingPrices (!k) ⬝ᵥ x ≤ 12}
  have hA : ∀ k, budgetUniform (crossingPrices k) 12 (A k) = ENNReal.ofReal (1 / 3) := by
    intro k
    rw [claim_5_2_1_uniform_shares (hp k) (by norm_num)]
    cases k
    · have : Set.Icc 0 1 ∩ shareBundle (crossingPrices false) 12 ⁻¹' A false =
          Set.Icc (0 : ℝ) (1 / 3) := by
        ext s
        simp only [A, crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_inter_iff,
          Set.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq]
        norm_num
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩
          exact ⟨h0, by linarith⟩
        · rintro ⟨h0, h1⟩
          exact ⟨⟨h0, by linarith⟩, by linarith⟩
      rw [this, Real.volume_Icc, sub_zero]
    · have : Set.Icc 0 1 ∩ shareBundle (crossingPrices true) 12 ⁻¹' A true =
          Set.Icc (2 / 3 : ℝ) 1 := by
        ext s
        simp only [A, crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_inter_iff,
          Set.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq]
        norm_num
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩
          exact ⟨by linarith, h1⟩
        · rintro ⟨h0, h1⟩
          exact ⟨⟨by linarith, h1⟩, by linarith⟩
      rw [this, Real.volume_Icc]
      norm_num
  -- the crossing point has probability zero
  have hnull : ∀ᵐ x ∂budgetUniform (crossingPrices false) 12, crossingPrices true ⬝ᵥ x ≠ 12 := by
    rw [ae_iff, claim_5_2_1_uniform_shares (hp false) (by norm_num)]
    refine measure_mono_null (t := {1 / 3}) ?_ (measure_singleton _)
    rintro s ⟨-, h⟩
    simp only [crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_preimage,
      Set.mem_ofPred_eq, not_not] at h
    norm_num at h
    rw [Set.mem_singleton_iff]
    linarith
  have hnull' : ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (crossingPrices k) 12),
      crossingPrices true ⬝ᵥ x false ≠ 12 :=
    (Measure.tendsto_eval_ae_ae (i := false)
      (μ := fun k => budgetUniform (crossingPrices k) 12)).eventually hnull
  have hset : violatingChoices crossingPrices
      =ᵐ[Measure.pi fun k => budgetUniform (crossingPrices k) 12] Set.univ.pi A := by
    refine Filter.eventuallyEqSet_iff.2 (((power_ae_line crossingPrices fun _ => 12).and
      hnull').mono fun x ⟨hx, hne⟩ => ?_)
    have hc : ∀ k, crossingPrices k ⬝ᵥ x k = 12 := fun k => (hx k).2
    rw [violatingChoices, Set.mem_ofPred_eq, matrixGARP_bool _ fun k => by simp]
    simp only [dotProduct_sub, hc, sub_nonpos, sub_neg, Set.mem_pi, Set.mem_univ, true_implies, A,
      Set.mem_ofPred_eq, Bool.forall_bool, Bool.not_false, Bool.not_true]
    constructor
    · intro h
      by_contra hc
      refine h ⟨fun h1 h2 => hc ⟨h2.le, h1⟩, fun h1 h2 => hc ⟨h1, h2.le⟩⟩
    · rintro ⟨h1, h2⟩ ⟨h3, -⟩
      exact h3 h2 (lt_of_le_of_ne h1 hne)
  rw [bronarsIndex, measure_congr hset, Measure.pi_pi, Fintype.prod_bool, hA, hA,
    ← ENNReal.ofReal_mul (by norm_num), show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
  norm_num

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Engel curve correction

Chambers and Echenique, *Revealed Preference Theory*, Section 5.2.2 (pp. 76-77): Engel curves with
normal demand, the adjusted sequence for a distinguished element, and Proposition 5.1.

The sequence is `k 0, …, k N` (the book's `k_1, …, k_L`, with `N = L - 1`), the distinguished
position is `l ≤ N`. An adjustment is the sequence `m` of incomes; the adjusted bundles are
`e (k j) (m j)`. The equations of the text have a unique solution
(`claim_5_2_2_adjustment_unique`), because Engel curves with normal demand are continuous
(`claim_5_2_2_continuous`). The book states Proposition 5.1 for the last element of the sequence;
it is proved here for every distinguished element (`proposition_5_1_any`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι : Type*} [Fintype ι]

/-- An **Engel curve** for prices `p` through the observed bundle `x`, with normal demand (the
three properties of p. 76), on nonnegative incomes. -/
structure IsEngelCurve (p x : ι → ℝ) (e : ℝ → ι → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ y → 0 ≤ e y
  observed : e (p ⬝ᵥ x) = x
  normal : ∀ y y', 0 ≤ y → y ≤ y' → e y ≤ e y'
  budget : ∀ y, 0 ≤ y → p ⬝ᵥ e y = y

/-- An instance: the ray through a bundle with positive expenditure. -/
theorem isEngelCurve_ray {p x : ι → ℝ} (hx : 0 ≤ x) (h : 0 < p ⬝ᵥ x) :
    IsEngelCurve p x fun y => (y / p ⬝ᵥ x) • x where
  nonneg _ hy := smul_nonneg (div_nonneg hy h.le) hx
  observed := by rw [div_self h.ne', one_smul]
  normal _ _ _ hle := smul_le_smul_of_nonneg_right (div_le_div_of_nonneg_right hle h.le) hx
  budget y _ := by rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']

/-! ### Continuity and the income equation -/

/-- **Continuity is implied by normality** (Chambers-Echenique, p. 76): the demand for each good is
even Lipschitz in income. -/
theorem claim_5_2_2_continuous {p x : ι → ℝ} (hp : ∀ i, 0 < p i) {e : ℝ → ι → ℝ}
    (he : IsEngelCurve p x e) : ContinuousOn e (Set.Ici 0) := by
  refine continuousOn_pi.2 fun i => ?_
  have key : ∀ y y', 0 ≤ y → y ≤ y' → |e y i - e y' i| ≤ (p i)⁻¹ * |y - y'| := by
    intro y y' hy hle
    have h1 : p ⬝ᵥ (e y' - e y) = y' - y := by
      rw [dotProduct_sub, he.budget y hy, he.budget y' (hy.trans hle)]
    have h2 : p i * (e y' i - e y i) ≤ p ⬝ᵥ (e y' - e y) :=
      Finset.single_le_sum (f := fun i => p i * (e y' - e y) i)
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (he.normal y y' hy hle j)))
        (Finset.mem_univ i)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (he.normal y y' hy hle i)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hle), ← h1, le_inv_mul_iff₀ (hp i)]
    exact h2
  have hlip : LipschitzOnWith (Real.toNNReal (p i)⁻¹) (fun y => e y i) (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 (hp i)).le]
    rcases le_total y y' with h | h
    · exact key y y' hy h
    · rw [abs_sub_comm, abs_sub_comm y]
      exact key y' y hy' h
  exact hlip.continuousOn

/-- The cost at other prices `q` of the bundles of an Engel curve is strictly increasing. -/
theorem engel_cost_strictMono {p q x : ι → ℝ} (hq : ∀ i, 0 < q i) {e : ℝ → ι → ℝ}
    (he : IsEngelCurve p x e) {y y' : ℝ} (hy : 0 ≤ y) (hlt : y < y') : q ⬝ᵥ e y < q ⬝ᵥ e y' := by
  refine strong_dot_lt hq (lt_of_le_of_ne (he.normal y y' hy hlt.le) fun h => ?_)
  have h1 := he.budget y hy
  rw [h, he.budget y' (hy.trans hlt.le)] at h1
  exact hlt.ne' h1

/-- **The income equation has exactly one solution** (Chambers-Echenique, p. 76): for prices `q` and
an amount `c ≥ 0` there is exactly one income at which the bundle of the Engel curve costs `c` at
the prices `q`. -/
theorem claim_5_2_2_income_equation {p q x : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {e : ℝ → ι → ℝ} (he : IsEngelCurve p x e) {c : ℝ} (hc : 0 ≤ c) :
    ∃! m, 0 ≤ m ∧ q ⬝ᵥ e m = c := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := he.budget 1 zero_le_one
    simp [dotProduct] at this
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => q i / p i
  have hγ : 0 < q i₀ / p i₀ := div_pos (hq _) (hp _)
  have hbig : ∀ m, 0 ≤ m → q i₀ / p i₀ * m ≤ q ⬝ᵥ e m := by
    intro m hm
    have h1 : q i₀ / p i₀ * m = ∑ i, q i₀ / p i₀ * (p i * e m i) := by
      rw [← Finset.mul_sum]
      exact congrArg _ (he.budget m hm).symm
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hp i)).1 (hi₀ i)) (he.nonneg m hm i)
  have hzero : e 0 = 0 := by
    by_contra h
    have h1 := strong_dot_lt hp (lt_of_le_of_ne (he.nonneg 0 le_rfl) (Ne.symm h))
    rw [dotProduct_zero, he.budget 0 le_rfl] at h1
    exact h1.false
  have hM : 0 ≤ c / (q i₀ / p i₀) := div_nonneg hc hγ.le
  have hcont : ContinuousOn (fun m => q ⬝ᵥ e m) (Set.Icc 0 (c / (q i₀ / p i₀))) := by
    have h1 := continuousOn_pi.1 ((claim_5_2_2_continuous hp he).mono
      (fun _ h => h.1 : Set.Icc 0 (c / (q i₀ / p i₀)) ⊆ Set.Ici 0))
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h1 i)
  have hmem : c ∈ Set.Icc (q ⬝ᵥ e 0) (q ⬝ᵥ e (c / (q i₀ / p i₀))) := by
    refine ⟨by simpa [hzero] using hc, ?_⟩
    have := hbig _ hM
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc hM hcont hmem
  refine ⟨m, ⟨hm.1, hmc⟩, fun m' ⟨h0, h1⟩ => ?_⟩
  simp only at hmc
  rcases lt_trichotomy m m' with h | h | h
  · have := engel_cost_strictMono hq he hm.1 h
    linarith
  · exact h.symm
  · have := engel_cost_strictMono hq he h0 h
    linarith

/-! ### The adjusted sequence -/

variable (D : Dataset κ (Orthant ι)) (e : κ → ℝ → ι → ℝ) (k : ℕ → κ) (N l : ℕ)

/-- The incomes `m 0, …, m N` of the adjusted sequence when position `l` is distinguished
(pp. 76-77). The distinguished income is the observed one. Before `l`, the income is the cost of the
next adjusted bundle; after `l`, the previous adjusted bundle costs as much as the present one at
the previous prices. -/
structure IsAdjustment (m : ℕ → ℝ) : Prop where
  nonneg : ∀ j ≤ N, 0 ≤ m j
  base : m l = D.p (k l) ⬝ᵥ D.x (k l)
  before : ∀ j < l, m j = D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1))
  after : ∀ j, l ≤ j → j < N →
    D.p (k j) ⬝ᵥ e (k j) (m j) = D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1))

variable {D e k N l}

/-- **The adjusted sequence exists and is unique** (Chambers-Echenique, pp. 76-77). -/
theorem claim_5_2_2_adjustment_unique (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N) :
    ∃ m, IsAdjustment D e k N l m ∧
      ∀ m', IsAdjustment D e k N l m' → ∀ j ≤ N, m' j = m j := by
  have hcost : ∀ (q y : ι → ℝ), (∀ i, 0 < q i) → 0 ≤ y → 0 ≤ q ⬝ᵥ y := fun q y hq hy =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (hy i)
  have hm0 : 0 ≤ D.p (k l) ⬝ᵥ D.x (k l) := hcost _ _ (D.price_pos _) (D.mem _)
  -- the income after position `l + i`
  have hsol : ∀ (a b : κ) (y : ℝ), ∃ m, 0 ≤ y →
      0 ≤ m ∧ D.p a ⬝ᵥ e a y = D.p a ⬝ᵥ e b m := by
    intro a b y
    by_cases hy : 0 ≤ y
    · obtain ⟨m, ⟨h0, h1⟩, -⟩ := claim_5_2_2_income_equation (D.price_pos b) (D.price_pos a) (he b)
        (hcost _ _ (D.price_pos a) ((he a).nonneg y hy))
      exact ⟨m, fun _ => ⟨h0, h1.symm⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose sol hsol using hsol
  let bwd : ℕ → ℝ := fun i => Nat.rec (D.p (k l) ⬝ᵥ D.x (k l))
    (fun i r => D.p (k (l - (i + 1))) ⬝ᵥ e (k (l - i)) r) i
  let fwd : ℕ → ℝ := fun i => Nat.rec (D.p (k l) ⬝ᵥ D.x (k l))
    (fun i r => sol (k (l + i)) (k (l + (i + 1))) r) i
  have hb0 : ∀ i, 0 ≤ bwd i := by
    intro i
    induction i with
    | zero => exact hm0
    | succ i ih => exact hcost _ _ (D.price_pos _) ((he _).nonneg _ ih)
  have hf0 : ∀ i, 0 ≤ fwd i := by
    intro i
    induction i with
    | zero => exact hm0
    | succ i ih => exact (hsol _ _ _ ih).1
  let m : ℕ → ℝ := fun j => if j ≤ l then bwd (l - j) else fwd (j - l)
  have hmb : ∀ j, j ≤ l → m j = bwd (l - j) := fun j hj => by simp only [m, hj, ↓reduceIte]
  have hmf : ∀ j, l ≤ j → m j = fwd (j - l) := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · simp only [m, le_refl, ↓reduceIte, Nat.sub_self]
      rfl
    · have : ¬ j ≤ l := by lia
      simp only [m, this, ↓reduceIte]
  have hadj : IsAdjustment D e k N l m := by
    refine ⟨fun j _ => ?_, ?_, fun j hj => ?_, fun j hj _ => ?_⟩
    · rcases le_total j l with h | h
      · rw [hmb j h]; exact hb0 _
      · rw [hmf j h]; exact hf0 _
    · rw [hmb l le_rfl, Nat.sub_self]
      rfl
    · obtain ⟨i, rfl⟩ : ∃ i, l = j + 1 + i := ⟨l - (j + 1), by lia⟩
      rw [hmb j (by lia), hmb (j + 1) (by lia), show j + 1 + i - j = i + 1 by lia,
        show j + 1 + i - (j + 1) = i by lia]
      change D.p (k (j + 1 + i - (i + 1))) ⬝ᵥ e (k (j + 1 + i - i)) (bwd i) = _
      rw [show j + 1 + i - (i + 1) = j by lia, show j + 1 + i - i = j + 1 by lia]
    · obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
      rw [hmf (l + i) (by lia), hmf (l + i + 1) (by lia), show l + i - l = i by lia,
        show l + i + 1 - l = i + 1 by lia]
      exact (hsol (k (l + i)) (k (l + (i + 1))) (fwd i) (hf0 i)).2
  refine ⟨m, hadj, fun m' h' j hj => ?_⟩
  rcases le_total j l with h | h
  · obtain ⟨i, hi⟩ : ∃ i, j + i = l := ⟨l - j, by lia⟩
    clear hj
    induction i generalizing j with
    | zero =>
      obtain rfl : j = l := by lia
      rw [h'.base, hadj.base]
    | succ i ih =>
      rw [h'.before j (by lia), hadj.before j (by lia), ih (j + 1) (by lia) (by lia)]
  · obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
    induction i with
    | zero => rw [add_zero, h'.base, hadj.base]
    | succ i ih =>
      have h1 := ih (by lia) (by lia)
      have h2 := h'.after (l + i) (by lia) (by lia)
      have h3 := hadj.after (l + i) (by lia) (by lia)
      rw [h1] at h2
      exact (claim_5_2_2_income_equation (D.price_pos (k (l + i + 1))) (D.price_pos (k (l + i)))
        (he _) (hcost _ _ (D.price_pos _) ((he _).nonneg _ (hadj.nonneg (l + i) (by lia))))).unique
          ⟨h'.nonneg _ hj, h2.symm⟩ ⟨hadj.nonneg _ hj, h3.symm⟩

/-- The adjusted bundle at the distinguished position is the observed one. -/
theorem IsAdjustment.distinguished (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) {m : ℕ → ℝ}
    (hm : IsAdjustment D e k N l m) : e (k l) (m l) = D.x (k l) := by
  rw [hm.base, (he _).observed]

/-- **The adjusted sequence is a chain of revealed preference** (Chambers-Echenique, pp. 76-77):
every adjusted bundle costs exactly as much as the next one at its own prices, so that
`x̂ 0 ≽ᴿ x̂ 1 ≽ᴿ ⋯ ≽ᴿ x̂ N`. This holds for all sequences. -/
theorem claim_5_2_2_chain (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m) {j : ℕ} (hj : j < N) :
    D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) = D.p (k j) ⬝ᵥ e (k j) (m j) := by
  rcases lt_or_ge j l with h | h
  · rw [← hm.before j h, (he _).budget _ (hm.nonneg j (by lia))]
  · exact (hm.after j h hj).symm

/-! ### Proposition 5.1 -/

/-- Along a chain of revealed preference the adjustment lowers the incomes before the distinguished
position (the induction in the proof of Proposition 5.1). -/
theorem engel_income_before (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j)) {j : ℕ} (hj : j ≤ l) :
    m j ≤ D.p (k j) ⬝ᵥ D.x (k j) := by
  obtain ⟨i, hi⟩ : ∃ i, j + i = l := ⟨l - j, by lia⟩
  induction i generalizing j with
  | zero =>
    obtain rfl : j = l := by lia
    exact hm.base.le
  | succ i ih =>
    have h1 := ih (j := j + 1) (by lia) (by lia)
    have h2 := (he (k (j + 1))).normal _ _ (hm.nonneg (j + 1) (by lia)) h1
    rw [(he _).observed] at h2
    rw [hm.before j (by lia)]
    exact (strong_dot_le (D.price_pos _) h2).trans (hR j (by lia))

/-- Along a chain of revealed preference the adjustment raises the incomes after the distinguished
position. -/
theorem engel_income_after (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j)) {j : ℕ} (hj : l ≤ j)
    (hjN : j ≤ N) : D.p (k j) ⬝ᵥ D.x (k j) ≤ m j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
  induction i with
  | zero => exact hm.base.ge
  | succ i ih =>
    rw [show l + (i + 1) = l + i + 1 from rfl] at hjN ⊢
    have h1 := ih (by lia) (by lia)
    by_contra hlt
    rw [not_le] at hlt
    have h2 := engel_cost_strictMono (D.price_pos (k (l + i))) (he (k (l + i + 1)))
      (hm.nonneg _ hjN) hlt
    rw [← hm.after (l + i) (by lia) (by lia), (he _).budget _ (hm.nonneg _ (by lia)),
      (he _).observed] at h2
    linarith [hR (l + i) (by lia)]

/-- **Proposition 5.1 for every distinguished element.** A cycle
`x^{k_0} ≽ᴿ ⋯ ≽ᴿ x^{k_N} ≻ᴿ x^{k_0}` stays one after the adjustment. -/
theorem proposition_5_1_any (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) :
    (∀ j < N, D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) ≤ D.p (k j) ⬝ᵥ e (k j) (m j)) ∧
      D.p (k N) ⬝ᵥ e (k 0) (m 0) < D.p (k N) ⬝ᵥ e (k N) (m N) := by
  refine ⟨fun j hj => (claim_5_2_2_chain he hm hj).le, ?_⟩
  have h1 := (he (k 0)).normal _ _ (hm.nonneg 0 (Nat.zero_le _))
    (engel_income_before he hl hm hR (Nat.zero_le l))
  rw [(he _).observed] at h1
  rw [(he (k N)).budget _ (hm.nonneg N le_rfl)]
  exact ((strong_dot_le (D.price_pos _) h1).trans_lt hP).trans_le
    (engel_income_after he hm hR hl le_rfl)

/-- **Proposition 5.1** (Chambers-Echenique, p. 77): if `x^{k_0} ≽ᴿ ⋯ ≽ᴿ x^{k_N} ≻ᴿ x^{k_0}` and
the last element is distinguished, then the adjusted sequence satisfies
`x̂^{k_0} ≽ᴿ ⋯ ≽ᴿ x̂^{k_N} ≻ᴿ x̂^{k_0}`. As in the proof of the book, the last bundle is not
changed and no income is raised. -/
theorem proposition_5_1 (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N N m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) :
    (∀ j < N, D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) ≤ D.p (k j) ⬝ᵥ e (k j) (m j)) ∧
      D.p (k N) ⬝ᵥ e (k 0) (m 0) < D.p (k N) ⬝ᵥ e (k N) (m N) ∧
      e (k N) (m N) = D.x (k N) ∧ ∀ j ≤ N, m j ≤ D.p (k j) ⬝ᵥ D.x (k j) :=
  have h := proposition_5_1_any he le_rfl hm hR hP
  ⟨h.1, h.2, hm.distinguished he, fun _ => engel_income_before he le_rfl hm hR⟩

/-- The adjusted sequence as a dataset: the adjusted bundles at the observed prices. -/
def adjustedData (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) {m : ℕ → ℝ}
    (hm : IsAdjustment D e k N l m) : Dataset (Fin (N + 1)) (Orthant ι) where
  x j := e (k j) (m j)
  p j := D.p (k j)
  mem _ := (he _).nonneg _ (hm.nonneg _ (Nat.lt_succ_iff.1 (Fin.is_lt _)))
  price_pos _ := D.price_pos _

/-- **The construction never eliminates a violation of GARP** (Chambers-Echenique, p. 77): if the
sequence violates GARP, the adjusted data violate GARP. -/
theorem claim_5_2_2_never_eliminates (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) : ¬ (adjustedData he hm).GARP := by
  obtain ⟨h1, h2⟩ := proposition_5_1_any he hl hm hR hP
  rw [Dataset.GARP, claim_1_3_acyclic_iff_no_cycle, not_not]
  exact ⟨N + 1, fun j => e (k j) (m j), by lia,
    fun j hj => ⟨⟨j, by lia⟩, rfl, h1 j (by lia)⟩, ⟨N, by lia⟩, rfl, h2⟩

/-! ### The example of Figure 5.3 -/

/-- The nested data of Figure 5.3(a), with numbers: `(2, 5)` at prices `(1, 2)` and `(15, 6)` at
prices `(2, 1)`; the incomes are 12 and 36. -/
def nestedData : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 2] ![2, 1] ![2, 5] ![15, 6] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-- **Figure 5.3** (Chambers-Echenique, pp. 74-76): the choices at the nested budgets satisfy GARP,
but the choices adjusted along the Engel curves through the observed bundles violate it. The
correction can therefore reveal a violation, and by Proposition 5.1 it never removes one. -/
theorem claim_5_2_2_figure_5_3 : nestedData.GARP ∧
    ∃ (e : Bool → ℝ → Fin 2 → ℝ)
      (he : ∀ k, IsEngelCurve (nestedData.p k) (nestedData.x k) (e k)) (k : ℕ → Bool) (m : ℕ → ℝ)
      (hm : IsAdjustment nestedData e k 1 1 m), ¬ (adjustedData he hm).WARP := by
  have hf : nestedData.p false ⬝ᵥ nestedData.x false = 12 := by
    norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
  have ht : nestedData.p true ⬝ᵥ nestedData.x true = 36 := by
    norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
  constructor
  · refine claim_5_2_nested _ fun k l => ?_
    cases k <;> cases l
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      rw [hf, ht]
      exact claim_5_2_nested_instance
    · refine Or.inr (Or.inr ?_)
      rw [hf, ht]
      exact claim_5_2_nested_instance
    · exact Or.inl rfl
  · have he : ∀ k, IsEngelCurve (nestedData.p k) (nestedData.x k)
        ((fun k y => (y / nestedData.p k ⬝ᵥ nestedData.x k) • nestedData.x k) k) := by
      intro k
      refine isEngelCurve_ray (nestedData.mem k) ?_
      cases k
      · rw [hf]; norm_num
      · rw [ht]; norm_num
    obtain ⟨m, hm, -⟩ := claim_5_2_2_adjustment_unique (k := fun j => decide (j = 1)) (N := 1)
      (l := 1) he le_rfl
    refine ⟨_, he, _, m, hm, fun hW => ?_⟩
    have h1 : m 1 = 36 := by rw [hm.base]; exact ht
    have h0 : m 0 = 27 := by
      rw [hm.before 0 one_pos, h1]
      norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
    refine hW 0 1 ?_ ?_
    · norm_num [adjustedData, h0, h1, nestedData, grossPair, dotProduct, Fin.sum_univ_two]
    · norm_num [adjustedData, h0, h1, nestedData, grossPair, dotProduct, Fin.sum_univ_two]

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cost minimization

Chambers and Echenique, *Revealed Preference Theory*, §6.1 (pp. 83-85) and p. 93: input-output
datasets, cost rationalization and Theorem 6.1, with the Afriat numbers ordered like the outputs,
and the case of a production function that is only weakly increasing.

A production function is a function `f` on all of `ι → ℝ` of which only the values on the
nonnegative orthant `Set.Ici 0` matter: every property is required there only. "Monotonic" is
proved in the strong sense `StrictMonoOn`, as in the book's proof. The book's proof takes the Afriat
numbers from the recursion of §3.1.2; here they are given by a formula, `cost_numbers`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

/-- An **input-output dataset** (Chambers-Echenique, p. 83): outputs `y k` of any sign, nonnegative
input vectors `x k` and strictly positive input prices `p k`. -/
structure InputOutputData (κ ι : Type*) where
  /-- the observed outputs -/
  y : κ → ℝ
  /-- the observed inputs -/
  x : κ → ι → ℝ
  /-- the observed input prices -/
  p : κ → ι → ℝ
  input_nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-! ### Preliminaries -/

theorem cost_dot_lt {ι : Type*} [Fintype ι] {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x < y) :
    p ⬝ᵥ x < p ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hp i)⟩

theorem cost_dot_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x ≤ y) :
    p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j).le

/-- A nonzero input vector has a strictly positive cost. -/
theorem cost_dot_pos {ι : Type*} [Fintype ι] {p x : ι → ℝ} (hp : ∀ i, 0 < p i) (hx : 0 ≤ x)
    (h : x ≠ 0) : 0 < p ⬝ᵥ x := by
  have := cost_dot_lt hp (lt_of_le_of_ne hx (Ne.symm h))
  rwa [dotProduct_zero] at this

/-- **Afriat numbers ordered like given outputs.** If `a k j ≥ 0` whenever `y k ≤ y j` and
`a k j > 0` whenever `y k < y j`, the Afriat inequalities of `a` have a strictly positive solution
in which `U` is ordered exactly like `y`; in particular equal outputs have equal numbers `U`. With
`r k` the number of observations of higher output, `U k = B - C ^ r k` and `lam k = L * C ^ r k` for
large constants. -/
theorem cost_numbers {κ : Type*} [Finite κ] {a : κ → κ → ℝ} {y : κ → ℝ}
    (h0 : ∀ k j, y k ≤ y j → 0 ≤ a k j) (h1 : ∀ k j, y k < y j → 0 < a k j) :
    ∃ U lam : κ → ℝ, AfriatNumbers a U lam ∧ (∀ j k, y j ≤ y k → U j ≤ U k) ∧
      ∀ j k, y j < y k → U j < U k := by
  classical
  cases nonempty_fintype κ
  let r : κ → ℕ := fun k => (Finset.univ.filter fun j => y k < y j).card
  have hr : ∀ j k, y j ≤ y k → r k ≤ r j := fun j k h => Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h.trans_lt hi
  have hr' : ∀ j k, y j < y k → r k < r j := fun j k h => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨k, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h.trans hi
    · simpa using h
    · simp
  let v : κ × κ → ℝ := fun e => if 0 < a e.1 e.2 then (a e.1 e.2)⁻¹ else 0
  have hv : ∀ e, 0 ≤ v e := fun e => by
    simp only [v]
    split_ifs with h
    · exact (inv_pos.2 h).le
    · exact le_rfl
  let S : ℝ := ∑ e, v e
  let M : ℝ := ∑ e : κ × κ, |a e.1 e.2|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => hv e
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
  have hS : ∀ k j, 0 < a k j → 1 ≤ S * a k j := fun k j h => by
    have h2 : v (k, j) ≤ S := Finset.single_le_sum (fun e _ => hv e) (Finset.mem_univ (k, j))
    simp only [v, h, ↓reduceIte] at h2
    calc 1 = (a k j)⁻¹ * a k j := (inv_mul_cancel₀ h.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h.le
  have hM : ∀ k j, |a k j| ≤ M := fun k j =>
    Finset.single_le_sum (f := fun e : κ × κ => |a e.1 e.2|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (k, j))
  let C : ℝ := 1 + (S + 1) * (M + 1)
  have hC : 1 < C := by
    have : 0 < (S + 1) * (M + 1) := by positivity
    simp only [C]
    linarith
  have hC0 : 0 < C := by linarith
  have hP : ∀ k, 0 < C ^ r k := fun k => pow_pos hC0 _
  refine ⟨fun k => 1 + ∑ i, C ^ r i - C ^ r k, fun k => (S + 1) * C ^ r k,
    ⟨fun k => ?_, fun k => ?_, fun k j => ?_⟩, fun j k h => ?_, fun j k h => ?_⟩
  · have := Finset.single_le_sum (f := fun i => C ^ r i) (fun i _ => (hP i).le)
      (Finset.mem_univ k)
    linarith
  · exact mul_pos (by linarith) (hP k)
  · rcases lt_trichotomy (y k) (y j) with h | h | h
    · have h2 := mul_le_mul_of_nonneg_right (hS k j (h1 k j h)) (hP k).le
      have h3 := mul_nonneg (h1 k j h).le (hP k).le
      nlinarith [hP j]
    · have h2 : r k = r j := le_antisymm (hr j k h.ge) (hr k j h.le)
      have h3 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ S + 1) (hP k).le) (h0 k j h.le)
      simp only [h2] at h3 ⊢
      linarith
    · have h2 : C ^ r k * C ≤ C ^ r j := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hC.le (hr' j k h)
      have h3 : (S + 1) * -a k j ≤ (S + 1) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (a k j), hM k j]) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (hP k).le
      have h5 : C ^ r k * C = C ^ r k + C ^ r k * ((S + 1) * (M + 1)) := by
        simp only [C]
        ring
      nlinarith
  · have := pow_le_pow_right₀ hC.le (hr j k h)
    simp only
    linarith
  · have := pow_lt_pow_right₀ hC (hr' j k h)
    simp only
    linarith

/-- A strictly increasing function on a finite set of reals has a continuous strictly increasing
extension: the transformation `φ` of p. 84. -/
theorem exists_strictMono_extension (s : Finset ℝ) (g : ℝ → ℝ) (h : StrictMonoOn g s) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ a ∈ s, φ a = g a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨id, continuous_id, strictMono_id, by simp⟩
  | insert a s hs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun x => x + (g a - a), by fun_prop, fun x y hxy => by simpa using hxy, by simp⟩
    obtain ⟨φ, hc, hm, hφ⟩ := ih (h.mono (by simp))
    have hmem := s.max'_mem hne
    set m := s.max' hne
    have hma : m < a := hs m hmem
    have hg : g m < g a := h (by simp [hmem]) (by simp) hma
    have hq : 0 < (g a - g m) / (a - m) := div_pos (sub_pos.2 hg) (sub_pos.2 hma)
    refine ⟨fun x => φ (min x m) + (g a - g m) / (a - m) * (max x m - m), by fun_prop,
      fun x y hxy => ?_, fun b hb => ?_⟩
    · simp only
      rcases le_total y m with hy | hy
      · rw [min_eq_left hy, min_eq_left (hxy.le.trans hy), max_eq_right hy,
          max_eq_right (hxy.le.trans hy)]
        exact add_lt_add_of_lt_of_le (hm hxy) le_rfl
      · rcases le_total x m with hx | hx
        · rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy, sub_self, mul_zero,
            add_zero]
          rcases hx.lt_or_eq with h1 | h1
          · exact (hm h1).trans_le (le_add_of_nonneg_right (mul_nonneg hq.le (sub_nonneg.2 hy)))
          · rw [h1] at hxy ⊢
            exact lt_add_of_pos_right _ (mul_pos hq (sub_pos.2 hxy))
        · rw [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy]
          have := mul_lt_mul_of_pos_left hxy hq
          linarith
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · simp only
        rw [min_eq_right hma.le, max_eq_left hma.le, hφ m hmem,
          div_mul_cancel₀ _ (sub_pos.2 hma).ne']
        ring
      · have := s.le_max' b hb
        simp only
        rw [min_eq_left this, max_eq_right this, hφ b hb]
        ring

/-- The sum of the inputs, a production function for the empty dataset. -/
theorem cost_sum_spec {ι : Type*} [Fintype ι] :
    (Continuous fun x : ι → ℝ => ∑ i, x i) ∧ ConcaveOn ℝ Set.univ (fun x : ι → ℝ => ∑ i, x i) ∧
      StrictMono fun x : ι → ℝ => ∑ i, x i := by
  refine ⟨by fun_prop, ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, fun x y hxy => ?_⟩
  · simp [Finset.sum_add_distrib, Finset.mul_sum]
  · have := cost_dot_lt (p := fun _ => 1) (fun _ => one_pos) hxy
    simpa [dotProduct] using this

namespace InputOutputData

variable {κ ι : Type*} [Fintype ι]

/-- The production function `f` **cost rationalizes** the dataset (Chambers-Echenique, pp. 83-84):
it produces `y k` from `x k`, and no input vector that produces at least as much is cheaper. -/
def CostRationalizes (f : (ι → ℝ) → ℝ) (D : InputOutputData κ ι) : Prop :=
  (∀ k, f (D.x k) = D.y k) ∧
    ∀ k, ∀ x, 0 ≤ x → f (D.x k) ≤ f x → D.p k ⬝ᵥ D.x k ≤ D.p k ⬝ᵥ x

/-- Condition (II) of Theorem 6.1, p. 84. -/
def CostAxiom (D : InputOutputData κ ι) : Prop :=
  ∀ j k, (D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
    (D.y j < D.y k → D.p j ⬝ᵥ D.x j < D.p j ⬝ᵥ D.x k)

/-- The consumption dataset of Chapter 3 with the same bundles and prices. -/
def toDataset (D : InputOutputData κ ι) : Dataset κ (Set.Ici (0 : ι → ℝ)) where
  x := D.x
  p := D.p
  mem := D.input_nonneg
  price_pos := D.price_pos

variable {D : InputOutputData κ ι}

/-- (I) implies (II) in Theorem 6.1, for any number of observations. -/
theorem CostRationalizes.costAxiom {f : (ι → ℝ) → ℝ} (h : D.CostRationalizes f)
    (hf : ContinuousOn f (Set.Ici 0)) : D.CostAxiom := by
  intro j k
  have hle : D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k := fun hy =>
    h.2 j _ (D.input_nonneg k) (by rwa [h.1, h.1])
  refine ⟨hle, fun hy => lt_of_le_of_ne (hle hy.le) fun he => ?_⟩
  by_cases h0 : D.x k = 0
  · have hj : D.x j = 0 := by
      by_contra hj
      have := cost_dot_pos (D.price_pos j) (D.input_nonneg j) hj
      rw [he, h0, dotProduct_zero] at this
      exact lt_irrefl _ this
    rw [← h.1 j, ← h.1 k, h0, hj] at hy
    exact lt_irrefl _ hy
  · have hpos := cost_dot_pos (D.price_pos j) (D.input_nonneg k) h0
    have hc : ContinuousWithinAt (fun t : ℝ => f (t • D.x k)) (Set.Ici 0) 1 := by
      refine ContinuousWithinAt.comp (t := Set.Ici 0) ?_ (by fun_prop) fun t ht =>
        smul_nonneg ht (D.input_nonneg k)
      rw [one_smul]
      exact hf _ (D.input_nonneg k)
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ici 0), D.y j < f (t • D.x k) :=
      hc.eventually_const_lt (by simpa only [one_smul, h.1] using hy)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
    let t : ℝ := max 0 (1 - ε / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt one_pos (by linarith)
    have hlt : D.y j < f (t • D.x k) := hb ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_max_right (0 : ℝ) (1 - ε / 2)], ht0⟩
    have := h.2 j (t • D.x k) (smul_nonneg ht0 (D.input_nonneg k)) (by rw [h.1]; exact hlt.le)
    rw [dotProduct_smul, smul_eq_mul, he] at this
    nlinarith

/-- (II) implies (III) in Theorem 6.1: the numbers `U` can be chosen strictly positive and ordered
exactly like the outputs. -/
theorem CostAxiom.exists_numbers [Finite κ] (h : D.CostAxiom) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ (∀ j k, D.y j ≤ D.y k → U j ≤ U k) ∧
      (∀ j k, D.y j < D.y k → U j < U k) ∧
      ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)) := by
  obtain ⟨U, lam, hU, h1, h2⟩ := cost_numbers (a := fun k j => D.p k ⬝ᵥ (D.x j - D.x k)) (y := D.y)
    (fun k j hy => by rw [dotProduct_sub]; exact sub_nonneg.2 ((h k j).1 hy))
    (fun k j hy => by rw [dotProduct_sub]; exact sub_pos.2 ((h k j).2 hy))
  exact ⟨U, lam, hU.value_pos, hU.mult_pos, h1, h2, fun j k => hU.ineq k j⟩

/-- Afriat's function for numbers `U`, `lam` that solve the Afriat inequalities is continuous,
concave and strictly increasing, takes the value `U k` at `x k`, and an input vector with at least
this value costs at least as much as `x k`. -/
theorem afriatUtility_cost [Fintype κ] [Nonempty κ] {U lam : κ → ℝ} (hlam : ∀ k, 0 < lam k)
    (h : ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k))) :
    Continuous (afriatUtility D.toDataset U lam) ∧
      ConcaveOn ℝ Set.univ (afriatUtility D.toDataset U lam) ∧
      StrictMono (afriatUtility D.toDataset U lam) ∧
      (∀ k, afriatUtility D.toDataset U lam (D.x k) = U k) ∧
      ∀ k x, U k ≤ afriatUtility D.toDataset U lam x → D.p k ⬝ᵥ D.x k ≤ D.p k ⬝ᵥ x := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := afriatUtility_spec D.toDataset hlam h
  refine ⟨h1, h2, h3, h4, fun k x hx => ?_⟩
  have h5 : afriatUtility D.toDataset U lam x ≤ U k + lam k * (D.p k ⬝ᵥ (x - D.x k)) :=
    minUtility_le _ x k
  have h6 : 0 ≤ lam k * (D.p k ⬝ᵥ (x - D.x k)) := by linarith
  have h7 := nonneg_of_mul_nonneg_right h6 (hlam k)
  rw [dotProduct_sub] at h7
  exact sub_nonneg.1 h7

/-- **Theorem 6.1** (Chambers-Echenique, p. 84). For finitely many observations the following are
equivalent: (I) a continuous production function cost rationalizes the data; (II) `y j ≤ y k`
implies `p j · x j ≤ p j · x k`, strictly if `y j < y k`; (III) the Afriat inequalities have a
strictly positive solution in which `U` is ordered like the outputs; (IV) a continuous, strictly
increasing and quasiconcave production function cost rationalizes the data. -/
theorem theorem_6_1 [Finite κ] (D : InputOutputData κ ι) :
    [∃ f, ContinuousOn f (Set.Ici 0) ∧ D.CostRationalizes f,
      ∀ j k, (D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
        (D.y j < D.y k → D.p j ⬝ᵥ D.x j < D.p j ⬝ᵥ D.x k),
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ (∀ j k, D.y j ≤ D.y k → U j ≤ U k) ∧
        (∀ j k, D.y j < D.y k → U j < U k) ∧
        ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)),
      ∃ f, ContinuousOn f (Set.Ici 0) ∧ StrictMonoOn f (Set.Ici 0) ∧
        QuasiconcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f].TFAE := by
  classical
  tfae_have 1 → 2 := fun ⟨_, hf, h⟩ => h.costAxiom hf
  tfae_have 2 → 3 := fun h => CostAxiom.exists_numbers h
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h1, h2, h3⟩
    cases nonempty_fintype κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, c1.continuousOn, c3.strictMonoOn _, (c2.subset (Set.subset_univ _)
        (convex_Ici 0)).quasiconcaveOn, fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost hlam h3
    let g : ℝ → ℝ := fun t => if h : ∃ k, U k = t then D.y h.choose else 0
    have hg : ∀ k, g (U k) = D.y k := fun k => by
      have hk : ∃ j, U j = U k := ⟨k, rfl⟩
      simp only [g, hk, ↓reduceDIte]
      have hU := hk.choose_spec
      rcases lt_trichotomy (D.y hk.choose) (D.y k) with h | h | h
      · exact absurd hU (h2 _ _ h).ne
      · exact h
      · exact absurd hU (h2 _ _ h).ne'
    obtain ⟨φ, p1, p2, p3⟩ := exists_strictMono_extension (Finset.univ.image U) g (by
      intro a ha b hb hab
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨j, rfl⟩ := ha
      obtain ⟨k, rfl⟩ := hb
      rw [hg, hg]
      by_contra hn
      exact absurd (h1 _ _ (not_lt.1 hn)) (not_le.2 hab))
    have hφ : ∀ k, φ (U k) = D.y k := fun k => by
      rw [p3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), hg]
    refine ⟨fun x => φ (afriatUtility D.toDataset U lam x), (p1.comp c1).continuousOn,
      (p2.comp c3).strictMonoOn _, quasiconcaveOn_iff_min_le.2 ⟨convex_Ici 0, ?_⟩, fun k => ?_,
      fun k x _ hx => c5 k x ?_⟩
    · intro x _ y _ a b ha hb hab
      have := (quasiconcaveOn_iff_min_le.1 c2.quasiconcaveOn).2 (Set.mem_univ x) (Set.mem_univ y)
        ha hb hab
      rw [← p2.monotone.map_min]
      exact p2.monotone this
    · simp only [c4, hφ]
    · simp only [c4] at hx
      exact p2.le_iff_le.1 hx
  tfae_have 4 → 1 := fun ⟨f, h1, _, _, h2⟩ => ⟨f, h1, h2⟩
  tfae_finish

/-- **(II) plays the role of GARP** (p. 84): it makes the revealed preference pair of Chapter 3
acyclic, for any number of observations. -/
theorem claim_6_1_garp (h : D.CostAxiom) : D.toDataset.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro j k hjk hP
  have h1 : ∀ j k, D.p j ⬝ᵥ (D.x k - D.x j) ≤ 0 → D.y k ≤ D.y j := fun j k hle => by
    by_contra hn
    rw [dotProduct_sub, sub_nonpos] at hle
    exact absurd ((h j k).2 (not_le.1 hn)) (not_lt.2 hle)
  have h2 : D.y k ≤ D.y j := by
    clear hP
    induction hjk with
    | refl => exact le_rfl
    | tail _ hbc ih => exact (h1 _ _ hbc).trans ih
  have hP' : D.p k ⬝ᵥ (D.x j - D.x k) < 0 := hP
  rw [dotProduct_sub, sub_neg] at hP'
  exact absurd ((h k j).1 h2) (not_le.2 hP')

/-- **(III) says more than Afriat's theorem** (p. 84), because output is observed: these two
observations satisfy GARP, but the larger input vector produces less. -/
theorem claim_6_1_garp_not_sufficient :
    ∃ D : InputOutputData (Fin 2) (Fin 1), D.toDataset.GARP ∧ ¬ D.CostAxiom := by
  let D : InputOutputData (Fin 2) (Fin 1) :=
    { y := ![1, 0], x := ![fun _ => 1, fun _ => 2], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> simp
      price_pos := fun _ _ => one_pos }
  refine ⟨D, ?_, fun h => ?_⟩
  · let E : InputOutputData (Fin 2) (Fin 1) := { D with y := ![0, 1] }
    exact claim_6_1_garp (D := E) fun j k => by
      fin_cases j <;> fin_cases k <;> simp [E, D, dotProduct]
  · have := (h 1 0).1 (by simp [D])
    norm_num [D, dotProduct] at this

/-! ### Weakly monotonic production functions, p. 93 -/

/-- **Production functions that are only weakly increasing** (p. 93, on Hanoch and Rothschild).
Without continuity cost rationalization is characterised by the weak half of (II) and by equal
outputs of equal inputs, and then the production function can be chosen weakly increasing. -/
theorem claim_6_3_weakly_monotonic [Finite κ] (D : InputOutputData κ ι) :
    [∃ f, D.CostRationalizes f,
      (∀ j k, D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
        ∀ j k, D.x j = D.x k → D.y j = D.y k,
      ∃ f, MonotoneOn f (Set.Ici 0) ∧ D.CostRationalizes f].TFAE := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨f, h1, h2⟩
    exact ⟨fun j k h => h2 j _ (D.input_nonneg k) (by rwa [h1, h1]),
      fun j k h => by rw [← h1, ← h1, h]⟩
  tfae_have 2 → 3 := by
    rintro ⟨h1, h2⟩
    cases nonempty_fintype κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ => 0, fun _ _ _ _ _ => le_rfl, fun k => hκ.elim k, fun k => hκ.elim k⟩
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty D.y - 1
    have hm : ∀ k, m < D.y k := fun k => by
      have := Finset.inf'_le D.y (Finset.mem_univ k)
      simp only [m]
      linarith
    let f : (ι → ℝ) → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty fun k => if D.x k ≤ x then D.y k else m
    have key : ∀ k x, D.y k ≤ f x → ∃ j, D.y k ≤ D.y j ∧ D.x j ≤ x := fun k x h => by
      obtain ⟨j, -, hj⟩ := (Finset.le_sup'_iff _).1 h
      split_ifs at hj with hx
      · exact ⟨j, hj, hx⟩
      · exact absurd (hm k) (not_lt.2 hj)
    have hval : ∀ k, f (D.x k) = D.y k := fun k => by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
      · split_ifs with hx
        · by_contra hn
          have h3 := h1 k j (not_le.1 hn).le
          have h4 : D.x j = D.x k := by
            by_contra hne
            exact absurd (cost_dot_lt (D.price_pos k) (lt_of_le_of_ne hx hne)) (not_lt.2 h3)
          exact hn (h2 _ _ h4).le
        · exact (hm k).le
      · have := Finset.le_sup' (fun j => if D.x j ≤ D.x k then D.y j else m) (Finset.mem_univ k)
        simpa using this
    refine ⟨f, fun x _ z _ hxz => Finset.sup'_mono_fun fun k _ => ?_, hval, fun k x _ hx => ?_⟩
    · split_ifs with ha hb hb
      · exact le_rfl
      · exact absurd (ha.trans hxz) hb
      · exact (hm k).le
      · exact le_rfl
    · rw [hval] at hx
      obtain ⟨j, hj, hjx⟩ := key k x hx
      exact (h1 k j hj).trans (cost_dot_le (D.price_pos k) hjx)
  tfae_have 3 → 1 := fun ⟨f, _, h⟩ => ⟨f, h⟩
  tfae_finish

/-- This is a weaker test than (II) of Theorem 6.1: two input vectors of equal cost and different
outputs. -/
theorem claim_6_3_weakly_monotonic_weaker :
    ∃ D : InputOutputData (Fin 2) (Fin 2),
      (∃ f, MonotoneOn f (Set.Ici 0) ∧ D.CostRationalizes f) ∧ ¬ D.CostAxiom := by
  let D : InputOutputData (Fin 2) (Fin 2) :=
    { y := ![0, 1], x := ![![1, 0], ![0, 1]], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> fin_cases i <;> simp
      price_pos := fun _ _ => one_pos }
  have h23 := (claim_6_3_weakly_monotonic D).out 2 3
  refine ⟨D, h23.1 ⟨fun j k _ => ?_, fun j k h => ?_⟩, fun h => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [D, dotProduct, Fin.sum_univ_two]
  · have := congrFun h 0
    fin_cases j <;> fin_cases k <;> simp [D] at this ⊢
  · have := (h 0 1).2 (by simp [D])
    simp [D, dotProduct, Fin.sum_univ_two] at this

end InputOutputData

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cost minimization with a concave production function

Chambers and Echenique, *Revealed Preference Theory*, §6.1 (pp. 85-87): the one-input example,
Theorem 6.2 (concave production functions) and Theorem 6.3 (nonnegative concave ones).

In both theorems a sum over the observations `j ≠ k` is written as a sum over all observations with
weight `α k = 0`. The theorems also show that this restriction on `α k` is immaterial. The
multipliers `lam k` of different observations do not interact, so the Theorem of the Alternative is
applied to one observation at a time.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- One multiplier for finitely many inequalities `b t ≤ lam * a t`. -/
theorem cost_multiplier {τ : Type*} [Fintype τ] (a b : τ → ℝ)
    (h : ∀ α : τ → ℝ, (∀ t, 0 ≤ α t) → ∑ t, α t * a t ≤ 0 →
      ∑ t, α t * b t ≤ 0 ∧ (∑ t, α t * a t < 0 → ∑ t, α t * b t < 0)) :
    ∃ lam > 0, ∀ t, b t ≤ lam * a t := by
  have key := motzkin_strict_weak (K := ℝ) ![![1, 0], ![0, 1]] fun t => ![-b t, a t]
  obtain ⟨θ, h1, h2⟩ := key.2 (by
    rintro ⟨η, μ, hη, hμ, ⟨i, hi⟩, h0⟩
    have e0 := h0 0
    have e1 := h0 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at e0 e1
    obtain ⟨g1, g2⟩ := h μ hμ (by linarith [hη 1])
    have h3 : η 0 = 0 := le_antisymm (by linarith) (hη 0)
    have h4 : η 1 = 0 := by
      by_contra hne
      have := g2 (by linarith [lt_of_le_of_ne (hη 1) (Ne.symm hne)])
      linarith
    fin_cases i
    · exact hi.ne' h3
    · exact hi.ne' h4)
  have p0 := h1 0
  have p1 := h1 1
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    zero_mul, add_zero, zero_add] at p0 p1 h2
  refine ⟨θ 1 / θ 0, div_pos p1 p0, fun t => ?_⟩
  have := h2 t
  rw [div_mul_eq_mul_div, le_div_iff₀ p0]
  linarith

namespace InputOutputData

variable {κ ι : Type*} [Fintype ι] {D : InputOutputData κ ι}

/-- Condition (II) of Theorem 6.2, p. 85: a convex combination of the inputs of other observations
that is not dearer than `x k` at prices `p k` does not have a larger average output, and it has a
smaller one if it is cheaper. -/
def ConcaveCostAxiom [Fintype κ] (D : InputOutputData κ ι) : Prop :=
  ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → α k = 0 → ∑ j, α j = 1 →
    (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
      (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)

/-- Condition (II) of Theorem 6.3, p. 86: the same with weights of sum at most one. -/
def NonnegCostAxiom [Fintype κ] (D : InputOutputData κ ι) : Prop :=
  ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → α k = 0 → ∑ j, α j ≤ 1 →
    (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
      (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)

/-- The argument of p. 85: a concave production function that cost rationalizes the data produces
at most `y k` from inputs that are not dearer than `x k`, and less from cheaper ones. Continuity is
only used along a ray, where it follows from concavity. -/
theorem CostRationalizes.concave_bound {f : (ι → ℝ) → ℝ} (h : D.CostRationalizes f)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {z : ι → ℝ} (hz : 0 ≤ z) (k : κ) :
    (D.p k ⬝ᵥ z ≤ D.p k ⬝ᵥ D.x k → f z ≤ D.y k) ∧
      (D.p k ⬝ᵥ z < D.p k ⬝ᵥ D.x k → f z < D.y k) := by
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · by_contra hn
    rw [not_le] at hn
    by_cases h0 : z = 0
    · have h1 := h.2 k z hz (by rw [h.1]; exact hn.le)
      by_cases hx : D.x k = 0
      · rw [h0, ← hx, h.1] at hn
        exact lt_irrefl _ hn
      · have := cost_dot_pos (D.price_pos k) (D.input_nonneg k) hx
        rw [h0, dotProduct_zero] at h1
        linarith
    · have hpos := cost_dot_pos (D.price_pos k) hz h0
      set d := f z - D.y k with hd
      set e := |f 0 - f z| with he
      have hd0 : 0 < d := sub_pos.2 hn
      have he0 : 0 ≤ e := abs_nonneg _
      have hs : 0 < d + e + 1 := by linarith
      set t := d / (d + e + 1) with ht
      have ht0 : 0 < t := div_pos hd0 hs
      have ht1 : t < 1 := (div_lt_one hs).2 (by linarith)
      have hte : t * (d + e + 1) = d := div_mul_cancel₀ _ hs.ne'
      have hc := hf.2 (Set.mem_Ici.2 hz) (Set.mem_Ici.2 (le_refl (0 : ι → ℝ)))
        (sub_nonneg.2 ht1.le) ht0.le (by ring)
      rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at hc
      have h2 : -(t * e) ≤ t * (f 0 - f z) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (f 0 - f z)) ht0.le
        rwa [mul_neg] at this
      have h3 : D.y k ≤ f ((1 - t) • z) := by nlinarith
      have h4 := h.2 k ((1 - t) • z) (smul_nonneg (sub_nonneg.2 ht1.le) hz) (by rwa [h.1])
      rw [dotProduct_smul, smul_eq_mul] at h4
      nlinarith
  · by_contra hn
    exact absurd (h.2 k z hz (by rw [h.1]; exact not_lt.1 hn)) (not_le.2 hlt)

omit [Fintype ι] in
theorem cost_sum_nonneg [Fintype κ] (D : InputOutputData κ ι) {α : κ → ℝ} (hα : ∀ j, 0 ≤ α j) :
    0 ≤ ∑ j, α j • D.x j :=
  Finset.sum_nonneg fun j _ => smul_nonneg (hα j) (D.input_nonneg j)

/-- The multipliers of Theorems 6.2 and 6.3. The number `c` is the weight of an artificial
observation with output and input zero; it is used in Theorem 6.3 only. -/
theorem cost_normalize [Fintype κ] (D : InputOutputData κ ι) {j : κ} {α : κ → ℝ} {c : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hj : α j = 0) (hc : 0 ≤ c)
    (hII : ∀ β : κ → ℝ, (∀ k, 0 ≤ β k) → β j = 0 → ∑ k, β k ≤ 1 → (c = 0 → ∑ k, β k = 1) →
      (D.p j ⬝ᵥ (∑ k, β k • D.x k) ≤ D.p j ⬝ᵥ D.x j → ∑ k, β k * D.y k ≤ D.y j) ∧
        (D.p j ⬝ᵥ (∑ k, β k • D.x k) < D.p j ⬝ᵥ D.x j → ∑ k, β k * D.y k < D.y j))
    (h : c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) ≤ 0) :
    c * -D.y j + ∑ k, α k * (D.y k - D.y j) ≤ 0 ∧
      (c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) < 0 →
        c * -D.y j + ∑ k, α k * (D.y k - D.y j) < 0) := by
  have hA : 0 ≤ ∑ k, α k := Finset.sum_nonneg fun k _ => hα k
  rcases (add_nonneg hc hA).eq_or_lt with h0 | hs
  · have hc0 : c = 0 := by linarith
    have hA0 : ∑ k, α k = 0 := by linarith
    have : ∀ k, α k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hα k).1 hA0 k (Finset.mem_univ k)
    simp [hc0, this]
  set s := c + ∑ k, α k with hsdef
  have e1 : ∑ k, α k / s = (s - c) / s := by rw [← Finset.sum_div, hsdef, add_sub_cancel_left]
  have h2 := hII (fun k => α k / s) (fun k => div_nonneg (hα k) hs.le) (by simp [hj])
    (by rw [e1, div_le_one hs]; linarith)
    (fun h0 => by rw [e1, h0, sub_zero, div_self hs.ne'])
  have e2 : s * (D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) = ∑ k, α k * (D.p j ⬝ᵥ D.x k) := by
    rw [dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  have e3 : s * ∑ k, α k / s * D.y k = ∑ k, α k * D.y k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']
  have e4 : c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) =
      s * ((D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) - D.p j ⬝ᵥ D.x j) := by
    rw [mul_sub, e2]
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsdef]
    ring
  have e5 : c * -D.y j + ∑ k, α k * (D.y k - D.y j) =
      s * (∑ k, α k / s * D.y k - D.y j) := by
    rw [mul_sub, e3]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsdef]
    ring
  rw [e4] at h ⊢
  rw [e5]
  refine ⟨?_, fun hlt => ?_⟩
  · have := h2.1 (sub_nonpos.1 (nonpos_of_mul_nonpos_right h hs))
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 this)
  · have h3 : (D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) - D.p j ⬝ᵥ D.x j < 0 := by
      by_contra hn
      exact absurd (mul_nonneg hs.le (not_lt.1 hn)) (not_le.2 hlt)
    exact mul_neg_of_pos_of_neg hs (sub_neg.2 (h2.2 (sub_neg.1 h3)))

/-- Dropping the weight of an observation whose terms vanish. -/
theorem cost_sum_update [Fintype κ] [DecidableEq κ] (α g : κ → ℝ) {j : κ} (h : g j = 0) :
    ∑ k, Function.update α j 0 k * g k = ∑ k, α k * g k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    simp [h]
  · simp [hk]

/-- The system (6.1) of p. 86 under condition (II) of Theorem 6.2. -/
theorem ConcaveCostAxiom.exists_multipliers [Fintype κ] (h : D.ConcaveCostAxiom) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      ∀ j k, D.y j ≤ D.y k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)) := by
  classical
  have key : ∀ j, ∃ lam > 0, ∀ k, D.y k - D.y j ≤ lam * (D.p j ⬝ᵥ (D.x k - D.x j)) := fun j => by
    refine cost_multiplier _ _ fun α hα hle => ?_
    have g1 := cost_sum_update α (fun k => D.p j ⬝ᵥ (D.x k - D.x j)) (j := j) (by simp)
    have g2 := cost_sum_update α (fun k => D.y k - D.y j) (j := j) (by simp)
    have := cost_normalize D (j := j) (α := Function.update α j 0) (c := 0) (fun k => by
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk, hα]) (by simp) le_rfl
      (fun β h1 h2 _ h3 => h j β h1 h2 (h3 rfl)) (by rw [g1, zero_mul, zero_add]; exact hle)
    simpa only [zero_mul, zero_add, g1, g2] using this
  choose lam h1 h2 using key
  exact ⟨lam, h1, fun j k => by linarith [h2 k j]⟩

/-- The system of p. 87, with the additional inequalities `y k + lam k * p k · (- x k) ≥ 0`. -/
theorem NonnegCostAxiom.exists_multipliers [Fintype κ] (h : D.NonnegCostAxiom) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      (∀ j k, D.y j ≤ D.y k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k))) ∧
      ∀ k, 0 ≤ D.y k + lam k * (D.p k ⬝ᵥ (0 - D.x k)) := by
  classical
  have key : ∀ j, ∃ lam > 0, ∀ t : Option κ, (t.elim (-D.y j) fun k => D.y k - D.y j) ≤
      lam * t.elim (-(D.p j ⬝ᵥ D.x j)) fun k => D.p j ⬝ᵥ (D.x k - D.x j) := fun j => by
    refine cost_multiplier _ _ fun α hα hle => ?_
    have g1 := cost_sum_update (fun k => α (some k)) (fun k => D.p j ⬝ᵥ (D.x k - D.x j)) (j := j)
      (by simp)
    have g2 := cost_sum_update (fun k => α (some k)) (fun k => D.y k - D.y j) (j := j) (by simp)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hle ⊢
    have := cost_normalize D (j := j) (α := Function.update (fun k => α (some k)) j 0)
      (c := α none) (fun k => by
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk, hα]) (by simp) (hα none)
      (fun β h1 h2 h3 _ => h j β h1 h2 h3) (by rw [g1]; exact hle)
    simpa only [g1, g2] using this
  choose lam h1 h2 using key
  refine ⟨lam, h1, fun j k => ?_, fun k => ?_⟩
  · have := h2 k (some j)
    simp only [Option.elim_some] at this
    linarith
  · have := h2 k none
    simp only [Option.elim_none] at this
    rw [zero_sub, dotProduct_neg]
    linarith

/-- **Theorem 6.2** (Chambers-Echenique, p. 85). The following are equivalent: (I) a concave
production function cost rationalizes the data; (II) `ConcaveCostAxiom`; (III) a concave, strictly
increasing and continuous production function cost rationalizes the data. The fourth statement is
(II) with weights that may include the observation `k` itself. -/
theorem theorem_6_2 [Fintype κ] (D : InputOutputData κ ι) :
    [∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f,
      D.ConcaveCostAxiom,
      ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧ ContinuousOn f (Set.Ici 0) ∧
        D.CostRationalizes f,
      ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
        (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
          (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨f, hf, h⟩ k α hα h1
    have h2 := hf.le_map_sum (t := Finset.univ) (w := α) (p := D.x) (fun j _ => hα j) h1
      fun j _ => D.input_nonneg j
    simp only [h.1, smul_eq_mul] at h2
    obtain ⟨h3, h4⟩ := h.concave_bound hf (D.cost_sum_nonneg hα) k
    exact ⟨fun hle => h2.trans (h3 hle), fun hlt => h2.trans_lt (h4 hlt)⟩
  tfae_have 4 → 2 := fun h k α hα _ h1 => h k α hα h1
  tfae_have 2 → 3 := by
    intro h
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
        fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨lam, h1, h2⟩ := h.exists_multipliers
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost h1 h2
    exact ⟨_, c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
      c4, fun k x _ hx => c5 k x ((c4 k).symm.le.trans hx)⟩
  tfae_have 3 → 1 := fun ⟨f, h1, _, _, h2⟩ => ⟨f, h1, h2⟩
  tfae_finish

/-- **Theorem 6.3** (Chambers-Echenique, p. 86). The following are equivalent: (I) a nonnegative
concave production function cost rationalizes the data; (II) `NonnegCostAxiom`; (III) a nonnegative,
concave, strictly increasing and continuous production function cost rationalizes the data. The
fourth statement is (II) with weights that may include the observation `k` itself. Taking `α = 0`
in (II) shows that outputs are nonnegative, and positive where some input is used. -/
theorem theorem_6_3 [Fintype κ] (D : InputOutputData κ ι) :
    [∃ f, (∀ x, 0 ≤ x → 0 ≤ f x) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f,
      D.NonnegCostAxiom,
      ∃ f, (∀ x, 0 ≤ x → 0 ≤ f x) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧
        ContinuousOn f (Set.Ici 0) ∧ D.CostRationalizes f,
      ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j ≤ 1 →
        (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
          (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨f, h0, hf, h⟩ k α hα h1
    have h2 := hf.le_map_sum (t := Finset.univ) (w := fun o : Option κ => o.elim (1 - ∑ j, α j) α)
      (p := fun o : Option κ => o.elim 0 D.x)
      (fun o _ => by
        rcases o with _ | j
        · exact sub_nonneg.2 h1
        · exact hα j)
      (by simp [Fintype.sum_option])
      (fun o _ => by
        rcases o with _ | j
        · exact Set.mem_Ici.2 le_rfl
        · exact D.input_nonneg j)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, h.1, smul_eq_mul,
      smul_zero, zero_add] at h2
    have h5 := mul_nonneg (sub_nonneg.2 h1) (h0 0 le_rfl)
    have h6 : ∑ j, α j * D.y j ≤ f (∑ j, α j • D.x j) := by linarith
    obtain ⟨h3, h4⟩ := h.concave_bound hf (D.cost_sum_nonneg hα) k
    exact ⟨fun hle => h6.trans (h3 hle), fun hlt => h6.trans_lt (h4 hlt)⟩
  tfae_have 4 → 2 := fun h k α hα _ h1 => h k α hα h1
  tfae_have 2 → 3 := by
    intro h
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, fun x hx => Finset.sum_nonneg fun i _ => hx i,
        c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
        fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨lam, h1, h2, h3⟩ := h.exists_multipliers
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost h1 h2
    have h0 : 0 ≤ afriatUtility D.toDataset D.y lam 0 := le_minUtility_iff.2 h3
    exact ⟨_, fun x hx => h0.trans (c3.monotone hx),
      c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
      c4, fun k x _ hx => c5 k x ((c4 k).symm.le.trans hx)⟩
  tfae_have 3 → 1 := fun ⟨f, h1, h2, _, _, h3⟩ => ⟨f, h1, h2, h3⟩
  tfae_finish

/-- What (II) of Theorem 6.3 says with all weights zero: outputs are nonnegative, and strictly
positive if some input is used. -/
theorem NonnegCostAxiom.output [Fintype κ] (h : D.NonnegCostAxiom) (k : κ) :
    0 ≤ D.y k ∧ (D.x k ≠ 0 → 0 < D.y k) := by
  have := h k 0 (fun _ => le_rfl) rfl (by simp)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, dotProduct_zero, zero_mul] at this
  exact ⟨this.1 (dotProduct_nonneg_of_nonneg (fun i => (D.price_pos k i).le) (D.input_nonneg k)),
    fun hx => this.2 (cost_dot_pos (D.price_pos k) (D.input_nonneg k) hx)⟩

end InputOutputData

/-! ### The example on p. 85 -/

/-- The three observations of the example on p. 85, with one input: outputs `0, 1, 3` from inputs
`0, 1, 2`, all at price `1`. -/
def oneInputData : InputOutputData (Fin 3) (Fin 1) where
  y := ![0, 1, 3]
  x := ![fun _ => 0, fun _ => 1, fun _ => 2]
  p := fun _ _ => 1
  input_nonneg := fun k i => by fin_cases k <;> simp
  price_pos := fun _ _ => one_pos

/-- With one input, a strictly increasing function through the data cost rationalizes them. -/
theorem cost_one_input {κ : Type*} {D : InputOutputData κ (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hf : ∀ x z, x 0 < z 0 → f x < f z) (h : ∀ k, f (D.x k) = D.y k) : D.CostRationalizes f := by
  refine ⟨h, fun k x _ hx => ?_⟩
  simp only [dotProduct, Fin.sum_univ_one]
  refine mul_le_mul_of_nonneg_left ?_ (D.price_pos k 0).le
  by_contra hn
  exact absurd (hf _ _ (not_le.1 hn)) (not_lt.2 hx)

/-- **The example on p. 85.** The function `max {x, 2 x - 1}` is continuous and quasiconcave and
cost rationalizes the data; every production function that does has the values `0, 1, 3` at
`0, 1, 2`, so none is concave. -/
theorem claim_6_1_one_input_example :
    (ContinuousOn (fun x : Fin 1 → ℝ => max (x 0) (2 * x 0 - 1)) (Set.Ici 0) ∧
      QuasiconcaveOn ℝ (Set.Ici 0) (fun x : Fin 1 → ℝ => max (x 0) (2 * x 0 - 1)) ∧
      oneInputData.CostRationalizes fun x => max (x 0) (2 * x 0 - 1)) ∧
    (∀ f, oneInputData.CostRationalizes f →
      f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 ∧ f (fun _ => 2) = 3) ∧
    ¬ ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ oneInputData.CostRationalizes f := by
  have hval : ∀ f, oneInputData.CostRationalizes f →
      f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 ∧ f (fun _ => 2) = 3 := fun f h =>
    ⟨h.1 0, h.1 1, h.1 2⟩
  have hm : Monotone fun t : ℝ => max t (2 * t - 1) := fun s t hst =>
    max_le_max hst (by linarith)
  refine ⟨⟨by fun_prop, quasiconcaveOn_iff_min_le.2 ⟨convex_Ici 0, ?_⟩, cost_one_input ?_ ?_⟩,
    hval, ?_⟩
  · intro x _ z _ a b ha hb hab
    have h1 := hm.map_min (a := x 0) (b := z 0)
    rw [← h1]
    refine hm ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc min (x 0) (z 0) = a * min (x 0) (z 0) + b * min (x 0) (z 0) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · exact fun x z hxz => max_lt_max hxz (by linarith)
  · intro k
    fin_cases k <;> norm_num [oneInputData]
  · rintro ⟨f, hf, h⟩
    obtain ⟨h0, h1, h2⟩ := hval f h
    have m0 : (fun _ : Fin 1 => (0 : ℝ)) ∈ Set.Ici 0 := fun _ => le_rfl
    have m2 : (fun _ : Fin 1 => (2 : ℝ)) ∈ Set.Ici 0 := fun _ => zero_le_two
    have := hf.2 m0 m2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have he : ((1 / 2 : ℝ) • (fun _ : Fin 1 => (0 : ℝ)) + (1 / 2 : ℝ) • fun _ => (2 : ℝ)) =
        fun _ => 1 := by
      funext i
      norm_num
    rw [he, h0, h1, h2] at this
    norm_num at this

/-- The test of Theorem 6.2 is not a test of pairs, unlike (II) of Theorem 6.1: any two of the
three observations of the example, repetitions allowed, are cost rationalized by a concave
function. -/
theorem claim_6_1_concave_not_pairs (i : Fin 2 → Fin 3) :
    ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ InputOutputData.CostRationalizes f
      (⟨oneInputData.y ∘ i, oneInputData.x ∘ i, oneInputData.p ∘ i,
        fun _ => oneInputData.input_nonneg _, fun _ => oneInputData.price_pos _⟩ :
        InputOutputData (Fin 2) (Fin 1)) := by
  have key : ∀ a b : ℝ, 0 < b → (∀ k, a + b * oneInputData.x (i k) 0 = oneInputData.y (i k)) →
      ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ InputOutputData.CostRationalizes f
        (⟨oneInputData.y ∘ i, oneInputData.x ∘ i, oneInputData.p ∘ i,
          fun _ => oneInputData.input_nonneg _, fun _ => oneInputData.price_pos _⟩ :
          InputOutputData (Fin 2) (Fin 1)) := fun a b hb h => by
    refine ⟨fun x => a + b * x 0, ⟨convex_Ici 0, fun x _ z _ s t _ _ hst => le_of_eq ?_⟩,
      cost_one_input (fun x z hxz => by
        have := mul_lt_mul_of_pos_left hxz hb
        linarith) h⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hst
  by_cases h0 : ∃ k, i k = 0
  · by_cases h2 : ∃ k, i k = 2
    · refine key 0 (3 / 2) (by norm_num) fun k => ?_
      have : i k ≠ 1 := by
        obtain ⟨a, ha⟩ := h0
        obtain ⟨b, hb⟩ := h2
        intro h1
        have : ∀ a b c : Fin 2, a = b ∨ b = c ∨ a = c := by decide
        rcases this a b k with h | h | h
        · rw [h, hb] at ha
          exact absurd ha (by decide)
        · rw [h, h1] at hb
          exact absurd hb (by decide)
        · rw [h, h1] at ha
          exact absurd ha (by decide)
      generalize i k = m at this ⊢
      fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]
    · refine key 0 1 one_pos fun k => ?_
      have : i k ≠ 2 := fun h => h2 ⟨k, h⟩
      generalize i k = m at this ⊢
      fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]
  · refine key (-1) 2 two_pos fun k => ?_
    have : i k ≠ 0 := fun h => h0 ⟨k, h⟩
    generalize i k = m at this ⊢
    fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]

/-- An instance of Theorem 6.3 with three observations, outputs `1, 2, 3` from inputs `1, 3, 6`
at price `1`. -/
theorem theorem_6_3_instance : ∃ D : InputOutputData (Fin 3) (Fin 1),
    (∀ k, D.x k ≠ 0) ∧ Function.Injective D.y ∧ D.NonnegCostAxiom := by
  let D : InputOutputData (Fin 3) (Fin 1) :=
    { y := ![1, 2, 3], x := ![fun _ => 1, fun _ => 3, fun _ => 6], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> simp
      price_pos := fun _ _ => one_pos }
  refine ⟨D, fun k h => ?_, fun j k h => ?_, fun k α hα hk h1 => ?_⟩
  · have := congrFun h 0
    fin_cases k <;> norm_num [D] at this
  · fin_cases j <;> fin_cases k <;> first | rfl | exact absurd h (by norm_num [D])
  · have a0 := hα 0
    have a1 := hα 1
    have a2 := hα 2
    fin_cases k <;>
    · simp only [D, Fin.sum_univ_three, dotProduct, Fin.sum_univ_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk h1 ⊢
      exact ⟨fun h => by linarith, fun h => by linarith⟩

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Profit maximization

Chambers and Echenique, *Revealed Preference Theory*, §6.2 (pp. 87-90): production datasets,
rationalization by a production set, Theorem 6.4, Corollary 6.5, the lower and upper production
sets with Theorem 6.6, constant returns to scale with Theorem 6.7, and Remark 6.8.

The numbered results are stated for any set of observations, finite or not, which is the content of
Remark 6.8. The book's closed production set is the convex and comprehensive hull of the observed
vectors. That hull is closed for finitely many observations, `claim_6_2_hull_closed`, but not in
general, `remark_6_8_lower_not_closed`; the upper production set is closed in every case and is
used in the proofs.
-/

namespace CE.DemandProduction

open CE.Foundations

/-- A **production dataset** (Chambers-Echenique, p. 87): net production vectors `y k`, negative
entries being inputs, and strictly positive prices `p k`. -/
structure ProductionData (κ ι : Type*) where
  /-- the observed net production vectors -/
  y : κ → ι → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  price_pos : ∀ k i, 0 < p k i

/-- `Y` exhibits **constant returns to scale**, p. 90. -/
def ConstantReturns {ι : Type*} (Y : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ c : ℝ, 0 ≤ c → c • y ∈ Y

/-! ### The convex and comprehensive hull -/

/-- The **convex and comprehensive hull** of a set of production vectors, p. 88. "Comprehensive" is
Mathlib's `IsLowerSet`. -/
def comprehensiveHull {ι : Type*} (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∃ w ∈ convexHull ℝ S, y ≤ w}

/-- The hull is the smallest convex and comprehensive set containing `S`, footnote 1, p. 88. -/
theorem claim_6_2_hull_least {ι : Type*} (S : Set (ι → ℝ)) :
    IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ S ⊆ Y} (comprehensiveHull S) := by
  refine ⟨⟨?_, ?_, fun y hy => ⟨y, subset_convexHull ℝ S hy, le_rfl⟩⟩, ?_⟩
  · rintro x ⟨u, hu, hxu⟩ y ⟨w, hw, hyw⟩ a b ha hb hab
    exact ⟨a • u + b • w, convex_convexHull ℝ S hu hw ha hb hab,
      add_le_add (smul_le_smul_of_nonneg_left hxu ha) (smul_le_smul_of_nonneg_left hyw hb)⟩
  · rintro x y hyx ⟨w, hw, hxw⟩
    exact ⟨w, hw, hyx.trans hxw⟩
  · rintro Y ⟨h1, h2, h3⟩ y ⟨w, hw, hyw⟩
    exact h2 hyw (convexHull_min h3 h1 hw)

/-- The hull of finitely many vectors consists of the vectors below a convex combination of them,
the "easy set-theoretic argument" of p. 88. -/
theorem claim_6_2_hull_mem_iff {κ ι : Type*} [Fintype κ] (v : κ → ι → ℝ) (y : ι → ℝ) :
    y ∈ comprehensiveHull (Set.range v) ↔
      ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ y ≤ ∑ k, w k • v k := by
  classical
  constructor
  · rintro ⟨z, hz, hyz⟩
    have hsub : convexHull ℝ (Set.range v) ⊆
        {z | ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ z = ∑ k, w k • v k} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩
        refine ⟨Pi.single k 1, fun j => ?_, by simp, ?_⟩
        · by_cases h : j = k
          · subst h
            simp
          · simp [h]
        · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
          simp
      · rintro _ ⟨u, hu, hu1, rfl⟩ _ ⟨w, hw, hw1, rfl⟩ a b ha hb hab
        refine ⟨fun k => a * u k + b * w k, fun k => add_nonneg (mul_nonneg ha (hu k))
          (mul_nonneg hb (hw k)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hw1, mul_one,
            mul_one, hab]
        · simp only [Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]
    obtain ⟨w, h1, h2, rfl⟩ := hsub hz
    exact ⟨w, h1, h2, hyz⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨_, (convex_convexHull ℝ _).sum_mem (fun k _ => h1 k) h2
      fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩, h3⟩

open scoped Pointwise in
/-- The hull of finitely many vectors is closed, p. 88. -/
theorem claim_6_2_hull_closed {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} (hS : S.Finite) :
    IsClosed (comprehensiveHull S) := by
  have h : comprehensiveHull S = convexHull ℝ S + Set.Iic 0 := by
    ext y
    constructor
    · rintro ⟨w, hw, hyw⟩
      exact ⟨w, hw, y - w, sub_nonpos.2 hyw, by simp⟩
    · rintro ⟨w, hw, z, hz, rfl⟩
      exact ⟨w, hw, add_le_of_nonpos_right hz⟩
  rw [h]
  exact isClosed_Iic.add_left_of_isCompact (hS.isCompact_convexHull ℝ)

namespace ProductionData

variable {κ ι : Type*} [Fintype ι]

/-- The production set `Y` **rationalizes** the dataset (p. 87): every observed vector is feasible
and maximizes profit over `Y` at its own prices. -/
def Rationalizes (Y : Set (ι → ℝ)) (D : ProductionData κ ι) : Prop :=
  (∀ k, D.y k ∈ Y) ∧ ∀ k, ∀ y ∈ Y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k

/-- The dataset is **rationalizable**, p. 87. -/
def Rationalizable (D : ProductionData κ ι) : Prop := ∃ Y, D.Rationalizes Y

/-- The **weak axiom of production**, or of profit maximization, p. 88. -/
def ProfitAxiom (D : ProductionData κ ι) : Prop :=
  ∀ j k, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k

/-- The **lower production set**, p. 88. -/
def lowerProduction (D : ProductionData κ ι) : Set (ι → ℝ) := comprehensiveHull (Set.range D.y)

/-- The **upper production set**, p. 89. -/
def upperProduction (D : ProductionData κ ι) : Set (ι → ℝ) :=
  {y | ∀ j, D.p j ⬝ᵥ y ≤ D.p j ⬝ᵥ D.y j}

/-- The observations selected by `e`. -/
def comp {κ' : Type*} (D : ProductionData κ ι) (e : κ' → κ) : ProductionData κ' ι where
  y := D.y ∘ e
  p := D.p ∘ e
  price_pos := fun _ => D.price_pos _

variable {D : ProductionData κ ι}

/-- Half-spaces `p · y ≤ c` with `p ≫ 0` are closed, convex and comprehensive, and so are their
intersections. -/
theorem halfspaces_spec {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) (c : κ → ℝ) :
    IsClosed {y | ∀ k, p k ⬝ᵥ y ≤ c k} ∧ Convex ℝ {y | ∀ k, p k ⬝ᵥ y ≤ c k} ∧
      IsLowerSet {y | ∀ k, p k ⬝ᵥ y ≤ c k} := by
  refine ⟨?_, fun x hx y hy a b ha hb hab k => ?_, fun x y hyx hx k =>
    (cost_dot_le (hp k) hyx).trans (hx k)⟩
  · simp only [Set.ofPred_forall, dotProduct]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc a * (p k ⬝ᵥ x) + b * (p k ⬝ᵥ y) ≤ a * c k + b * c k :=
          add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
      _ = c k := by rw [← add_mul, hab, one_mul]

theorem upperProduction_spec (D : ProductionData κ ι) :
    IsClosed D.upperProduction ∧ Convex ℝ D.upperProduction ∧ IsLowerSet D.upperProduction :=
  halfspaces_spec D.price_pos _

/-- `Y` rationalizes the data iff it contains the observed vectors and lies in the upper production
set. No property of `Y` is needed. -/
theorem rationalizes_iff {Y : Set (ι → ℝ)} :
    D.Rationalizes Y ↔ (∀ k, D.y k ∈ Y) ∧ Y ⊆ D.upperProduction :=
  and_congr_right fun _ => ⟨fun h y hy k => h k y hy, fun h k _ hy => h hy k⟩

theorem Rationalizes.profitAxiom {Y : Set (ι → ℝ)} (h : D.Rationalizes Y) : D.ProfitAxiom :=
  fun j k => h.2 k _ (h.1 j)

/-- Under the weak axiom the upper production set rationalizes the data. -/
theorem ProfitAxiom.upper (h : D.ProfitAxiom) : D.Rationalizes D.upperProduction :=
  rationalizes_iff.2 ⟨fun j k => h j k, subset_rfl⟩

/-- **Theorem 6.4** (Chambers-Echenique, p. 87), for any number of observations. The following are
equivalent: (I) the weak axiom of production; (II) the data are rationalizable; (III) they are
rationalizable by a closed, convex and comprehensive production set. -/
theorem theorem_6_4 (D : ProductionData κ ι) :
    [∀ j k, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      D.Rationalizable,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h =>
    let ⟨h1, h2, h3⟩ := D.upperProduction_spec
    ⟨_, h1, h2, h3, ProfitAxiom.upper h⟩
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ => h.profitAxiom
  tfae_finish

theorem rationalizable_iff : D.Rationalizable ↔ D.ProfitAxiom :=
  ⟨fun ⟨_, h⟩ => h.profitAxiom, fun h => ⟨_, h.upper⟩⟩

/-- The production set in the book's proof of Theorem 6.4: under the weak axiom the convex and
comprehensive hull of the observed vectors, and of any further points of the upper production set,
rationalizes the data. -/
theorem claim_6_2_hull_rationalizes {S : Set (ι → ℝ)} (h : ∀ k, D.y k ∈ S)
    (hS : S ⊆ D.upperProduction) : D.Rationalizes (comprehensiveHull S) := by
  obtain ⟨-, h2, h3⟩ := D.upperProduction_spec
  exact rationalizes_iff.2 ⟨fun k => (claim_6_2_hull_least S).1.2.2 (h k),
    (claim_6_2_hull_least S).2 ⟨h2, h3, hS⟩⟩

/-- The lower production set is one of the rationalizing sets of Theorem 6.6, and it is closed for
finitely many observations. -/
theorem claim_6_2_lower_rationalizes (h : D.ProfitAxiom) :
    D.Rationalizes D.lowerProduction ∧ (Finite κ → IsClosed D.lowerProduction) := by
  refine ⟨claim_6_2_hull_rationalizes (fun k => ⟨k, rfl⟩) ?_, fun _ =>
    claim_6_2_hull_closed (Set.finite_range D.y)⟩
  rintro _ ⟨j, rfl⟩ k
  exact h j k

/-- **Corollary 6.5** (Chambers-Echenique, p. 88), for any number of observations. The following
are equivalent: (I) profits are nonnegative and the weak axiom of production holds; (II) the data
are rationalizable by a production set containing `0`; (III) by a closed, convex and comprehensive
one containing `0`. -/
theorem corollary_6_5 (D : ProductionData κ ι) :
    [∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      ∃ Y, 0 ∈ Y ∧ D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ 0 ∈ Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h =>
    let ⟨h1, h2, h3⟩ := D.upperProduction_spec
    ⟨_, h1, h2, h3, fun k => by rw [dotProduct_zero]; exact (h k k).1,
      ProfitAxiom.upper fun j k => (h j k).2⟩
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨Y, h0, h⟩ j k =>
    ⟨by simpa using h.2 k 0 h0, h.profitAxiom j k⟩
  tfae_finish

/-- The book's proof of Corollary 6.5: the hull of the data and the origin has the required
properties for finitely many observations. -/
theorem corollary_6_5_hull [Finite κ]
    (h : ∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) :
    IsClosed (comprehensiveHull (insert 0 (Set.range D.y))) ∧
      0 ∈ comprehensiveHull (insert 0 (Set.range D.y)) ∧
      D.Rationalizes (comprehensiveHull (insert 0 (Set.range D.y))) := by
  refine ⟨claim_6_2_hull_closed ((Set.finite_range D.y).insert 0),
    (claim_6_2_hull_least _).1.2.2 (Set.mem_insert _ _),
    claim_6_2_hull_rationalizes (fun k => Set.mem_insert_of_mem _ ⟨k, rfl⟩) ?_⟩
  rintro _ (rfl | ⟨j, rfl⟩) k
  · rw [dotProduct_zero]
    exact (h k k).1
  · exact (h j k).2

/-- The proof as printed takes the convex hull of the data and the origin, which need not be
comprehensive. -/
theorem corollary_6_5_hull_printed_false : ∃ D : ProductionData (Fin 1) (Fin 1),
    (∀ j k, 0 ≤ D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) ∧
      ¬ IsLowerSet (convexHull ℝ (insert 0 (Set.range D.y))) := by
  refine ⟨⟨fun _ => 0, fun _ _ => 1, fun _ _ => one_pos⟩, fun _ _ => by simp, fun h => ?_⟩
  have h1 : (insert 0 (Set.range fun _ : Fin 1 => (0 : Fin 1 → ℝ))) = {0} := by
    ext
    simp
  simp only [h1, convexHull_singleton] at h
  have h2 : (fun _ => -1 : Fin 1 → ℝ) ∈ ({0} : Set (Fin 1 → ℝ)) :=
    h (a := 0) (fun _ => by simp) rfl
  have := congrFun (Set.mem_singleton_iff.1 h2) 0
  norm_num at this

/-- **The weak axiom of production is a binary condition** (p. 88): the data are rationalizable iff
every pair of observations is. -/
theorem claim_6_2_pairs (D : ProductionData κ ι) :
    D.Rationalizable ↔ ∀ e : Fin 2 → κ, (D.comp e).Rationalizable := by
  simp only [rationalizable_iff]
  exact ⟨fun h e j k => h _ _, fun h j k => h ![j, k] 0 1⟩

/-! ### Lower and upper production sets -/

/-- **Theorem 6.6** (Chambers-Echenique, p. 89), for any number of observations: a convex and
comprehensive set rationalizes the data iff it lies between the lower and the upper production
set. -/
theorem theorem_6_6 (D : ProductionData κ ι) {Y : Set (ι → ℝ)} (h1 : Convex ℝ Y)
    (h2 : IsLowerSet Y) :
    D.Rationalizes Y ↔ D.lowerProduction ⊆ Y ∧ Y ⊆ D.upperProduction := by
  rw [rationalizes_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h k => ?_⟩
  · refine (claim_6_2_hull_least _).2 ⟨h1, h2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact h k
  · exact h ((claim_6_2_hull_least _).1.2.2 ⟨k, rfl⟩)

/-- The bounds are consistent exactly for rationalizable data. -/
theorem claim_6_2_lower_subset_upper (D : ProductionData κ ι) :
    D.lowerProduction ⊆ D.upperProduction ↔ D.Rationalizable := by
  obtain ⟨-, h2, h3⟩ := D.upperProduction_spec
  rw [rationalizable_iff]
  exact ⟨fun h => ((theorem_6_6 D h2 h3).2 ⟨h, subset_rfl⟩).profitAxiom,
    fun h => ((theorem_6_6 D h2 h3).1 h.upper).1⟩

/-! ### Constant returns to scale -/

/-- **Theorem 6.7** (Chambers-Echenique, p. 90), for any number of observations. The following are
equivalent: (I) profits are zero and the weak axiom of production holds; (II) the data are
rationalizable by a production set with constant returns to scale; (III) by a closed, convex and
comprehensive one with constant returns to scale. -/
theorem theorem_6_7 (D : ProductionData κ ι) :
    [∀ j k, 0 = D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k,
      ∃ Y, ConstantReturns Y ∧ D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧
        D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨h1, h2, h3⟩ := D.upperProduction_spec
    refine ⟨_, h1, h2, h3, fun y hy c hc k => ?_, ProfitAxiom.upper fun j k => (h j k).2⟩
    have := hy k
    rw [← (h k k).1] at this ⊢
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc this
  tfae_have 3 → 2 := fun ⟨Y, _, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨Y, hc, h⟩ j k => by
    have h0 := h.2 k _ (hc _ (h.1 k) 0 le_rfl)
    have h2 := h.2 k _ (hc _ (h.1 k) 2 zero_le_two)
    rw [dotProduct_smul, smul_eq_mul] at h0 h2
    exact ⟨by linarith, h.profitAxiom j k⟩
  tfae_finish

/-- Zero profit is the only additional implication of constant returns to scale, p. 90. -/
theorem claim_6_2_constant_returns (D : ProductionData κ ι) :
    (∃ Y, ConstantReturns Y ∧ D.Rationalizes Y) ↔
      D.Rationalizable ∧ ∀ k, D.p k ⬝ᵥ D.y k = 0 := by
  have h12 := (theorem_6_7 D).out 1 2
  rw [← h12, rationalizable_iff]
  exact ⟨fun h => ⟨fun j k => (h j k).2, fun k => (h k k).1.symm⟩,
    fun h j k => ⟨(h.2 k).symm, h.1 j k⟩⟩

/-- **The production set in the proof of Theorem 6.7** (p. 90): for finitely many observations the
vectors below a nonnegative combination of the observed ones form a closed, convex and
comprehensive set with constant returns to scale; it is the smallest convex and comprehensive set
with constant returns that contains the data; and under (I) it rationalizes them. -/
theorem claim_6_2_cone [Fintype κ] [Nonempty κ] (D : ProductionData κ ι) :
    IsClosed {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} ∧
      IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧ ∀ k, D.y k ∈ Y}
        {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} ∧
      ((∀ j k, 0 = D.p k ⬝ᵥ D.y k ∧ D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k) →
        D.Rationalizes {y | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k}) := by
  classical
  set C := {y : ι → ℝ | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ y ≤ ∑ k, c k • D.y k} with hC
  have hmem : ∀ k, D.y k ∈ C := fun k => by
    refine ⟨Pi.single k 1, fun j => ?_, ?_⟩
    · by_cases h : j = k
      · subst h
        simp
      · simp [h]
    · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp
  have hleast : IsLeast {Y | Convex ℝ Y ∧ IsLowerSet Y ∧ ConstantReturns Y ∧ ∀ k, D.y k ∈ Y}
      C := by
    refine ⟨⟨?_, ?_, ?_, hmem⟩, ?_⟩
    · rintro x ⟨u, hu, hxu⟩ y ⟨w, hw, hyw⟩ a b ha hb -
      refine ⟨fun k => a * u k + b * w k, fun k => add_nonneg (mul_nonneg ha (hu k))
        (mul_nonneg hb (hw k)), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
      exact add_le_add (smul_le_smul_of_nonneg_left hxu ha) (smul_le_smul_of_nonneg_left hyw hb)
    · rintro x y hyx ⟨c, hc, hx⟩
      exact ⟨c, hc, hyx.trans hx⟩
    · rintro y ⟨c, hc, hy⟩ a ha
      refine ⟨fun k => a * c k, fun k => mul_nonneg ha (hc k), ?_⟩
      simp only [← smul_smul, ← Finset.smul_sum]
      exact smul_le_smul_of_nonneg_left hy ha
    · rintro Y ⟨h1, h2, h3, h4⟩ y ⟨c, hc, hy⟩
      refine h2 hy ?_
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      have h0 : (0 : ι → ℝ) ∈ Y := by simpa using h3 _ (h4 k₀) 0 le_rfl
      have hadd : ∀ x ∈ Y, ∀ z ∈ Y, x + z ∈ Y := fun x hx z hz => by
        have := h3 _ (h1 hx hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)) 2 zero_le_two
        convert this using 1
        module
      exact Finset.sum_induction _ (· ∈ Y) (fun x z hx hz => hadd x hx z hz) h0
        fun k _ => h3 _ (h4 k) _ (hc k)
  refine ⟨?_, hleast, fun h => rationalizes_iff.2 ⟨hmem, ?_⟩⟩
  · have key : C = ⋂ θ ∈ {θ : ι → ℝ | (∀ i, 0 ≤ θ i) ∧ ∀ k, θ ⬝ᵥ D.y k ≤ 0},
        {y | θ ⬝ᵥ y ≤ 0} := by
      ext y
      simp only [Set.mem_iInter]
      constructor
      · rintro ⟨c, hc, hy⟩ θ ⟨h1, h2⟩
        have h3 : θ ⬝ᵥ y ≤ θ ⬝ᵥ ∑ k, c k • D.y k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (h1 i)
        refine h3.trans ?_
        rw [dotProduct_sum]
        refine Finset.sum_nonpos fun k _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc k) (h2 k)
      · intro h
        obtain ⟨η, hη, hb⟩ := (farkas_rows (Sum.elim D.y fun i => -Pi.single i (1 : ℝ)) y).1
          fun θ hθ => by
            have := h (-θ) ⟨fun i => by simpa using hθ (Sum.inr i), fun k => by
              rw [neg_dotProduct, dotProduct_comm]
              simpa using hθ (Sum.inl k)⟩
            have h2 : -θ ⬝ᵥ y ≤ 0 := this
            rw [neg_dotProduct, dotProduct_comm] at h2
            linarith
        refine ⟨fun k => η (Sum.inl k), fun k => hη _, fun i => ?_⟩
        have h1 := hb i
        have h2 := hη (Sum.inr i)
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    rw [key]
    refine isClosed_biInter fun θ _ => ?_
    change IsClosed {y : ι → ℝ | ∑ i, θ i * y i ≤ 0}
    exact isClosed_le (by fun_prop) continuous_const
  · rintro y ⟨c, hc, hy⟩ k
    refine (cost_dot_le (D.price_pos k) hy).trans ?_
    rw [dotProduct_sum, ← (h k k).1]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have := (h j k).2
    rw [← (h k k).1] at this
    exact mul_nonpos_of_nonneg_of_nonpos (hc j) this

/-! ### Examples -/

/-- Observations on the curve `z = - t ^ 2`: the vector `(t, - t ^ 2)` at prices `(2 t, 1)`. -/
def parabola {κ : Type*} (t : κ → ℝ) (ht : ∀ k, 0 < t k) : ProductionData κ (Fin 2) where
  y := fun k => ![t k, -t k ^ 2]
  p := fun k => ![2 * t k, 1]
  price_pos := fun k i => by
    fin_cases i
    · exact mul_pos two_pos (ht k)
    · exact one_pos

theorem parabola_profitAxiom {κ : Type*} (t : κ → ℝ) (ht : ∀ k, 0 < t k) :
    (parabola t ht).ProfitAxiom := fun j k => by
  simp only [parabola, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (t j - t k)]

/-- **Figures 6.1 and 6.2** (p. 89): a rationalizable dataset with three observations in two goods
for which the lower production set is strictly smaller than the upper one. The point
`(3 / 2, - 2)` is a corner of the upper set. -/
theorem figure_6_2 : ∃ D : ProductionData (Fin 3) (Fin 2), Function.Injective D.y ∧
    Function.Injective D.p ∧ D.Rationalizable ∧ D.lowerProduction ⊂ D.upperProduction := by
  have ht : ∀ k : Fin 3, (0 : ℝ) < (k : ℕ) + 1 := fun k => by positivity
  have hinj : ∀ j k : Fin 3, ((j : ℕ) : ℝ) + 1 = (k : ℕ) + 1 → j = k := fun j k h => by
    rw [add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have hr := rationalizable_iff.2 (parabola_profitAxiom (fun k : Fin 3 => ((k : ℕ) : ℝ) + 1) ht)
  refine ⟨parabola (fun k => ((k : ℕ) : ℝ) + 1) ht, fun j k h => hinj j k ?_,
    fun j k h => hinj j k ?_, hr, (claim_6_2_lower_subset_upper _).2 hr, fun h => ?_⟩
  · simpa [parabola] using congrFun h 0
  · simpa [parabola] using congrFun h 0
  · have h1 : ![3 / 2, -2] ∈
        (parabola (fun k : Fin 3 => ((k : ℕ) : ℝ) + 1) ht).upperProduction := by
      intro k
      fin_cases k <;>
        norm_num [parabola, dotProduct, Fin.sum_univ_two]
    obtain ⟨w, hw, hw1, hle⟩ := (claim_6_2_hull_mem_iff _ _).1 (h h1)
    have e0 := hle 0
    have e1 := hle 1
    simp only [parabola, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 hw1
    nlinarith [hw 0, hw 1, hw 2]

/-- **Remark 6.8 and closedness** (p. 90). With infinitely many observations the lower production
set, which the book's proof of Theorem 6.4 uses, need not be closed, although the data are
rationalizable. The theorem itself survives, with the upper production set. -/
theorem remark_6_8_lower_not_closed : ∃ D : ProductionData ℕ (Fin 2),
    D.Rationalizable ∧ ¬ IsClosed D.lowerProduction := by
  have h1 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 1) / 2 := fun n => by linarith [(h1 n).2]
  refine ⟨parabola _ ht, rationalizable_iff.2 (parabola_profitAxiom _ _), fun hc => ?_⟩
  have hsub : (parabola _ ht).lowerProduction ⊆ {y | y 0 < 1} := by
    refine (claim_6_2_hull_least _).2 ⟨fun x hx y hy a b ha hb hab => ?_,
      fun x y hyx hx => (hyx 0).trans_lt hx, ?_⟩
    · have hx' : x 0 < 1 := hx
      have hy' : y 0 < 1 := hy
      change a * x 0 + b * y 0 < 1
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    · rintro _ ⟨n, rfl⟩
      change 1 - 1 / ((n : ℝ) + 1) / 2 < 1
      linarith [(h1 n).1]
  have hlim : Filter.Tendsto (parabola _ ht).y Filter.atTop (nhds ![1, -1]) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2) Filter.atTop (nhds 1) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2 |>.const_sub 1
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact h0
    · simpa [parabola] using (h0.pow 2).neg
  have hlt : (![1, -1] : Fin 2 → ℝ) 0 < 1 := hsub (hc.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => (claim_6_2_hull_least _).1.2.2 ⟨n, rfl⟩))
  exact lt_irrefl _ hlt

/-- An instance of Theorem 6.7 with different observations: `(1, -1)` at prices `(1, 1)` and
`(-2, 1)` at prices `(1, 2)`. -/
theorem theorem_6_7_instance : ∃ D : ProductionData (Fin 2) (Fin 2), Function.Injective D.y ∧
    ∃ Y, ConstantReturns Y ∧ D.Rationalizes Y := by
  let D : ProductionData (Fin 2) (Fin 2) :=
    { y := ![![1, -1], ![-2, 1]], p := ![![1, 1], ![1, 2]]
      price_pos := fun k i => by fin_cases k <;> fin_cases i <;> simp }
  have h12 := (theorem_6_7 D).out 1 2
  refine ⟨D, fun j k h => ?_, h12.1 fun j k => ?_⟩
  · have := congrFun h 1
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd this (by norm_num [D])
  · fin_cases j <;> fin_cases k <;> norm_num [D, dotProduct, Fin.sum_univ_two]

end ProductionData

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear profit functions, envy-freeness and measures of violation

Chambers and Echenique, *Revealed Preference Theory*, §6.2.0.1 (pp. 90-91) and §6.2.2 (p. 93):
Theorem 6.9 for nonlinear pricing, its reading as a characterisation of envy-free allocations, the
technology under which as many observations as possible maximize profit, and Varian's measure of
inefficiency. The convexity of the profit function (p. 92) is included.
-/

namespace CE.DemandProduction

/-! ### Nonlinear pricing -/

/-- A production dataset with **nonlinear pricing** (Chambers-Echenique, p. 90): net production
vectors `y k` and weakly increasing continuous profit functions `g k`. -/
structure NonlinearData (κ ι : Type*) where
  /-- the observed net production vectors -/
  y : κ → ι → ℝ
  /-- the profit functions -/
  g : κ → (ι → ℝ) → ℝ
  monotone : ∀ k, Monotone (g k)
  continuous : ∀ k, Continuous (g k)

/-- `Y` rationalizes the data with nonlinear pricing, p. 90. -/
def NonlinearData.Rationalizes {κ ι : Type*} (Y : Set (ι → ℝ)) (D : NonlinearData κ ι) : Prop :=
  (∀ k, D.y k ∈ Y) ∧ ∀ k, ∀ y ∈ Y, D.g k y ≤ D.g k (D.y k)

/-- **Theorem 6.9** (Chambers-Echenique, p. 90), for any number of observations. The following are
equivalent: (I) `g k (y k) ≥ g k (y j)` for all `j, k`; (II) the data are rationalizable; (III) they
are rationalizable by a closed and comprehensive production set. -/
theorem theorem_6_9 {κ ι : Type*} (D : NonlinearData κ ι) :
    [∀ j k, D.g k (D.y j) ≤ D.g k (D.y k),
      ∃ Y, D.Rationalizes Y,
      ∃ Y, IsClosed Y ∧ IsLowerSet Y ∧ D.Rationalizes Y].TFAE := by
  tfae_have 1 → 3 := fun h => by
    refine ⟨{y | ∀ k, D.g k y ≤ D.g k (D.y k)}, ?_, fun x y hyx hx k =>
      (D.monotone k hyx).trans (hx k), fun j k => h j k, fun k y hy => hy k⟩
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (D.continuous k) continuous_const
  tfae_have 3 → 2 := fun ⟨Y, _, _, h⟩ => ⟨Y, h⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ j k => h.2 k _ (h.1 j)
  tfae_finish

/-- Linear prices are the special case `g k y = p k · y`. -/
def ProductionData.toNonlinear {κ ι : Type*} [Fintype ι] (D : ProductionData κ ι) :
    NonlinearData κ ι where
  y := D.y
  g := fun k y => D.p k ⬝ᵥ y
  monotone := fun k _ _ h => cost_dot_le (D.price_pos k) h
  continuous := fun k => by
    simp only [dotProduct]
    fun_prop

theorem ProductionData.toNonlinear_rationalizes {κ ι : Type*} [Fintype ι]
    (D : ProductionData κ ι) (Y : Set (ι → ℝ)) :
    D.toNonlinear.Rationalizes Y ↔ D.Rationalizes Y := Iff.rfl

/-- An allocation `y` is **envy-free** for the utilities `g` if nobody prefers the consumption of
somebody else, p. 91. -/
def EnvyFree {κ X : Type*} (g : κ → X → ℝ) (y : κ → X) : Prop :=
  ∀ j k, g k (y j) ≤ g k (y k)

/-- **Envy-free allocations** (p. 91) are those for which there is one set from which every agent
chooses her consumption by maximizing utility. No assumption on consumptions, utilities or the
number of agents is needed. -/
theorem claim_6_2_envyFree {κ X : Type*} (g : κ → X → ℝ) (y : κ → X) :
    EnvyFree g y ↔ ∃ Y : Set X, ∀ k, y k ∈ Y ∧ ∀ z ∈ Y, g k z ≤ g k (y k) := by
  refine ⟨fun h => ⟨Set.range y, fun k => ⟨⟨k, rfl⟩, ?_⟩⟩, fun ⟨Y, h⟩ j k =>
    (h k).2 _ (h j).1⟩
  rintro _ ⟨j, rfl⟩
  exact h j k

/-- An envy-free allocation with different consumptions and nonlinear utilities: `(1, 2)` for the
utility `min {2 a, b}` and `(2, 1)` for `min {a, 2 b}`. -/
theorem theorem_6_9_instance : ∃ D : NonlinearData (Fin 2) (Fin 2), Function.Injective D.y ∧
    EnvyFree D.g D.y := by
  let D : NonlinearData (Fin 2) (Fin 2) :=
    { y := ![![1, 2], ![2, 1]]
      g := ![fun x => min (2 * x 0) (x 1), fun x => min (x 0) (2 * x 1)]
      monotone := fun k x y h => by
        have h0 := h 0
        have h1 := h 1
        fin_cases k
        · exact min_le_min (by linarith) h1
        · exact min_le_min h0 (by linarith)
      continuous := fun k => by
        fin_cases k
        · change Continuous fun x : Fin 2 → ℝ => min (2 * x 0) (x 1)
          fun_prop
        · change Continuous fun x : Fin 2 → ℝ => min (x 0) (2 * x 1)
          fun_prop }
  refine ⟨D, fun j k h => ?_, fun j k => ?_⟩
  · have := congrFun h 0
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd this (by norm_num [D])
  · fin_cases j <;> fin_cases k <;> norm_num [D]

/-! ### The profit function -/

/-- **The profit function is convex** (p. 92): for any nonempty production set the largest profit is
a convex function of prices, on the convex set of prices at which profits are bounded. -/
theorem claim_6_2_1_profit_convex {ι : Type*} [Fintype ι] {Y : Set (ι → ℝ)} (hY : Y.Nonempty) :
    ConvexOn ℝ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)}
      fun p => sSup ((fun y => p ⬝ᵥ y) '' Y) := by
  have key : ∀ p ∈ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)},
      ∀ q ∈ {p : ι → ℝ | BddAbove ((fun y => p ⬝ᵥ y) '' Y)}, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ y ∈ Y, (a • p + b • q) ⬝ᵥ y ≤ a * sSup ((fun y => p ⬝ᵥ y) '' Y) +
        b * sSup ((fun y => q ⬝ᵥ y) '' Y) := fun p hp q hq a b ha hb y hy => by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hp ⟨y, hy, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup hq ⟨y, hy, rfl⟩) hb)
  refine ⟨fun p hp q hq a b ha hb _ => ⟨a * sSup ((fun y => p ⬝ᵥ y) '' Y) +
    b * sSup ((fun y => q ⬝ᵥ y) '' Y), ?_⟩, fun p hp q hq a b ha hb _ => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact key p hp q hq a b ha hb y hy
  · refine csSup_le (hY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact key p hp q hq a b ha hb y hy

namespace ProductionData

variable {κ ι : Type*} [Fintype ι]

/-! ### Measuring violations, p. 93 -/

/-- The observations that maximize profit over `Y`. -/
def profitMaximizers (D : ProductionData κ ι) (Y : Set (ι → ℝ)) : Set κ :=
  {k | ∀ y ∈ Y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k}

variable (D : ProductionData κ ι)

/-- Over the lower production set an observation maximizes profit iff it does so among the observed
vectors. -/
theorem profitMaximizers_lower :
    D.profitMaximizers D.lowerProduction = {k | ∀ j, D.p k ⬝ᵥ D.y j ≤ D.p k ⬝ᵥ D.y k} := by
  ext k
  constructor
  · exact fun h j => h _ ((claim_6_2_hull_least _).1.2.2 ⟨j, rfl⟩)
  · intro h
    obtain ⟨-, h2, h3⟩ := halfspaces_spec (κ := Unit) (p := fun _ => D.p k)
      (fun _ => D.price_pos k) fun _ => D.p k ⬝ᵥ D.y k
    have := (claim_6_2_hull_least (Set.range D.y)).2 ⟨h2, h3, by
      rintro _ ⟨j, rfl⟩ -
      exact h j⟩
    exact fun y hy => this hy ()

/-- **Banker and Maindiratta** (p. 93). All observed vectors are feasible in the lower production
set, and as many of them as possible maximize profit: every observation that maximizes profit over
some production set containing the data does so over the lower one, whether or not the data are
rationalizable. -/
theorem claim_6_2_2_lower_optimal :
    (∀ k, D.y k ∈ D.lowerProduction) ∧ ∀ Y : Set (ι → ℝ), (∀ k, D.y k ∈ Y) →
      D.profitMaximizers Y ⊆ D.profitMaximizers D.lowerProduction ∧
      (Finite κ → (D.profitMaximizers Y).ncard ≤
        (D.profitMaximizers D.lowerProduction).ncard) := by
  refine ⟨fun k => (claim_6_2_hull_least _).1.2.2 ⟨k, rfl⟩, fun Y hY => ?_⟩
  have h : D.profitMaximizers Y ⊆ D.profitMaximizers D.lowerProduction := by
    rw [profitMaximizers_lower]
    exact fun k hk j => hk _ (hY j)
  exact ⟨h, fun _ => Set.ncard_le_ncard h (Set.toFinite _)⟩

/-- The version of Theorem 6.6 for data that need not be rationalizable: a convex and comprehensive
set contains the data and makes as many observations as possible maximize profit iff it lies between
the lower production set and the upper production set of the consistent observations. -/
theorem claim_6_2_2_bounds {Y : Set (ι → ℝ)} (h1 : Convex ℝ Y) (h2 : IsLowerSet Y) :
    ((∀ k, D.y k ∈ Y) ∧ D.profitMaximizers Y = D.profitMaximizers D.lowerProduction) ↔
      D.lowerProduction ⊆ Y ∧
        Y ⊆ {y | ∀ k ∈ D.profitMaximizers D.lowerProduction, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.y k} := by
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨(claim_6_2_hull_least _).2 ⟨h1, h2, ?_⟩, fun y hy k hk => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact h3 k
    · rw [← h4] at hk
      exact hk y hy
  · rintro ⟨h3, h4⟩
    have h5 : ∀ k, D.y k ∈ Y := fun k => h3 (D.claim_6_2_2_lower_optimal.1 k)
    exact ⟨h5, (D.claim_6_2_2_lower_optimal.2 Y h5).1.antisymm fun k hk y hy => h4 hy k hk⟩

omit [Fintype ι] in
/-- **Banker, Charnes and Cooper** (p. 93, footnote 4): the axioms convexity, comprehensivity,
feasibility of the data and minimality characterise the lower production set. -/
theorem claim_6_2_2_axioms (Y : Set (ι → ℝ)) :
    IsLeast {Z | Convex ℝ Z ∧ IsLowerSet Z ∧ ∀ k, D.y k ∈ Z} Y ↔ Y = D.lowerProduction := by
  have h : {Z : Set (ι → ℝ) | Convex ℝ Z ∧ IsLowerSet Z ∧ ∀ k, D.y k ∈ Z} =
      {Z | Convex ℝ Z ∧ IsLowerSet Z ∧ Set.range D.y ⊆ Z} := by
    ext Z
    simp [Set.range_subset_iff]
  rw [h]
  exact ⟨fun hY => hY.unique (claim_6_2_hull_least _), fun hY => hY ▸ claim_6_2_hull_least _⟩

/-- **Varian's measure** of the inefficiency of observation `k` relative to observation `j`,
p. 93. -/
noncomputable def varianMeasure (D : ProductionData κ ι) (k j : κ) : ℝ :=
  D.p k ⬝ᵥ D.y j / D.p k ⬝ᵥ D.y k - 1

/-- If the observed profit is positive, Varian's measure is the percentage gain in profit from
producing `y j` instead of `y k`, and it is positive exactly for a violation. -/
theorem claim_6_2_2_varian {k j : κ} (h : 0 < D.p k ⬝ᵥ D.y k) :
    D.p k ⬝ᵥ D.y j = (1 + D.varianMeasure k j) * (D.p k ⬝ᵥ D.y k) ∧
      (0 < D.varianMeasure k j ↔ D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) := by
  refine ⟨?_, ?_⟩
  · rw [varianMeasure, add_sub_cancel, div_mul_cancel₀ _ h.ne']
  · rw [varianMeasure, sub_pos, one_lt_div h]

/-- **The measure needs positive profits.** At a loss every violation has a negative measure. -/
theorem claim_6_2_2_varian_loss {k j : κ} (h : D.p k ⬝ᵥ D.y k < 0)
    (hv : D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) : D.varianMeasure k j < 0 := by
  rw [varianMeasure, sub_neg, div_lt_one_of_neg h]
  exact hv

/-- With zero observed profit a violation is no percentage gain at all. -/
theorem claim_6_2_2_varian_zero {k j : κ} (h : D.p k ⬝ᵥ D.y k = 0)
    (hv : D.p k ⬝ᵥ D.y k < D.p k ⬝ᵥ D.y j) (m : ℝ) :
    D.p k ⬝ᵥ D.y j ≠ (1 + m) * (D.p k ⬝ᵥ D.y k) := by
  rw [h] at hv ⊢
  rw [mul_zero]
  exact hv.ne'

/-- The claim of p. 93 that the measure is the percentage gain is false without a sign condition:
here a loss of `1` could have been a profit of `1`, and the measure is `- 2`. -/
theorem claim_6_2_2_varian_printed_false : ∃ D : ProductionData (Fin 2) (Fin 1),
    D.p 0 ⬝ᵥ D.y 0 < D.p 0 ⬝ᵥ D.y 1 ∧ D.varianMeasure 0 1 = -2 := by
  refine ⟨⟨![fun _ => -1, fun _ => 1], fun _ _ => 1, fun _ _ => one_pos⟩, ?_, ?_⟩ <;>
    norm_num [varianMeasure, dotProduct]

end ProductionData

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unobserved factors of production

Chambers and Echenique, *Revealed Preference Theory*, §6.2.1 (pp. 91-93): partial production
datasets, Theorem 6.10, Corollary 6.11 for conically independent prices and Corollary 6.12 for equal
prices of the unobserved goods, with the use of the Birkhoff-von Neumann theorem.

The observed goods are indexed by `μ` and the unobserved ones by `ν`; production takes place in
`μ ⊕ ν → ℝ`. The prices of the unobserved goods, written with the letter pi in the book, are `q`.
Corollary 6.12 needs at least one unobserved good and holds for any number of observations.
-/

namespace CE.DemandProduction

open CE.Foundations

/-- A **partial production dataset** (Chambers-Echenique, p. 91): net production `y k` of the
observed goods, and strictly positive prices `p k` of the observed and `q k` of the unobserved
goods. -/
structure PartialData (κ μ ν : Type*) where
  /-- the observed net production vectors -/
  y : κ → μ → ℝ
  /-- the prices of the observed goods -/
  p : κ → μ → ℝ
  /-- the prices of the unobserved goods -/
  q : κ → ν → ℝ
  p_pos : ∀ k i, 0 < p k i
  q_pos : ∀ k i, 0 < q k i

/-- Vectors are **conically independent** if none is in the convex cone spanned by the others,
p. 92. -/
def ConicallyIndependent {κ ι : Type*} (q : κ → ι → ℝ) : Prop :=
  ∀ j, q j ∉ PointedCone.hull ℝ (q '' {k | k ≠ j})

namespace PartialData

variable {κ μ ν : Type*}

/-- The production dataset obtained by filling in the unobserved quantities `x`. -/
def complete (P : PartialData κ μ ν) (x : κ → ν → ℝ) : ProductionData κ (μ ⊕ ν) where
  y := fun k => Sum.elim (P.y k) (x k)
  p := fun k => Sum.elim (P.p k) (P.q k)
  price_pos := fun k i => by
    rcases i with i | i
    · exact P.p_pos k i
    · exact P.q_pos k i

variable [Fintype μ] [Fintype ν]

/-- A partial dataset is **rationalizable** if some unobserved quantities make it so, p. 91. -/
def Rationalizable (P : PartialData κ μ ν) : Prop := ∃ x, (P.complete x).Rationalizable

/-- By Theorem 6.4 the rationalizing production set can be taken closed, convex and comprehensive,
p. 91. -/
theorem claim_6_2_1_closed_convex (P : PartialData κ μ ν) :
    P.Rationalizable ↔
      ∃ x Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ (P.complete x).Rationalizes Y :=
  exists_congr fun x => (ProductionData.theorem_6_4 (P.complete x)).out 2 3

/-- Rationalizability is the solvability of the linear inequalities of p. 91. -/
theorem rationalizable_iff_solution (P : PartialData κ μ ν) :
    P.Rationalizable ↔
      ∃ x : κ → ν → ℝ, ∀ j k, P.p k ⬝ᵥ (P.y j - P.y k) ≤ P.q k ⬝ᵥ (x k - x j) := by
  refine exists_congr fun x => ProductionData.rationalizable_iff.trans ?_
  refine forall_congr' fun j => forall_congr' fun k => ?_
  have h : ∀ l, (P.complete x).p k ⬝ᵥ (P.complete x).y l =
      P.p k ⬝ᵥ P.y l + P.q k ⬝ᵥ x l := fun l => by
    simp [complete, dotProduct, Fintype.sum_sum_type]
  rw [h, h, dotProduct_sub, dotProduct_sub]
  constructor <;> intro h <;> linarith

omit [Fintype μ] in
/-- The computation behind the necessity of the condition in Theorem 6.10, for the observations in
a finite set `s` and any bounds `c`. -/
theorem balance_of_solution (P : PartialData κ μ ν) (s : Finset κ) {x : κ → ν → ℝ}
    {c : κ → κ → ℝ} (hx : ∀ j ∈ s, ∀ k ∈ s, c j k ≤ P.q k ⬝ᵥ (x k - x j)) {Λ : κ → κ → ℝ}
    (hΛ : ∀ j k, 0 ≤ Λ j k)
    (hb : ∀ k ∈ s, ∑ j ∈ s, Λ j k • P.q k = ∑ j ∈ s, Λ k j • P.q j) :
    ∑ j ∈ s, ∑ k ∈ s, Λ j k * c j k ≤ 0 := by
  calc ∑ j ∈ s, ∑ k ∈ s, Λ j k * c j k
      ≤ ∑ j ∈ s, ∑ k ∈ s, Λ j k * (P.q k ⬝ᵥ (x k - x j)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hx j hj k hk) (hΛ j k)
    _ = ∑ k ∈ s, (∑ j ∈ s, Λ j k • P.q k) ⬝ᵥ x k - ∑ j ∈ s, (∑ k ∈ s, Λ j k • P.q k) ⬝ᵥ x j := by
        simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, sum_dotProduct,
          smul_dotProduct, smul_eq_mul]
        congr 1
        exact Finset.sum_comm
    _ = 0 := by
        rw [Finset.sum_congr rfl fun k hk => by rw [hb k hk], sub_self]

/-- **Theorem 6.10** (Chambers-Echenique, p. 91). A partial production dataset is rationalizable iff
every nonnegative matrix `Λ` with zero diagonal that balances the prices of the unobserved goods,
`∑ j, Λ j k • q k = ∑ j, Λ k j • q j` for all `k`, satisfies
`∑ j k, Λ j k * p k · (y j - y k) ≤ 0`. By the third statement the condition on the diagonal may be
dropped, as remarked on p. 92. -/
theorem theorem_6_10 [Fintype κ] (P : PartialData κ μ ν) :
    [P.Rationalizable,
      ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
        (∀ k, ∑ j, Λ j k • P.q k = ∑ j, Λ k j • P.q j) → (∀ k, Λ k k = 0) →
        ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0,
      ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
        (∀ k, ∑ j, Λ j k • P.q k = ∑ j, Λ k j • P.q j) →
        ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0].TFAE := by
  classical
  tfae_have 1 → 2 := fun h Λ hΛ hb _ => by
    obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    exact P.balance_of_solution Finset.univ (fun j _ k _ => hx j k) hΛ fun k _ => hb k
  tfae_have 2 → 3 := fun h Λ hΛ hb => by
    have h1 := h (fun j k => if j = k then 0 else Λ j k) (fun j k => by
      split_ifs
      · exact le_rfl
      · exact hΛ j k) (fun k => ?_) (fun k => by simp)
    · refine le_of_eq_of_le ?_ h1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hjk
      · subst hjk
        simp
      · rfl
    · have e1 : ∀ j, (if j = k then 0 else Λ j k) • P.q k =
          Λ j k • P.q k - if j = k then Λ k k • P.q k else 0 := fun j => by
        split_ifs with hjk
        · subst hjk
          simp
        · simp
      have e2 : ∀ j, (if k = j then 0 else Λ k j) • P.q j =
          Λ k j • P.q j - if k = j then Λ k k • P.q k else 0 := fun j => by
        split_ifs with hjk
        · subst hjk
          simp
        · simp
      simp only [e1, e2, Finset.sum_sub_distrib, hb k, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  tfae_have 3 → 1 := fun h => by
    rw [rationalizable_iff_solution]
    let B : κ × κ → κ × ν → ℝ := fun e t =>
      (if t.1 = e.2 then P.q e.2 t.2 else 0) - if t.1 = e.1 then P.q e.2 t.2 else 0
    have hB : ∀ (e : κ × κ) (θ : κ × ν → ℝ),
        B e ⬝ᵥ θ = P.q e.2 ⬝ᵥ ((fun i => θ (e.2, i)) - fun i => θ (e.1, i)) := fun e θ => by
      simp only [B, dotProduct, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Pi.sub_apply, mul_sub]
      congr 1 <;>
      · rw [Finset.sum_comm]
        simp
    obtain ⟨θ, hθ⟩ := (lemma_1_14_field B fun e => P.p e.2 ⬝ᵥ (P.y e.1 - P.y e.2)).2 (by
      rintro ⟨η, h0, h1, h2⟩
      refine absurd (h (fun j k => η (j, k)) (fun j k => h1 _) fun k => ?_) (not_le.2 ?_)
      · funext i
        have := h0 (k, i)
        simp only [B, Fintype.sum_prod_type, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
        rw [Finset.sum_comm (f := fun a b => if k = a then _ else _)] at this
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_eq_zero.1 this
      · rwa [Fintype.sum_prod_type] at h2)
    exact ⟨fun k i => θ (k, i), fun j k => by simpa only [hB] using hθ (j, k)⟩
  tfae_finish

/-! ### Conically independent prices -/

omit [Fintype μ] [Fintype ν] in
/-- A nonnegative combination of the other vectors is in the cone they span. -/
theorem sum_mem_hull [Fintype κ] {ι : Type*} (q : κ → ι → ℝ) {c : κ → ℝ} {k : κ}
    (hc : ∀ j, 0 ≤ c j) (hk : c k = 0) :
    ∑ j, c j • q j ∈ PointedCone.hull ℝ (q '' {j | j ≠ k}) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h : j = k
  · subst h
    rw [hk, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (⟨c j, hc j⟩ : {r : ℝ // 0 ≤ r})
      (Submodule.subset_span ⟨j, h, rfl⟩)

/-- **Corollary 6.11** (Chambers-Echenique, p. 92). If the prices of the unobserved goods are
conically independent, every partial production dataset is rationalizable. -/
theorem corollary_6_11 [Finite κ] (P : PartialData κ μ ν) (h : ConicallyIndependent P.q) :
    P.Rationalizable := by
  cases nonempty_fintype κ
  refine ((theorem_6_10 P).out 1 2).2 fun Λ hΛ hb h0 => ?_
  have hz : ∀ k j, Λ j k = 0 := fun k => by
    have hs : 0 ≤ ∑ j, Λ j k := Finset.sum_nonneg fun j _ => hΛ j k
    rcases hs.eq_or_lt with hs | hs
    · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hΛ j k).1 hs.symm j
        (Finset.mem_univ j)
    · refine absurd ?_ (h k)
      have h1 := sum_mem_hull P.q (c := fun j => (∑ j, Λ j k)⁻¹ * Λ k j) (k := k)
        (fun j => mul_nonneg (inv_nonneg.2 hs.le) (hΛ k j)) (by simp [h0])
      have h2 := hb k
      rw [← Finset.sum_smul] at h2
      simp only [← smul_smul, ← Finset.smul_sum, ← h2] at h1
      rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h1
  simp [hz]

/-- Linearly independent vectors are conically independent, p. 92. -/
theorem claim_6_2_1_linearIndependent {κ ι : Type*} {q : κ → ι → ℝ}
    (h : LinearIndependent ℝ q) : ConicallyIndependent q := fun j hj =>
  h.notMem_span_image (s := {k | k ≠ j}) (fun hn => hn rfl) (PointedCone.hull_le_span ℝ _ hj)

/-- Different points `(1, h, h ^ 2)` of a parabola are conically independent: the functional
`v ↦ v 2 - 2 h v 1 + h ^ 2 v 0` vanishes at the point of parameter `h` and is positive at the
others. -/
theorem conicallyIndependent_parabola {κ : Type*} {h : κ → ℝ} (hh : Function.Injective h) :
    ConicallyIndependent fun k => ![1, h k, h k ^ 2] := by
  intro j hj
  have key : ∀ v ∈ PointedCone.hull ℝ ((fun k => ![1, h k, h k ^ 2]) '' {k | k ≠ j}),
      v = 0 ∨ 0 < v 2 - 2 * h j * v 1 + h j ^ 2 * v 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, hk, rfl⟩ := hv
      refine Or.inr ?_
      have : 0 < (h k - h j) ^ 2 := by
        have := sub_ne_zero.2 (hh.ne hk)
        positivity
      simp only [Matrix.cons_val]
      linarith
    | zero => exact Or.inl rfl
    | add v w _ _ hv hw =>
      rcases hv with rfl | hv
      · simpa using hw
      · rcases hw with rfl | hw
        · rw [add_zero]
          exact Or.inr hv
        · refine Or.inr ?_
          simp only [Pi.add_apply]
          linarith
    | smul c v _ hv =>
      rcases hv with rfl | hv
      · exact Or.inl (smul_zero c)
      · rcases c.2.eq_or_lt with hc | hc
        · left
          have : c = 0 := Subtype.ext hc.symm
          rw [this, zero_smul]
        · right
          have := mul_pos hc hv
          change 0 < c.1 * v 2 - 2 * h j * (c.1 * v 1) + h j ^ 2 * (c.1 * v 0)
          linarith
  rcases key _ hj with h0 | h0
  · have := congrFun h0 0
    simp at this
  · simp only [Matrix.cons_val] at h0
    linarith

/-- The converse fails (p. 92), even for strictly positive price vectors: four points of a parabola
in three dimensions. -/
theorem claim_6_2_1_conicallyIndependent_weaker : ∃ q : Fin 4 → Fin 3 → ℝ, (∀ k i, 0 < q k i) ∧
    ConicallyIndependent q ∧ ¬ LinearIndependent ℝ q := by
  refine ⟨fun k => ![1, (k : ℕ) + 1, ((k : ℕ) + 1) ^ 2], fun k i => ?_,
    conicallyIndependent_parabola (h := fun k : Fin 4 => ((k : ℕ) : ℝ) + 1) fun j k h => ?_,
    fun h => ?_⟩
  · fin_cases i
    · exact one_pos
    · change (0 : ℝ) < (k : ℕ) + 1
      positivity
    · change (0 : ℝ) < ((k : ℕ) + 1) ^ 2
      positivity
  · simp only [add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  · have := h.fintype_card_le_finrank
    simp at this

/-! ### Equal prices -/

/-- **Corollary 6.12** (Chambers-Echenique, p. 93), for any number of observations and at least one
unobserved good. If the prices of the unobserved goods never change, the data are rationalizable
iff `∑ p (i l) · (y (i (l + 1)) - y (i l)) ≤ 0` for every closed sequence of observations. -/
theorem corollary_6_12 [Nonempty ν] (P : PartialData κ μ ν) (hq : ∀ j k, P.q j = P.q k) :
    P.Rationalizable ↔ ∀ (n : ℕ) (i : ℕ → κ), i n = i 0 →
      ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l)) ≤ 0 := by
  rw [rationalizable_iff_solution]
  constructor
  · rintro ⟨x, hx⟩ n i hi
    calc ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l))
        ≤ ∑ l ∈ Finset.range n, (P.q (i 0) ⬝ᵥ x (i l) - P.q (i 0) ⬝ᵥ x (i (l + 1))) :=
          Finset.sum_le_sum fun l _ => by
            rw [← dotProduct_sub, hq (i 0) (i l)]
            exact hx _ _
      _ = 0 := by rw [Finset.sum_range_sub', hi, sub_self]
  · intro h
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · exact ⟨fun k => hκ.elim k, fun j => hκ.elim j⟩
    let ρ : (μ → ℝ) → Set (μ → ℝ) := fun v => {z | ∃ k, P.y k = v ∧ z = -P.p k}
    have hρ : CyclicallyMonotone (Set.range P.y) ρ := fun n v z _ hz hn => by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have hz' : ∀ l, ∃ k, l < n → P.y k = v l ∧ z l = -P.p k := fun l => by
        by_cases hl : l < n
        · obtain ⟨k, hk⟩ := hz l hl
          exact ⟨k, fun _ => hk⟩
        · exact ⟨k₀, fun hl' => absurd hl' hl⟩
      choose i hi using hz'
      have h1 := h n (fun l => if l < n then i l else i 0) (by simp [hpos])
      have h2 : ∀ l ∈ Finset.range n, z l ⬝ᵥ (v (l + 1) - v l) =
          -(P.p (if l < n then i l else i 0) ⬝ᵥ (P.y (if l + 1 < n then i (l + 1) else i 0) -
            P.y (if l < n then i l else i 0))) := fun l hl => by
        have hl' := Finset.mem_range.1 hl
        have h3 : P.y (if l + 1 < n then i (l + 1) else i 0) = v (l + 1) := by
          split_ifs with h4
          · exact (hi _ h4).1
          · have : l + 1 = n := by lia
            rw [this, hn, (hi 0 hpos).1]
        rw [h3]
        simp only [hl', ↓reduceIte]
        rw [(hi l hl').2, (hi l hl').1, neg_dotProduct]
      rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
      exact neg_nonneg.2 h1
    obtain ⟨u, hu⟩ := hρ.exists_potential ⟨_, k₀, rfl⟩
      (Or.inl (by
        rintro _ ⟨k, rfl⟩
        exact ⟨_, k, rfl, rfl⟩))
    have hu := supergradient_of_isGLB hu
    obtain ⟨i₀⟩ := ‹Nonempty ν›
    classical
    refine ⟨fun k => Pi.single i₀ (u (P.y k) / P.q k₀ i₀), fun j k => ?_⟩
    have h1 := hu (P.y k) ⟨k, rfl⟩ (P.y j) ⟨j, rfl⟩ (-P.p k) ⟨k, rfl, rfl⟩
    have h2 := (P.q_pos k₀ i₀).ne'
    rw [neg_dotProduct, dotProduct_sub] at h1
    rw [hq k k₀]
    simp only [dotProduct_sub, dotProduct_single]
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
    linarith

/-- Without unobserved goods the cyclic condition of Corollary 6.12 is too weak: the weak axiom of
production is needed, observation by observation. -/
theorem corollary_6_12_needs_goods : ∃ P : PartialData (Fin 2) (Fin 1) (Fin 0),
    (∀ j k, P.q j = P.q k) ∧ ¬ P.Rationalizable ∧ ∀ (n : ℕ) (i : ℕ → Fin 2), i n = i 0 →
      ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l)) ≤ 0 := by
  refine ⟨⟨fun k _ => (k : ℕ), fun _ _ => 1, fun _ _ => 1, fun _ _ => one_pos,
    fun _ _ => one_pos⟩, fun _ _ => rfl, fun h => ?_, fun n i hi => ?_⟩
  · obtain ⟨x, hx⟩ := (rationalizable_iff_solution _).1 h
    have := hx 1 0
    norm_num [dotProduct] at this
  · have : ∀ l, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ ((fun _ => ((i (l + 1) : ℕ) : ℝ)) -
        fun _ => ((i l : ℕ) : ℝ)) = ((i (l + 1) : ℕ) : ℝ) - ((i l : ℕ) : ℝ) := fun l => by
      simp [dotProduct]
    simp only [this]
    rw [Finset.sum_range_sub (fun l => ((i l : ℕ) : ℝ)), hi, sub_self]

/-- **Profit maximization is testable with unobserved factors** (p. 91): the observed good becomes
cheaper, more of it is produced, and the prices of the unobserved good do not change. -/
theorem claim_6_2_1_restrictions :
    ∃ P : PartialData (Fin 2) (Fin 1) (Fin 1), ¬ P.Rationalizable := by
  refine ⟨⟨![fun _ => 0, fun _ => 1], ![fun _ => 2, fun _ => 1], fun _ _ => 1, fun k i => ?_,
    fun _ _ => one_pos⟩, fun h => ?_⟩
  · fin_cases k <;> simp
  · obtain ⟨x, hx⟩ := (rationalizable_iff_solution _).1 h
    have h1 := hx 0 1
    have h2 := hx 1 0
    norm_num [dotProduct] at h1 h2
    linarith

/-! ### Permutation matrices, p. 92 -/

omit [Fintype μ] [Fintype ν] in
/-- **The use of the Birkhoff-von Neumann theorem** (p. 92). A nonnegative matrix whose `k`-th row
and `k`-th column have the same sum, for every `k`, can be changed on the diagonal so that all
entries stay nonnegative and all rows and columns have the same sum, and the new matrix is a
nonnegative combination of permutation matrices. -/
theorem claim_6_2_1_birkhoff [Fintype κ] [DecidableEq κ] {Λ : κ → κ → ℝ}
    (hΛ : ∀ j k, 0 ≤ Λ j k) (hb : ∀ k, ∑ j, Λ j k = ∑ j, Λ k j) :
    ∃ (M : Matrix κ κ ℝ) (s : ℝ) (w : Equiv.Perm κ → ℝ), (∀ j k, j ≠ k → M j k = Λ j k) ∧
      (∀ j k, 0 ≤ M j k) ∧ (∀ j, ∑ k, M j k = s) ∧ (∀ k, ∑ j, M j k = s) ∧
      (∀ σ, 0 ≤ w σ) ∧ M = ∑ σ, w σ • σ.permMatrix ℝ := by
  set s := ∑ j, ∑ k, Λ j k with hs
  have hrow : ∀ j, 0 ≤ ∑ k, Λ j k := fun j => Finset.sum_nonneg fun k _ => hΛ j k
  have hle : ∀ j, ∑ k, Λ j k ≤ s := fun j =>
    Finset.single_le_sum (f := fun j => ∑ k, Λ j k) (fun j _ => hrow j) (Finset.mem_univ j)
  let M : Matrix κ κ ℝ := fun j k => Λ j k + if j = k then s - ∑ l, Λ j l else 0
  have h1 : ∀ j k, j ≠ k → M j k = Λ j k := fun j k h => by simp [M, h]
  have h2 : ∀ j k, 0 ≤ M j k := fun j k => by
    refine add_nonneg (hΛ j k) ?_
    split_ifs
    · exact sub_nonneg.2 (hle j)
    · exact le_rfl
  have h3 : ∀ j, ∑ k, M j k = s := fun j => by simp [M, Finset.sum_add_distrib]
  have h4 : ∀ k, ∑ j, M j k = s := fun k => by simp [M, Finset.sum_add_distrib, hb k]
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => hrow j
  rcases hs0.eq_or_lt with h0 | h0
  · refine ⟨M, s, fun _ => 0, h1, h2, h3, h4, fun _ => le_rfl, ?_⟩
    ext j k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h2 j k).1 ((h3 j).trans h0.symm) k
      (Finset.mem_univ k)
    simpa using this
  · obtain ⟨w, hw, -, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
      (M := s⁻¹ • M) (mem_doublyStochastic_iff_sum.2 ⟨fun j k =>
        mul_nonneg (inv_nonneg.2 h0.le) (h2 j k),
        fun j => by simp [← Finset.mul_sum, h3, h0.ne'],
        fun k => by simp [← Finset.mul_sum, h4, h0.ne']⟩)
    refine ⟨M, s, fun σ => s * w σ, h1, h2, h3, h4, fun σ => mul_nonneg h0.le (hw σ), ?_⟩
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [hw2, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-- **Corollary 6.12 through permutations**, by the route of p. 92: Theorem 6.10 and the
Birkhoff-von Neumann theorem. For finitely many observations and constant prices of at least one
unobserved good, the data are rationalizable iff no permutation of the observed production vectors
raises total profit. -/
theorem corollary_6_12_perm [Fintype κ] [Nonempty ν] (P : PartialData κ μ ν)
    (hq : ∀ j k, P.q j = P.q k) :
    P.Rationalizable ↔ ∀ σ : Equiv.Perm κ, ∑ k, P.p k ⬝ᵥ (P.y (σ k) - P.y k) ≤ 0 := by
  classical
  constructor
  · intro h σ
    obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · simp
    calc ∑ k, P.p k ⬝ᵥ (P.y (σ k) - P.y k)
        ≤ ∑ k, (P.q k₀ ⬝ᵥ x k - P.q k₀ ⬝ᵥ x (σ k)) := Finset.sum_le_sum fun k _ => by
          rw [← dotProduct_sub, hq k₀ k]
          exact hx _ _
      _ = 0 := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun k => P.q k₀ ⬝ᵥ x k, sub_self]
  · intro h
    refine ((theorem_6_10 P).out 1 3).2 fun Λ hΛ hb => ?_
    obtain ⟨i₀⟩ := ‹Nonempty ν›
    have hb' : ∀ k, ∑ j, Λ j k = ∑ j, Λ k j := fun k => by
      have h1 := hb k
      simp only [fun j => hq j k, ← Finset.sum_smul] at h1
      have h2 := congrFun h1 i₀
      exact mul_right_cancel₀ (P.q_pos k i₀).ne' h2
    obtain ⟨M, s, w, h1, -, -, -, h5, h6⟩ := claim_6_2_1_birkhoff hΛ hb'
    have e1 : ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) =
        ∑ j, ∑ k, M j k * (P.p k ⬝ᵥ (P.y j - P.y k)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        by_cases hjk : j = k
        · subst hjk
          simp
        · rw [h1 j k hjk]
    have e2 : ∑ j, ∑ k, M j k * (P.p k ⬝ᵥ (P.y j - P.y k)) =
        ∑ σ, w σ * ∑ j, P.p (σ j) ⬝ᵥ (P.y j - P.y (σ j)) := by
      simp only [h6, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, smul_eq_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [e1, e2]
    refine Finset.sum_nonpos fun σ _ => mul_nonpos_of_nonneg_of_nonpos (h5 σ) ?_
    have := h σ⁻¹
    rw [← Equiv.sum_comp σ] at this
    simpa using this

end PartialData

end CE.DemandProduction

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unobserved factors and infinite datasets

Chambers and Echenique, *Revealed Preference Theory*, Remark 6.8 (p. 90) says that each of the
results of §6.2 could be proved with infinite datasets. For Theorems 6.4, 6.6, 6.7, 6.9 and
Corollaries 6.5 and 6.12 this is true, and those results are stated for any number of observations
where they are proved. This module settles the other two results.

* The condition of Theorem 6.10, for matrices with finitely many nonzero entries, is necessary for
  any number of observations, but not sufficient for countably many.
* Corollary 6.11 holds for countably many observations and fails for uncountably many.
-/

namespace CE.DemandProduction

open CE.Foundations

namespace PartialData

/-- The condition of Theorem 6.10 on a finite set of observations. -/
def BalancedOn {κ μ ν : Type*} [Fintype μ] (P : PartialData κ μ ν) (s : Finset κ) : Prop :=
  ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
    (∀ k ∈ s, ∑ j ∈ s, Λ j k • P.q k = ∑ j ∈ s, Λ k j • P.q j) →
    ∑ j ∈ s, ∑ k ∈ s, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0

/-- **Remark 6.8 for Theorem 6.10**, the true half: for any number of observations the condition of
the theorem is necessary for every finite set of them. -/
theorem remark_6_8_theorem_6_10_necessary {κ μ ν : Type*} [Fintype μ] [Fintype ν]
    (P : PartialData κ μ ν) (h : P.Rationalizable) (s : Finset κ) : P.BalancedOn s := by
  obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
  exact fun Λ hΛ hb => P.balance_of_solution s (fun j _ k _ => hx j k) hΛ hb

/-- **Remark 6.8 is false for Theorem 6.10**: countably many observations that satisfy the condition
on every finite set but are not rationalizable. Observations `0` and `1` have output `0` and prices
`(2, 1)` and `(1, 2)` of two unobserved goods; observation `n ≥ 2` has output `n` and prices
`(3, 3)`. The first `n` observations need an unobserved quantity of order `n`. -/
theorem remark_6_8_theorem_6_10_printed_false : ∃ P : PartialData ℕ (Fin 1) (Fin 2),
    (∀ s, P.BalancedOn s) ∧ ¬ P.Rationalizable := by
  let Y : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then 0 else n
  let Q : ℕ → Fin 2 → ℝ := fun n => if n = 0 then ![2, 1] else if n = 1 then ![1, 2] else ![3, 3]
  let P : PartialData ℕ (Fin 1) (Fin 2) :=
    { y := fun n _ => Y n, p := fun _ _ => 1, q := Q, p_pos := fun _ _ => one_pos
      q_pos := fun n i => by
        simp only [Q]
        split_ifs <;> fin_cases i <;> norm_num }
  have hdot : ∀ j k, P.p k ⬝ᵥ (P.y j - P.y k) = Y j - Y k := fun j k => by simp [P, dotProduct]
  refine ⟨P, fun s Λ hΛ hb => ?_, fun h => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ n ∈ s, (n : ℝ) ≤ T :=
      ⟨∑ n ∈ s, (n : ℝ), fun n hn =>
        Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)) (fun n _ => Nat.cast_nonneg n) hn⟩
    let x : ℕ → Fin 2 → ℝ := fun n =>
      if n = 0 then ![|T|, -|T|] else if n = 1 then ![-|T|, |T|] else ![-(n : ℝ) / 6, -(n : ℝ) / 6]
    refine P.balance_of_solution s (x := x) (fun j hj k hk => ?_) hΛ hb
    have hj' := (hT j hj).trans (le_abs_self T)
    have hk' := (hT k hk).trans (le_abs_self T)
    have h0 := abs_nonneg T
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hdot]
    simp only [P, Q, Y, x, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  · obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    obtain ⟨n, hn⟩ := exists_nat_gt (P.q 1 ⬝ᵥ (x 1 - x 0))
    have h1 := hx (n + 2) 0
    have h2 := hx (n + 2) 1
    have h3 := hx 0 (n + 2)
    rw [hdot] at h1 h2 h3
    simp only [P, Q, Y, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, one_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_add,
      Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 hn
    linarith

/-! ### Corollary 6.11 for countable datasets -/

/-- A sequence chosen one term after the other: term `n` depends on the earlier terms. -/
noncomputable def chooseSeq {E : Type*} [Zero E] (G : ℕ → (ℕ → E) → E) (n : ℕ) : E :=
  G n fun m => if _ : m < n then chooseSeq G m else 0
termination_by n

/-- Finitely many lower bounds are met by a large multiple of positive numbers. -/
theorem exists_large_multiple {κ : Type*} (J : Finset κ) (a b : κ → ℝ) (hb : ∀ j ∈ J, 0 < b j) :
    ∃ T : ℝ, ∀ j ∈ J, a j ≤ T * b j := by
  refine ⟨∑ j ∈ J, |a j| / b j, fun j hj => ?_⟩
  have h := Finset.single_le_sum (f := fun j => |a j| / b j)
    (fun i hi => div_nonneg (abs_nonneg _) (hb i hi).le) hj
  calc a j ≤ |a j| := le_abs_self _
    _ = |a j| / b j * b j := (div_mul_cancel₀ _ (hb j hj).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (hb j hj).le

/-- One step of the construction: with conically independent prices the inequalities between an
observation `k` and finitely many others can be solved for `x k`, whatever the other quantities. -/
theorem exists_next {κ μ ν : Type*} [Fintype μ] [Fintype ν] (P : PartialData κ μ ν)
    (h : ConicallyIndependent P.q) (k : κ) (J : Finset κ) (hk : k ∉ J) (x : κ → ν → ℝ) :
    ∃ z : ν → ℝ, ∀ j ∈ J, P.p k ⬝ᵥ (P.y j - P.y k) ≤ P.q k ⬝ᵥ (z - x j) ∧
      P.p j ⬝ᵥ (P.y k - P.y j) ≤ P.q j ⬝ᵥ (x j - z) := by
  obtain ⟨d, h1, h2⟩ : ∃ d : ν → ℝ, 0 < P.q k ⬝ᵥ d ∧ ∀ j ∈ J, P.q j ⬝ᵥ d ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨η, hη, hb⟩ := (farkas_rows (fun j : J => P.q j) (P.q k)).1 fun θ hθ => by
      by_contra hlt
      obtain ⟨j, hj, hpos⟩ := hn (-θ) (by rw [dotProduct_neg]; linarith)
      rw [dotProduct_neg] at hpos
      linarith [hθ ⟨j, hj⟩]
    refine h k ?_
    have : P.q k = ∑ j : J, η j • P.q j := by
      funext i
      rw [hb i]
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨η j, hη j⟩ : {r : ℝ // 0 ≤ r})
      (Submodule.subset_span ⟨j, fun he => hk (he ▸ j.2), rfl⟩)
  have hν : Nonempty ν := by
    by_contra hν
    rw [not_nonempty_iff] at hν
    simp [dotProduct] at h1
  have hone : ∀ j, 0 < P.q j ⬝ᵥ fun _ => (1 : ℝ) := fun j =>
    Finset.sum_pos (fun i _ => mul_pos (P.q_pos j i) one_pos) Finset.univ_nonempty
  obtain ⟨T, hT⟩ := exists_large_multiple J
    (fun j => P.p j ⬝ᵥ (P.y k - P.y j) - P.q j ⬝ᵥ x j) (fun j => P.q j ⬝ᵥ fun _ => (1 : ℝ))
    fun j _ => hone j
  obtain ⟨R, hR⟩ := exists_large_multiple J
    (fun j => P.p k ⬝ᵥ (P.y j - P.y k) + P.q k ⬝ᵥ x j + T * (P.q k ⬝ᵥ fun _ => (1 : ℝ)))
    (fun _ => P.q k ⬝ᵥ d) fun _ _ => h1
  refine ⟨max R 0 • d - T • fun _ => 1, fun j hj => ⟨?_, ?_⟩⟩
  · have e1 := hR j hj
    have e2 := mul_le_mul_of_nonneg_right (le_max_left R 0) h1.le
    rw [dotProduct_sub (P.q k), dotProduct_sub (P.q k), dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    linarith
  · have e1 := hT j hj
    have e2 := mul_nonpos_of_nonneg_of_nonpos (le_max_right R 0) (h2 j hj)
    rw [dotProduct_sub (P.q j), dotProduct_sub (P.q j), dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    linarith

/-- **Remark 6.8 for Corollary 6.11**, the true part: with conically independent prices of the
unobserved goods, countably many observations are rationalizable. The unobserved quantities are
chosen one observation after the other. -/
theorem remark_6_8_corollary_6_11_countable {κ μ ν : Type*} [Countable κ] [Fintype μ] [Fintype ν]
    (P : PartialData κ μ ν) (h : ConicallyIndependent P.q) : P.Rationalizable := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  have hfin : ∀ n, {j | f j < n}.Finite := fun n =>
    Set.Finite.preimage hf.injOn (Set.finite_lt_nat n)
  choose z hz using fun k x => P.exists_next h k (hfin (f k)).toFinset (by simp) x
  let G : ℕ → (ℕ → ν → ℝ) → ν → ℝ := fun n prev =>
    if hn : ∃ k, f k = n then z hn.choose fun j => prev (f j) else 0
  let x : κ → ν → ℝ := fun k => chooseSeq G (f k)
  have hx : ∀ k, x k = z k fun j => if f j < f k then x j else 0 := fun k => by
    have hn : ∃ l, f l = f k := ⟨k, rfl⟩
    have hc : hn.choose = k := hf hn.choose_spec
    simp only [x]
    rw [chooseSeq]
    simp only [G, hn, ↓reduceDIte, hc, dite_eq_ite]
  rw [rationalizable_iff_solution]
  refine ⟨x, fun j k => ?_⟩
  rcases lt_trichotomy (f j) (f k) with hjk | hjk | hjk
  · have := (hz k (fun j => if f j < f k then x j else 0) j (by simpa using hjk)).1
    rwa [← hx k, ite_eq_left_of_eq_true _ _ (eq_true hjk)] at this
  · rw [hf hjk]
    simp
  · have := (hz j (fun k => if f k < f j then x k else 0) k (by simpa using hjk)).2
    rwa [← hx j, ite_eq_left_of_eq_true _ _ (eq_true hjk)] at this

/-! ### Uncountable datasets -/

/-- Two sequences that agree before `n` have Cantor sums that differ by `c ^ n` times the
difference of the sums of the tails. -/
theorem cantor_sub {c : ℝ} (h1 : 0 ≤ c) (h2 : c < 1) (n : ℕ) : ∀ f g : ℕ → Bool,
    (∀ k < n, f k = g k) → Cardinal.cantorFunction c f - Cardinal.cantorFunction c g =
      c ^ n * (Cardinal.cantorFunction c (fun k => f (k + n)) -
        Cardinal.cantorFunction c fun k => g (k + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f g h
    rw [Cardinal.cantorFunction_succ f h1 h2, Cardinal.cantorFunction_succ g h1 h2,
      h 0 (Nat.succ_pos n)]
    have := ih (fun k => f (k + 1)) (fun k => g (k + 1)) fun k hk => h (k + 1) (by lia)
    simp only [add_assoc, add_sub_add_left_eq_sub] at this ⊢
    rw [← mul_sub, this, pow_succ, add_comm n 1]
    ring

theorem cantor_bounds {c : ℝ} (h1 : 0 ≤ c) (h2 : c < 1) (f : ℕ → Bool) :
    0 ≤ Cardinal.cantorFunction c f ∧ Cardinal.cantorFunction c f ≤ (1 - c)⁻¹ := by
  refine ⟨tsum_nonneg fun n => Cardinal.cantorFunctionAux_nonneg h1, ?_⟩
  refine (Cardinal.cantorFunction_le h1 h2 (g := fun _ => true) fun _ _ => rfl).trans (le_of_eq ?_)
  rw [Cardinal.cantorFunction, ← tsum_geometric_of_lt_one h1 h2]
  exact tsum_congr fun n => Cardinal.cantorFunctionAux_true rfl

/-- With ratio `1 / 3`, sequences that first differ at `n` have sums at distance at least
`(1 / 3) ^ n / 2`. -/
theorem cantor_gap {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) (hn : f n ≠ g n) :
    (1 / 3 : ℝ) ^ n / 2 ≤
      |Cardinal.cantorFunction (1 / 3) f - Cardinal.cantorFunction (1 / 3) g| := by
  have key : ∀ f g : ℕ → Bool, f n = true → g n = false →
      1 / 2 ≤ Cardinal.cantorFunction (1 / 3) (fun k => f (k + n)) -
        Cardinal.cantorFunction (1 / 3) fun k => g (k + n) := fun f g hf hg => by
    rw [Cardinal.cantorFunction_succ (fun k => f (k + n)) (by norm_num) (by norm_num),
      Cardinal.cantorFunction_succ (fun k => g (k + n)) (by norm_num) (by norm_num)]
    simp only [zero_add, hf, hg, Bool.cond_true, Bool.cond_false]
    have b1 := (cantor_bounds (c := 1 / 3) (by norm_num) (by norm_num)
      fun k => f (k + 1 + n)).1
    have b2 := (cantor_bounds (c := 1 / 3) (by norm_num) (by norm_num)
      fun k => g (k + 1 + n)).2
    norm_num at b1 b2 ⊢
    linarith
  rw [cantor_sub (by norm_num) (by norm_num) n f g h, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) ^ n), div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases hf : f n <;> cases hg : g n
  · exact absurd (hf.trans hg.symm) hn
  · rw [abs_sub_comm]
    exact (key g f hg hf).trans (le_abs_self _)
  · exact (key f g hf hg).trans (le_abs_self _)
  · exact absurd (hf.trans hg.symm) hn

/-- With ratio `1 / 27`, sequences that agree before `n` have sums at distance at most
`2 * (1 / 27) ^ n`. -/
theorem cantor_close {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) :
    |Cardinal.cantorFunction (1 / 27) f - Cardinal.cantorFunction (1 / 27) g| ≤
      2 * (1 / 27 : ℝ) ^ n := by
  rw [cantor_sub (by norm_num) (by norm_num) n f g h, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 27) ^ n), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨a1, a2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) fun k => f (k + n)
  obtain ⟨b1, b2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) fun k => g (k + n)
  norm_num at a2 b2
  rw [abs_le]
  constructor <;> linarith

/-- **Remark 6.8 is false for Corollary 6.11 with uncountably many observations.** The observations
are the sequences `b` of zeros and ones. One observed good has price `1 + s b` and output `- s b`,
for the Cantor sum `s` of ratio `1 / 3`. Three unobserved goods have prices `(1, h, h ^ 2)`, for
`h = 1 +` the Cantor sum of ratio `1 / 27`. Unobserved quantities that rationalize the data would
be bounded on an infinite set of sequences. Two of these sequences agree up to a late date, and then
the difference of the unobserved prices is too small to make up for the observed goods. -/
theorem remark_6_8_corollary_6_11_printed_false :
    ∃ P : PartialData (ℕ → Bool) (Fin 1) (Fin 3), ConicallyIndependent P.q ∧
      ¬ P.Rationalizable := by
  let a : (ℕ → Bool) → ℝ := Cardinal.cantorFunction (1 / 3)
  let h : (ℕ → Bool) → ℝ := fun b => 1 + Cardinal.cantorFunction (1 / 27) b
  have ha : ∀ b, 0 ≤ a b := fun b => (cantor_bounds (by norm_num) (by norm_num) b).1
  have hh : ∀ b, 1 ≤ h b ∧ h b ≤ 3 := fun b => by
    obtain ⟨h1, h2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) b
    norm_num at h2
    simp only [h]
    constructor <;> linarith
  let P : PartialData (ℕ → Bool) (Fin 1) (Fin 3) :=
    { y := fun b _ => -a b, p := fun b _ => 1 + a b, q := fun b => ![1, h b, h b ^ 2]
      p_pos := fun b _ => by linarith [ha b]
      q_pos := fun b i => by
        have := (hh b).1
        fin_cases i
        · exact one_pos
        · change 0 < h b
          linarith
        · change 0 < h b ^ 2
          positivity }
  refine ⟨P, conicallyIndependent_parabola fun b b' hb => ?_, fun hr => ?_⟩
  · exact Cardinal.cantorFunction_injective (c := 1 / 27) (by norm_num) (by norm_num)
      (add_left_cancel hb)
  obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 hr
  have hm : ∀ b, ∃ m : ℕ, |x b 1| ≤ m ∧ |x b 2| ≤ m := fun b => by
    obtain ⟨m, hm⟩ := exists_nat_ge (max |x b 1| |x b 2|)
    exact ⟨m, (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  obtain ⟨m, hinf⟩ : ∃ m : ℕ, {b | |x b 1| ≤ m ∧ |x b 2| ≤ m}.Infinite := by
    by_contra hn
    push Not at hn
    have hc : (Set.univ : Set (ℕ → Bool)).Countable := by
      refine (Set.countable_iUnion fun m => (hn m).countable).mono fun b _ => ?_
      obtain ⟨m, hm⟩ := hm b
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := Set.countable_univ_iff.1 hc
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he fun n => !(e n n)
    have := congrFun hn n
    simp at this
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (112 * (m : ℝ)) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨b, hb, b', hb', hne, hag⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun b : ℕ → Bool => fun k : Fin n => b k) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    Set.finite_univ
  have hex : ∃ k, b k ≠ b' k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  set N := Nat.find hex with hN
  have hN1 : b N ≠ b' N := Nat.find_spec hex
  have hN2 : ∀ k < N, b k = b' k := fun k hk => not_not.1 (Nat.find_min hex hk)
  have hnN : n ≤ N := by
    by_contra hlt
    exact hN1 (congrFun hag ⟨N, not_le.1 hlt⟩)
  have g1 := cantor_gap hN2 hN1
  have g2 := cantor_close hN2
  have c1 := hx b b'
  have c2 := hx b' b
  simp only [P, dotProduct, Fin.sum_univ_one, Fin.sum_univ_three, Pi.sub_apply,
    Matrix.cons_val] at c1 c2
  have e1 : (a b - a b') ^ 2 ≤ (h b - h b') * (x b 1 - x b' 1) +
      (h b - h b') * ((h b + h b') * (x b 2 - x b' 2)) := by nlinarith
  have e2 : |h b - h b'| ≤ 2 * (1 / 27 : ℝ) ^ N := by simpa [h] using g2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e3 : |x b 1 - x b' 1| ≤ 2 * m := (abs_sub _ _).trans (by linarith [hb.1, hb'.1])
  have e4 : |x b 2 - x b' 2| ≤ 2 * m := (abs_sub _ _).trans (by linarith [hb.2, hb'.2])
  have e5 : |(h b + h b') * (x b 2 - x b' 2)| ≤ 6 * (2 * m) := by
    rw [abs_mul]
    refine mul_le_mul ?_ e4 (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (by linarith [(hh b).1, (hh b').1])]
    linarith [(hh b).2, (hh b').2]
  have e6 : (a b - a b') ^ 2 ≤ 2 * (1 / 27 : ℝ) ^ N * (14 * m) := by
    calc (a b - a b') ^ 2 ≤ (h b - h b') * ((x b 1 - x b' 1) +
          (h b + h b') * (x b 2 - x b' 2)) := by linarith
      _ ≤ |h b - h b'| * |(x b 1 - x b' 1) + (h b + h b') * (x b 2 - x b' 2)| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ _ := mul_le_mul e2 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have e7 : ((1 / 3 : ℝ) ^ N / 2) ^ 2 ≤ (a b - a b') ^ 2 := by
    rw [← sq_abs (a b - a b')]
    exact pow_le_pow_left₀ (by positivity) g1 2
  have e8 : (3 : ℝ) ^ n ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hnN
  have e9 : (1 / 27 : ℝ) ^ N = (1 / 3 : ℝ) ^ N * ((1 / 3 : ℝ) ^ N * (1 / 3 : ℝ) ^ N) := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have e10 : (1 / 3 : ℝ) ^ N * 3 ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  have hu : (0 : ℝ) < (1 / 3) ^ N := by positivity
  set u := (1 / 3 : ℝ) ^ N
  rw [e9] at e6
  have e11 : u ^ 2 ≤ u ^ 2 * (u * (112 * m)) := by nlinarith
  have e12 : 1 ≤ u * (112 * m) := by
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) (pow_pos hu 2)
    linarith
  have e13 : u * (112 * m) < u * 3 ^ N := mul_lt_mul_of_pos_left (hn.trans_le e8) hu
  linarith

end PartialData

end CE.DemandProduction

set_option linter.style.longLine false
#print axioms CE.DemandProduction.DiscreteDataset
#print axioms CE.DemandProduction.DiscreteDataset.mk
#print axioms CE.DemandProduction.DiscreteDataset.x
#print axioms CE.DemandProduction.DiscreteDataset.B
#print axioms CE.DemandProduction.DiscreteDataset.budget_subset
#print axioms CE.DemandProduction.DiscreteDataset.mem
#print axioms CE.DemandProduction.DiscreteDataset.maximal
#print axioms CE.DemandProduction.DiscreteDataset.lower
#print axioms CE.DemandProduction.DiscreteDataset.finite
#print axioms CE.DemandProduction.DiscreteDataset.bundle
#print axioms CE.DemandProduction.DiscreteDataset.Revealed
#print axioms CE.DemandProduction.DiscreteDataset.StrictlyRevealed
#print axioms CE.DemandProduction.DiscreteDataset.SARP
#print axioms CE.DemandProduction.DiscreteDataset.StronglyRationalizes
#print axioms CE.DemandProduction.DiscreteDataset.UtilityStronglyRationalizes
#print axioms CE.DemandProduction.DiscreteDataset.revealed_isOrderPair
#print axioms CE.DemandProduction.DiscreteDataset.Revealed.of_le
#print axioms CE.DemandProduction.DiscreteDataset.Revealed.not_lt
#print axioms CE.DemandProduction.DiscreteDataset.transGen_revealed_of_le
#print axioms CE.DemandProduction.DiscreteDataset.chain_revealed_or_le
#print axioms CE.DemandProduction.DiscreteDataset.SARP.acyclic_with_order
#print axioms CE.DemandProduction.DiscreteDataset.StronglyRationalizes.sarp
#print axioms CE.DemandProduction.DiscreteDataset.SARP.exists_monotonic
#print axioms CE.DemandProduction.DiscreteDataset.claim_4_1_theorem_3_9
#print axioms CE.DemandProduction.DiscreteDataset.UtilityStronglyRationalizes.exists_preference
#print axioms CE.DemandProduction.DiscreteDataset.SARP.exists_level
#print axioms CE.DemandProduction.discrete_pow_inequality
#print axioms CE.DemandProduction.raderUtility
#print axioms CE.DemandProduction.raderUtility_eq
#print axioms CE.DemandProduction.raderUtility_lt_iff
#print axioms CE.DemandProduction.discrete_rader_inequality
#print axioms CE.DemandProduction.discrete_transform_inequalities
#print axioms CE.DemandProduction.claim_4_1_supermodular_transform
#print axioms CE.DemandProduction.claim_4_3_rader_submodular
#print axioms CE.DemandProduction.claim_4_1_increments
#print axioms CE.DemandProduction.theorem_4_1
#print axioms CE.DemandProduction.theorem_4_1_lattice
#print axioms CE.DemandProduction.discreteExample
#print axioms CE.DemandProduction.theorem_4_1_instance
#print axioms CE.DemandProduction.IsCone
#print axioms CE.DemandProduction.HomotheticPref
#print axioms CE.DemandProduction.HomotheticUtility
#print axioms CE.DemandProduction.homotheticUtility_of_homogeneous
#print axioms CE.DemandProduction.HARP
#print axioms CE.DemandProduction.GeneralHARP
#print axioms CE.DemandProduction.HomotheticRevealed
#print axioms CE.DemandProduction.HomotheticStrictlyRevealed
#print axioms CE.DemandProduction.homotheticRevealed_isOrderPair
#print axioms CE.DemandProduction.generalHARP_iff_harp
#print axioms CE.DemandProduction.expenditure_nonneg
#print axioms CE.DemandProduction.expenditure_pos
#print axioms CE.DemandProduction.ne_zero_of_normalized
#print axioms CE.DemandProduction.claim_4_2_homotheticRevealed
#print axioms CE.DemandProduction.homotheticRevealed_acyclic
#print axioms CE.DemandProduction.generalHARP_of_acyclic
#print axioms CE.DemandProduction.exists_potential_of_cycles
#print axioms CE.DemandProduction.GeneralHARP.exists_numbers
#print axioms CE.DemandProduction.claim_4_2_utility
#print axioms CE.DemandProduction.normalizedDataset
#print axioms CE.DemandProduction.claim_4_2_normalization
#print axioms CE.DemandProduction.exists_homothetic_utility
#print axioms CE.DemandProduction.remark_4_3
#print axioms CE.DemandProduction.theorem_4_2
#print axioms CE.DemandProduction.theorem_4_2_utility
#print axioms CE.DemandProduction.claim_4_2_two_observations
#print axioms CE.DemandProduction.claim_4_2_supporting
#print axioms CE.DemandProduction.claim_4_2_harp_garp
#print axioms CE.DemandProduction.figure_4_2
#print axioms CE.DemandProduction.figure_4_2_projected
#print axioms CE.DemandProduction.isCone_nonneg
#print axioms CE.DemandProduction.claim_4_2_figure
#print axioms CE.DemandProduction.theorem_4_2_instance
#print axioms CE.DemandProduction.remark_4_3_printed_false
#print axioms CE.DemandProduction.remark_4_3_axiom_printed_false
#print axioms CE.DemandProduction.QuasilinearRationalizes
#print axioms CE.DemandProduction.QuasilinearRationalizable
#print axioms CE.DemandProduction.observedPrices
#print axioms CE.DemandProduction.observedPrices_eq
#print axioms CE.DemandProduction.observedPrices_cyclicallyMonotone_iff
#print axioms CE.DemandProduction.exists_quasilinear_utility
#print axioms CE.DemandProduction.theorem_4_6
#print axioms CE.DemandProduction.theorem_4_6_instance
#print axioms CE.DemandProduction.quasilinearSum
#print axioms CE.DemandProduction.theorem_4_6_potential
#print axioms CE.DemandProduction.theorem_4_6_potential_printed_false
#print axioms CE.DemandProduction.claim_4_2_quasilinear_budget
#print axioms CE.DemandProduction.claim_4_2_quasilinear_gradient
#print axioms CE.DemandProduction.quasilinearRationalizes_of_constrained
#print axioms CE.DemandProduction.remark_4_7
#print axioms CE.DemandProduction.remark_4_7_needs_positive
#print axioms CE.DemandProduction.concave_perturbation
#print axioms CE.DemandProduction.period
#print axioms CE.DemandProduction.additiveUtility
#print axioms CE.DemandProduction.AdditivelySeparable
#print axioms CE.DemandProduction.AdditivelyRationalizes
#print axioms CE.DemandProduction.claim_4_2_additive_preference
#print axioms CE.DemandProduction.dotProduct_period
#print axioms CE.DemandProduction.cyclicallyMonotone_of_additive
#print axioms CE.DemandProduction.proposition_4_5
#print axioms CE.DemandProduction.claim_4_2_one_observation
#print axioms CE.DemandProduction.claim_4_2_additive_testable
#print axioms CE.DemandProduction.firstGoods
#print axioms CE.DemandProduction.secondGoods
#print axioms CE.DemandProduction.productSpace
#print axioms CE.DemandProduction.pairBundle
#print axioms CE.DemandProduction.SeparableInFirst
#print axioms CE.DemandProduction.UtilitySeparableInFirst
#print axioms CE.DemandProduction.claim_4_2_separable_iff
#print axioms CE.DemandProduction.dotProduct_groups
#print axioms CE.DemandProduction.claim_4_2_subproblem
#print axioms CE.DemandProduction.separableSecond_subutility
#print axioms CE.DemandProduction.utilitySeparableInFirst_instance
#print axioms CE.DemandProduction.secondData
#print axioms CE.DemandProduction.macroData
#print axioms CE.DemandProduction.SeparableNumbers
#print axioms CE.DemandProduction.SeparableNumbers.mk
#print axioms CE.DemandProduction.SeparableNumbers.value_pos
#print axioms CE.DemandProduction.SeparableNumbers.sub_pos
#print axioms CE.DemandProduction.SeparableNumbers.mult_pos
#print axioms CE.DemandProduction.SeparableNumbers.sub_mult_pos
#print axioms CE.DemandProduction.SeparableNumbers.ineq_4_1
#print axioms CE.DemandProduction.SeparableNumbers.ineq_4_2
#print axioms CE.DemandProduction.SeparableRationalizes
#print axioms CE.DemandProduction.SeparableRationalizes.mk
#print axioms CE.DemandProduction.SeparableRationalizes.sub_continuous
#print axioms CE.DemandProduction.SeparableRationalizes.sub_concave
#print axioms CE.DemandProduction.SeparableRationalizes.agg_concave
#print axioms CE.DemandProduction.SeparableRationalizes.agg_strictMono
#print axioms CE.DemandProduction.SeparableRationalizes.continuous
#print axioms CE.DemandProduction.SeparableRationalizes.monotonic
#print axioms CE.DemandProduction.SeparableRationalizes.rationalizes
#print axioms CE.DemandProduction.SeparableRationalizes.concave
#print axioms CE.DemandProduction.macroData_excess
#print axioms CE.DemandProduction.macroData_garp_iff
#print axioms CE.DemandProduction.SeparableNumbers.exists_utility
#print axioms CE.DemandProduction.separable_multipliers
#print axioms CE.DemandProduction.convex_add_const_mem
#print axioms CE.DemandProduction.isConsumptionSpace_productSpace
#print axioms CE.DemandProduction.SeparableRationalizes.exists_multipliers
#print axioms CE.DemandProduction.exists_shift_pos
#print axioms CE.DemandProduction.SeparableRationalizes.exists_numbers
#print axioms CE.DemandProduction.theorem_4_4
#print axioms CE.DemandProduction.separableExample
#print axioms CE.DemandProduction.separableExample_ineq
#print axioms CE.DemandProduction.separableExample_budget
#print axioms CE.DemandProduction.printedSeparableData
#print axioms CE.DemandProduction.theorem_4_4_printed_false
#print axioms CE.DemandProduction.theorem_4_4_instance
#print axioms CE.DemandProduction.quahData
#print axioms CE.DemandProduction.claim_4_3_quah
#print axioms CE.DemandProduction.Orthant
#print axioms CE.DemandProduction.GeneratesDemand
#print axioms CE.DemandProduction.RationalDemand
#print axioms CE.DemandProduction.GeneratesIncomeDemand
#print axioms CE.DemandProduction.gross_demand_smul
#print axioms CE.DemandProduction.claim_4_2_4_homogeneous
#print axioms CE.DemandProduction.gross_demand_zero
#print axioms CE.DemandProduction.claim_4_2_4_normalization
#print axioms CE.DemandProduction.ExhaustsIncome
#print axioms CE.DemandProduction.DemandWeakAxiom
#print axioms CE.DemandProduction.demandData
#print axioms CE.DemandProduction.gross_generates
#print axioms CE.DemandProduction.gross_exhausts
#print axioms CE.DemandProduction.gross_sarp
#print axioms CE.DemandProduction.gross_generates_of_sarp
#print axioms CE.DemandProduction.gross_isUpperSet
#print axioms CE.DemandProduction.claim_4_2_4_rational_iff
#print axioms CE.DemandProduction.RationalDemand.exhausts
#print axioms CE.DemandProduction.RationalDemand.weakAxiom
#print axioms CE.DemandProduction.sarp_of_strictWarp_two_goods
#print axioms CE.DemandProduction.gross_rational_iff_weakAxiom
#print axioms CE.DemandProduction.GrossComplements
#print axioms CE.DemandProduction.claim_4_2_4_complements_income
#print axioms CE.DemandProduction.gross_dot
#print axioms CE.DemandProduction.claim_4_2_4_larger_budget
#print axioms CE.DemandProduction.claim_4_2_4_no_opposite_changes
#print axioms CE.DemandProduction.GrossConditionOne
#print axioms CE.DemandProduction.GrossConditionTwo
#print axioms CE.DemandProduction.claim_4_2_4_strengthens_warp
#print axioms CE.DemandProduction.GrossCompat
#print axioms CE.DemandProduction.GrossObservation
#print axioms CE.DemandProduction.gross_compat_of_conditions
#print axioms CE.DemandProduction.gross_extend
#print axioms CE.DemandProduction.gross_compat_unique
#print axioms CE.DemandProduction.gross_exists_demand
#print axioms CE.DemandProduction.gross_compat_mono
#print axioms CE.DemandProduction.gross_compat_weak
#print axioms CE.DemandProduction.gross_rational_of_compat
#print axioms CE.DemandProduction.theorem_4_8_sufficiency
#print axioms CE.DemandProduction.theorem_4_8_necessity
#print axioms CE.DemandProduction.theorem_4_8
#print axioms CE.DemandProduction.grossPair
#print axioms CE.DemandProduction.claim_4_2_4_extension
#print axioms CE.DemandProduction.figure_4_3_a
#print axioms CE.DemandProduction.claim_4_2_4_figure_4_3_a
#print axioms CE.DemandProduction.figure_4_3_c
#print axioms CE.DemandProduction.claim_4_2_4_figure_4_3_c
#print axioms CE.DemandProduction.theorem_4_8_instance
#print axioms CE.DemandProduction.GrossSubstitutes
#print axioms CE.DemandProduction.claim_4_2_4_substitutes_income
#print axioms CE.DemandProduction.ShareMonotone
#print axioms CE.DemandProduction.gross_substitutes_iff_share
#print axioms CE.DemandProduction.claim_4_2_4_segments
#print axioms CE.DemandProduction.GrossSubstitutesCondition
#print axioms CE.DemandProduction.theorem_4_9_necessity
#print axioms CE.DemandProduction.shareDemand
#print axioms CE.DemandProduction.shareDemand_spend
#print axioms CE.DemandProduction.shareDemand_exhausts
#print axioms CE.DemandProduction.gross_share_weak
#print axioms CE.DemandProduction.gross_substitutes_rational
#print axioms CE.DemandProduction.gross_smooth_step
#print axioms CE.DemandProduction.gross_smooth_steps
#print axioms CE.DemandProduction.gross_smooth_share
#print axioms CE.DemandProduction.theorem_4_9_sufficiency
#print axioms CE.DemandProduction.theorem_4_9
#print axioms CE.DemandProduction.claim_4_2_4_smooth_free
#print axioms CE.DemandProduction.figure_4_4
#print axioms CE.DemandProduction.claim_4_2_4_figure_4_4
#print axioms CE.DemandProduction.theorem_4_9_instance
#print axioms CE.DemandProduction.powerBudget
#print axioms CE.DemandProduction.observedBudget
#print axioms CE.DemandProduction.StrictlyInside
#print axioms CE.DemandProduction.power_not_subset
#print axioms CE.DemandProduction.power_garp_of_subset
#print axioms CE.DemandProduction.claim_5_2_nested
#print axioms CE.DemandProduction.claim_5_2_nested_interior
#print axioms CE.DemandProduction.claim_5_2_common_prices
#print axioms CE.DemandProduction.touchingData
#print axioms CE.DemandProduction.claim_5_2_nested_printed_false
#print axioms CE.DemandProduction.claim_5_2_nested_instance
#print axioms CE.DemandProduction.DeflatedRevealed
#print axioms CE.DemandProduction.DeflatedStrict
#print axioms CE.DemandProduction.DeflatedGARP
#print axioms CE.DemandProduction.efficientFactors
#print axioms CE.DemandProduction.afriatIndex
#print axioms CE.DemandProduction.deflationDistance
#print axioms CE.DemandProduction.efficientDistances
#print axioms CE.DemandProduction.varianIndex
#print axioms CE.DemandProduction.efficiency_cost_nonneg
#print axioms CE.DemandProduction.deflatedGARP_iff_matrix
#print axioms CE.DemandProduction.deflatedGARP_one
#print axioms CE.DemandProduction.DeflatedGARP.anti
#print axioms CE.DemandProduction.claim_5_1_2_theta_nonempty
#print axioms CE.DemandProduction.claim_5_1_1_small
#print axioms CE.DemandProduction.efficientFactors_zero
#print axioms CE.DemandProduction.efficientFactors_bddAbove
#print axioms CE.DemandProduction.afriatIndex_mem
#print axioms CE.DemandProduction.afriatIndex_pos
#print axioms CE.DemandProduction.claim_5_1_1_interval
#print axioms CE.DemandProduction.claim_5_1_1_garp_one
#print axioms CE.DemandProduction.claim_5_1_1_eq_one_iff
#print axioms CE.DemandProduction.deflationDistance_nonneg
#print axioms CE.DemandProduction.efficientDistances_bddBelow
#print axioms CE.DemandProduction.deflationDistance_const
#print axioms CE.DemandProduction.deflationDistance_coord
#print axioms CE.DemandProduction.claim_5_1_2_well_defined
#print axioms CE.DemandProduction.claim_5_1_2_garp_zero
#print axioms CE.DemandProduction.claim_5_1_2_compare
#print axioms CE.DemandProduction.claim_5_1_2_zero_iff
#print axioms CE.DemandProduction.matrixGARP_bool
#print axioms CE.DemandProduction.costRatio
#print axioms CE.DemandProduction.deflatedGARP_two
#print axioms CE.DemandProduction.claim_5_1_1_two
#print axioms CE.DemandProduction.claim_5_1_2_two
#print axioms CE.DemandProduction.crossingData
#print axioms CE.DemandProduction.crossing_indices
#print axioms CE.DemandProduction.efficiency_nonneg
#print axioms CE.DemandProduction.claim_5_1_1_figure_5_1
#print axioms CE.DemandProduction.figure_5_2_x
#print axioms CE.DemandProduction.figure_5_2_z
#print axioms CE.DemandProduction.claim_5_1_3_figure_5_2_indices
#print axioms CE.DemandProduction.boundaryViolation
#print axioms CE.DemandProduction.claim_5_1_1_one_not_garp
#print axioms CE.DemandProduction.deleteObservations
#print axioms CE.DemandProduction.deletionNumbers
#print axioms CE.DemandProduction.houtmanMaks
#print axioms CE.DemandProduction.deletion_garp_of_subsingleton
#print axioms CE.DemandProduction.deletion_garp
#print axioms CE.DemandProduction.claim_5_4_houtman_maks
#print axioms CE.DemandProduction.claim_5_4_houtman_maks_zero
#print axioms CE.DemandProduction.claim_5_4_houtman_maks_figure_5_2
#print axioms CE.DemandProduction.IsViolation
#print axioms CE.DemandProduction.IsViolation.mk
#print axioms CE.DemandProduction.IsViolation.weak
#print axioms CE.DemandProduction.IsViolation.strict
#print axioms CE.DemandProduction.pumpedMoney
#print axioms CE.DemandProduction.moneyPumpIndex
#print axioms CE.DemandProduction.pump_reach
#print axioms CE.DemandProduction.pump_not_matrixGARP
#print axioms CE.DemandProduction.claim_5_1_3_violation_iff
#print axioms CE.DemandProduction.pumpedMoney_eq
#print axioms CE.DemandProduction.IsViolation.expenditure_pos
#print axioms CE.DemandProduction.claim_5_1_3_money_pump
#print axioms CE.DemandProduction.claim_5_1_3_bounds
#print axioms CE.DemandProduction.claim_5_1_3_average
#print axioms CE.DemandProduction.claim_5_1_3_weakest_link
#print axioms CE.DemandProduction.pump_two
#print axioms CE.DemandProduction.claim_5_1_3_two
#print axioms CE.DemandProduction.claim_5_1_3_two_printed_false
#print axioms CE.DemandProduction.claim_5_1_3_figure_5_2
#print axioms CE.DemandProduction.claim_5_1_3_positive_not_violation
#print axioms CE.DemandProduction.budgetLine
#print axioms CE.DemandProduction.budgetUniform
#print axioms CE.DemandProduction.violatingChoices
#print axioms CE.DemandProduction.bronarsIndex
#print axioms CE.DemandProduction.power_violating_iff
#print axioms CE.DemandProduction.budgetLine_measurable
#print axioms CE.DemandProduction.claim_5_2_1_le_one
#print axioms CE.DemandProduction.power_ae_line
#print axioms CE.DemandProduction.lineData
#print axioms CE.DemandProduction.claim_5_2_1_nested_zero
#print axioms CE.DemandProduction.budgetShares
#print axioms CE.DemandProduction.claim_5_2_1_shares
#print axioms CE.DemandProduction.claim_5_2_1_second_method
#print axioms CE.DemandProduction.shareBundle
#print axioms CE.DemandProduction.shareBundle_eq
#print axioms CE.DemandProduction.budgetLine_eq_image
#print axioms CE.DemandProduction.claim_5_2_1_uniform_shares
#print axioms CE.DemandProduction.budgetUniform_univ
#print axioms CE.DemandProduction.power_ae_pos
#print axioms CE.DemandProduction.claim_5_2_1_nested_two_goods
#print axioms CE.DemandProduction.crossingPrices
#print axioms CE.DemandProduction.claim_5_2_1_crossing
#print axioms CE.DemandProduction.IsEngelCurve
#print axioms CE.DemandProduction.IsEngelCurve.mk
#print axioms CE.DemandProduction.IsEngelCurve.nonneg
#print axioms CE.DemandProduction.IsEngelCurve.observed
#print axioms CE.DemandProduction.IsEngelCurve.normal
#print axioms CE.DemandProduction.IsEngelCurve.budget
#print axioms CE.DemandProduction.isEngelCurve_ray
#print axioms CE.DemandProduction.claim_5_2_2_continuous
#print axioms CE.DemandProduction.engel_cost_strictMono
#print axioms CE.DemandProduction.claim_5_2_2_income_equation
#print axioms CE.DemandProduction.IsAdjustment
#print axioms CE.DemandProduction.IsAdjustment.mk
#print axioms CE.DemandProduction.IsAdjustment.nonneg
#print axioms CE.DemandProduction.IsAdjustment.base
#print axioms CE.DemandProduction.IsAdjustment.before
#print axioms CE.DemandProduction.IsAdjustment.after
#print axioms CE.DemandProduction.claim_5_2_2_adjustment_unique
#print axioms CE.DemandProduction.IsAdjustment.distinguished
#print axioms CE.DemandProduction.claim_5_2_2_chain
#print axioms CE.DemandProduction.engel_income_before
#print axioms CE.DemandProduction.engel_income_after
#print axioms CE.DemandProduction.proposition_5_1_any
#print axioms CE.DemandProduction.proposition_5_1
#print axioms CE.DemandProduction.adjustedData
#print axioms CE.DemandProduction.claim_5_2_2_never_eliminates
#print axioms CE.DemandProduction.nestedData
#print axioms CE.DemandProduction.claim_5_2_2_figure_5_3
#print axioms CE.DemandProduction.InputOutputData
#print axioms CE.DemandProduction.InputOutputData.mk
#print axioms CE.DemandProduction.InputOutputData.y
#print axioms CE.DemandProduction.InputOutputData.x
#print axioms CE.DemandProduction.InputOutputData.p
#print axioms CE.DemandProduction.InputOutputData.input_nonneg
#print axioms CE.DemandProduction.InputOutputData.price_pos
#print axioms CE.DemandProduction.cost_dot_lt
#print axioms CE.DemandProduction.cost_dot_le
#print axioms CE.DemandProduction.cost_dot_pos
#print axioms CE.DemandProduction.cost_numbers
#print axioms CE.DemandProduction.exists_strictMono_extension
#print axioms CE.DemandProduction.cost_sum_spec
#print axioms CE.DemandProduction.InputOutputData.CostRationalizes
#print axioms CE.DemandProduction.InputOutputData.CostAxiom
#print axioms CE.DemandProduction.InputOutputData.toDataset
#print axioms CE.DemandProduction.InputOutputData.CostRationalizes.costAxiom
#print axioms CE.DemandProduction.InputOutputData.CostAxiom.exists_numbers
#print axioms CE.DemandProduction.InputOutputData.afriatUtility_cost
#print axioms CE.DemandProduction.InputOutputData.theorem_6_1
#print axioms CE.DemandProduction.InputOutputData.claim_6_1_garp
#print axioms CE.DemandProduction.InputOutputData.claim_6_1_garp_not_sufficient
#print axioms CE.DemandProduction.InputOutputData.claim_6_3_weakly_monotonic
#print axioms CE.DemandProduction.InputOutputData.claim_6_3_weakly_monotonic_weaker
#print axioms CE.DemandProduction.cost_multiplier
#print axioms CE.DemandProduction.InputOutputData.ConcaveCostAxiom
#print axioms CE.DemandProduction.InputOutputData.NonnegCostAxiom
#print axioms CE.DemandProduction.InputOutputData.CostRationalizes.concave_bound
#print axioms CE.DemandProduction.InputOutputData.cost_sum_nonneg
#print axioms CE.DemandProduction.InputOutputData.cost_normalize
#print axioms CE.DemandProduction.InputOutputData.cost_sum_update
#print axioms CE.DemandProduction.InputOutputData.ConcaveCostAxiom.exists_multipliers
#print axioms CE.DemandProduction.InputOutputData.NonnegCostAxiom.exists_multipliers
#print axioms CE.DemandProduction.InputOutputData.theorem_6_2
#print axioms CE.DemandProduction.InputOutputData.theorem_6_3
#print axioms CE.DemandProduction.InputOutputData.NonnegCostAxiom.output
#print axioms CE.DemandProduction.oneInputData
#print axioms CE.DemandProduction.cost_one_input
#print axioms CE.DemandProduction.claim_6_1_one_input_example
#print axioms CE.DemandProduction.claim_6_1_concave_not_pairs
#print axioms CE.DemandProduction.theorem_6_3_instance
#print axioms CE.DemandProduction.ProductionData
#print axioms CE.DemandProduction.ProductionData.mk
#print axioms CE.DemandProduction.ProductionData.y
#print axioms CE.DemandProduction.ProductionData.p
#print axioms CE.DemandProduction.ProductionData.price_pos
#print axioms CE.DemandProduction.ConstantReturns
#print axioms CE.DemandProduction.comprehensiveHull
#print axioms CE.DemandProduction.claim_6_2_hull_least
#print axioms CE.DemandProduction.claim_6_2_hull_mem_iff
#print axioms CE.DemandProduction.claim_6_2_hull_closed
#print axioms CE.DemandProduction.ProductionData.Rationalizes
#print axioms CE.DemandProduction.ProductionData.Rationalizable
#print axioms CE.DemandProduction.ProductionData.ProfitAxiom
#print axioms CE.DemandProduction.ProductionData.lowerProduction
#print axioms CE.DemandProduction.ProductionData.upperProduction
#print axioms CE.DemandProduction.ProductionData.comp
#print axioms CE.DemandProduction.ProductionData.halfspaces_spec
#print axioms CE.DemandProduction.ProductionData.upperProduction_spec
#print axioms CE.DemandProduction.ProductionData.rationalizes_iff
#print axioms CE.DemandProduction.ProductionData.Rationalizes.profitAxiom
#print axioms CE.DemandProduction.ProductionData.ProfitAxiom.upper
#print axioms CE.DemandProduction.ProductionData.theorem_6_4
#print axioms CE.DemandProduction.ProductionData.rationalizable_iff
#print axioms CE.DemandProduction.ProductionData.claim_6_2_hull_rationalizes
#print axioms CE.DemandProduction.ProductionData.claim_6_2_lower_rationalizes
#print axioms CE.DemandProduction.ProductionData.corollary_6_5
#print axioms CE.DemandProduction.ProductionData.corollary_6_5_hull
#print axioms CE.DemandProduction.ProductionData.corollary_6_5_hull_printed_false
#print axioms CE.DemandProduction.ProductionData.claim_6_2_pairs
#print axioms CE.DemandProduction.ProductionData.theorem_6_6
#print axioms CE.DemandProduction.ProductionData.claim_6_2_lower_subset_upper
#print axioms CE.DemandProduction.ProductionData.theorem_6_7
#print axioms CE.DemandProduction.ProductionData.claim_6_2_constant_returns
#print axioms CE.DemandProduction.ProductionData.claim_6_2_cone
#print axioms CE.DemandProduction.ProductionData.parabola
#print axioms CE.DemandProduction.ProductionData.parabola_profitAxiom
#print axioms CE.DemandProduction.ProductionData.figure_6_2
#print axioms CE.DemandProduction.ProductionData.remark_6_8_lower_not_closed
#print axioms CE.DemandProduction.ProductionData.theorem_6_7_instance
#print axioms CE.DemandProduction.NonlinearData
#print axioms CE.DemandProduction.NonlinearData.mk
#print axioms CE.DemandProduction.NonlinearData.y
#print axioms CE.DemandProduction.NonlinearData.g
#print axioms CE.DemandProduction.NonlinearData.monotone
#print axioms CE.DemandProduction.NonlinearData.continuous
#print axioms CE.DemandProduction.NonlinearData.Rationalizes
#print axioms CE.DemandProduction.theorem_6_9
#print axioms CE.DemandProduction.ProductionData.toNonlinear
#print axioms CE.DemandProduction.ProductionData.toNonlinear_rationalizes
#print axioms CE.DemandProduction.EnvyFree
#print axioms CE.DemandProduction.claim_6_2_envyFree
#print axioms CE.DemandProduction.theorem_6_9_instance
#print axioms CE.DemandProduction.claim_6_2_1_profit_convex
#print axioms CE.DemandProduction.ProductionData.profitMaximizers
#print axioms CE.DemandProduction.ProductionData.profitMaximizers_lower
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_lower_optimal
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_bounds
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_axioms
#print axioms CE.DemandProduction.ProductionData.varianMeasure
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_varian
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_varian_loss
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_varian_zero
#print axioms CE.DemandProduction.ProductionData.claim_6_2_2_varian_printed_false
#print axioms CE.DemandProduction.PartialData
#print axioms CE.DemandProduction.PartialData.mk
#print axioms CE.DemandProduction.PartialData.y
#print axioms CE.DemandProduction.PartialData.p
#print axioms CE.DemandProduction.PartialData.q
#print axioms CE.DemandProduction.PartialData.p_pos
#print axioms CE.DemandProduction.PartialData.q_pos
#print axioms CE.DemandProduction.ConicallyIndependent
#print axioms CE.DemandProduction.PartialData.complete
#print axioms CE.DemandProduction.PartialData.Rationalizable
#print axioms CE.DemandProduction.PartialData.claim_6_2_1_closed_convex
#print axioms CE.DemandProduction.PartialData.rationalizable_iff_solution
#print axioms CE.DemandProduction.PartialData.balance_of_solution
#print axioms CE.DemandProduction.PartialData.theorem_6_10
#print axioms CE.DemandProduction.PartialData.sum_mem_hull
#print axioms CE.DemandProduction.PartialData.corollary_6_11
#print axioms CE.DemandProduction.PartialData.claim_6_2_1_linearIndependent
#print axioms CE.DemandProduction.PartialData.conicallyIndependent_parabola
#print axioms CE.DemandProduction.PartialData.claim_6_2_1_conicallyIndependent_weaker
#print axioms CE.DemandProduction.PartialData.corollary_6_12
#print axioms CE.DemandProduction.PartialData.corollary_6_12_needs_goods
#print axioms CE.DemandProduction.PartialData.claim_6_2_1_restrictions
#print axioms CE.DemandProduction.PartialData.claim_6_2_1_birkhoff
#print axioms CE.DemandProduction.PartialData.corollary_6_12_perm
#print axioms CE.DemandProduction.PartialData.BalancedOn
#print axioms CE.DemandProduction.PartialData.remark_6_8_theorem_6_10_necessary
#print axioms CE.DemandProduction.PartialData.remark_6_8_theorem_6_10_printed_false
#print axioms CE.DemandProduction.PartialData.chooseSeq
#print axioms CE.DemandProduction.PartialData.exists_large_multiple
#print axioms CE.DemandProduction.PartialData.exists_next
#print axioms CE.DemandProduction.PartialData.remark_6_8_corollary_6_11_countable
#print axioms CE.DemandProduction.PartialData.cantor_sub
#print axioms CE.DemandProduction.PartialData.cantor_bounds
#print axioms CE.DemandProduction.PartialData.cantor_gap
#print axioms CE.DemandProduction.PartialData.cantor_close
#print axioms CE.DemandProduction.PartialData.remark_6_8_corollary_6_11_printed_false
