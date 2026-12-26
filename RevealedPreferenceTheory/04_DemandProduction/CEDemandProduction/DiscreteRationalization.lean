/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import CEFoundations.UtilityRepresentation
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SupClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import TopkisSupermodularFunctions.Definitions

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
