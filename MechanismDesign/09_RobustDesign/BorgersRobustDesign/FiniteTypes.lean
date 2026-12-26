/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.Hierarchies
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice

/-!
# The space of finite types

Börgers, *An Introduction to the Theory of Mechanism Design*, Definition 10.6 (pp. 176-177).

A payoff type with a hierarchy of beliefs is a *finite type* if it is the payoff type and the
hierarchy of a type in a finite type space (`IsFiniteType`). For all nonempty sets of payoff types,
`finiteTypes` is the type space `𝒯⁺` of all finite types: the belief of a finite type is the image
of the belief of any type which realises it, and this does not depend on the realisation
(`finiteTypes_belief`). The hierarchy of beliefs of the type `(θᵢ, bᵢ)` is `bᵢ`
(`finiteTypes_hierarchy`), as Definition 10.6 and the definition of the universal type space ask.

The space of finite types has all the properties which the chapter uses:
every type vector lies in a finite belief-closed subset (`finiteTypes_isLocallyFinite`, p. 181), and
every belief of finite support is held together with every payoff type
(`finiteTypes_isBeliefComplete`), hence it has a large variety of certainties
(`finiteTypes_largeVariety`, p. 177). It contains an image of every finite type space
(`toFiniteType`).

**Departure.** The book defines `𝒯⁺` as a subset of the universal type space, which is not available
here. The definition by hierarchies gives the same types, since the hierarchies of finite types have
finite support at every level.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} {Θ : ι → Type u}

/-! ## Consequences of belief completeness -/

namespace TypeSpace

variable {T : ι → Type*} {𝒯 : TypeSpace Θ T}

/-- There is a belief about the types of the others. -/
theorem nonempty_lottery (𝒯 : TypeSpace Θ T) (i : ι) : Nonempty (Lottery (Others T i)) :=
  ⟨dirac fun j => (𝒯.nonempty j).some⟩

theorem IsBeliefComplete.everyPayoffType (h : 𝒯.IsBeliefComplete) : 𝒯.EveryPayoffType :=
  fun i x => (h i x (𝒯.nonempty_lottery i).some).imp fun _ hy => hy.1

theorem IsBeliefComplete.payoffTypesFree (h : 𝒯.IsBeliefComplete) : 𝒯.PayoffTypesFree :=
  fun i y x => h i x (𝒯.belief i y)

/-- In a belief-complete type space every payoff type of `i` is combined with certainty about the
payoff types of the others: such a space has a large variety of certainties (Börgers, p. 177). -/
theorem IsBeliefComplete.largeVariety (h : 𝒯.IsBeliefComplete) :
    𝒯.LargeVarietyOfCertainties := by
  intro i x η
  choose ζ hζ using fun j : {j // j ≠ i} => h.everyPayoffType j (η j)
  obtain ⟨y, hy, hb⟩ := h i x (dirac ζ)
  refine ⟨y, hy, prob_eq_one_iff.2 fun ζ' hζ' => ?_⟩
  rw [hb, mem_support_dirac] at hζ'
  subst hζ'
  exact funext hζ

/-- With a large variety of certainties every payoff type occurs. -/
theorem LargeVarietyOfCertainties.everyPayoffType (h : 𝒯.LargeVarietyOfCertainties) :
    𝒯.EveryPayoffType := fun i x =>
  (h i x fun j => 𝒯.payoffType j (𝒯.nonempty j).some).imp fun _ hy => hy.1

/-- Finitely many belief-closed subsets can be united. -/
theorem isBeliefClosed_iUnion {K : Type*} {C : K → (i : ι) → Set (T i)}
    (h : ∀ k, 𝒯.IsBeliefClosed (C k)) : 𝒯.IsBeliefClosed fun i => ⋃ k, C k i := by
  simp only [isBeliefClosed_iff] at h ⊢
  intro i x hx η hη j
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨k, h k i x hk η hη j⟩

theorem isBeliefClosed_univ (𝒯 : TypeSpace Θ T) : 𝒯.IsBeliefClosed fun _ => Set.univ :=
  𝒯.isBeliefClosed_iff.2 fun _ _ _ _ _ _ => trivial

/-- A finite type space is locally finite. -/
theorem isLocallyFinite_of_finite [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) : 𝒯.IsLocallyFinite :=
  fun _ => ⟨fun _ => Set.univ, 𝒯.isBeliefClosed_univ, fun _ => Set.finite_univ, fun _ => trivial⟩

/-- The image of a type space under bijections of the sets of types. -/
noncomputable def relabel {T' : ι → Type*} (𝒯 : TypeSpace Θ T) (e : (i : ι) → T i ≃ T' i) :
    TypeSpace Θ T' where
  nonempty i := (𝒯.nonempty i).map (e i)
  payoffType i y := 𝒯.payoffType i ((e i).symm y)
  belief i y := (𝒯.belief i ((e i).symm y)).map (mapOthers (fun j => e j) i)

theorem hierarchy_relabel {T' : ι → Type*} (𝒯 : TypeSpace Θ T) (e : (i : ι) → T i ≃ T' i)
    (i : ι) (x : T i) : (𝒯.relabel e).hierarchy i (e i x) = 𝒯.hierarchy i x :=
  hierarchy_eq_of_morphism 𝒯.isBeliefClosed_univ (fun j => e j)
    (fun i x _ => by simp [relabel]) (fun i x _ => by simp [relabel]) (Set.mem_univ x)

end TypeSpace

/-! ## Finite types -/

/-- **Definition 10.6** (Börgers, p. 177), first part. The payoff type `p.1` with the hierarchy of
beliefs `p.2` is a finite type: it occurs in a finite type space. (Finite sets of types are
represented by `Fin n`; see `isFiniteType_of_finite` for the general case.) -/
def IsFiniteType (i : ι) (p : Θ i × Hierarchy Θ i) : Prop :=
  ∃ (n : ι → ℕ) (𝒯 : TypeSpace Θ fun j => Fin (n j)) (x : Fin (n i)),
    𝒯.payoffType i x = p.1 ∧ 𝒯.hierarchy i x = p.2

/-- Every type of a finite type space is a finite type. -/
theorem isFiniteType_of_finite {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : IsFiniteType i (𝒯.payoffType i x, 𝒯.hierarchy i x) := by
  choose n e using fun j => Finite.exists_equiv_fin (T j)
  exact ⟨n, 𝒯.relabel fun j => (e j).some, (e i).some x, by simp [TypeSpace.relabel],
    𝒯.hierarchy_relabel _ i x⟩

/-- The set `Tᵢ⁺` of the finite types of agent `i` (Börgers, p. 177). -/
def FiniteType (Θ : ι → Type u) (i : ι) : Type (max u v) :=
  {p : Θ i × Hierarchy Θ i // IsFiniteType i p}

/-- The finite type given by a type of a finite type space. -/
noncomputable def toFiniteType {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : FiniteType Θ i :=
  ⟨(𝒯.payoffType i x, 𝒯.hierarchy i x), isFiniteType_of_finite 𝒯 i x⟩

/-- The belief about the finite types of the others does not depend on the finite type space in
which a type is realised. -/
theorem map_toFiniteType_eq {T T' : ι → Type*} [∀ i, Finite (T i)] [∀ i, Finite (T' i)]
    {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'} {i : ι} {x : T i} {x' : T' i}
    (h : 𝒯.hierarchy i x = 𝒯'.hierarchy i x') :
    (𝒯.belief i x).map (mapOthers (toFiniteType 𝒯) i) =
      (𝒯'.belief i x').map (mapOthers (toFiniteType 𝒯') i) := by
  refine lottery_eq_of_map_injOn (f := mapOthers (fun j (p : FiniteType Θ j) => p.1) i)
    (fun a _ b _ hab => funext fun j => Subtype.ext (congrFun hab j)) ?_
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  exact TypeSpace.claim_10_3_hierarchy_determines h

/-- A type space with one type for every agent. -/
noncomputable def singletonSpace (θ : (i : ι) → Θ i) : TypeSpace Θ fun _ => Fin 1 where
  nonempty _ := ⟨0⟩
  payoffType i _ := θ i
  belief _ _ := dirac fun _ => 0

/-- **Definition 10.6** (Börgers, p. 177). The space `𝒯⁺` of finite types: the payoff type of
`(θᵢ, bᵢ)` is `θᵢ`, and its belief is the one which it has in a finite type space. -/
noncomputable def finiteTypes (hΘ : ∀ i, Nonempty (Θ i)) : TypeSpace Θ (FiniteType Θ) where
  nonempty i := ⟨toFiniteType (singletonSpace fun j => (hΘ j).some) i 0⟩
  payoffType _ p := p.1.1
  belief i p := (p.2.choose_spec.choose.belief i p.2.choose_spec.choose_spec.choose).map
    (mapOthers (toFiniteType p.2.choose_spec.choose) i)

variable {hΘ : ∀ i, Nonempty (Θ i)}

/-- The belief of a finite type is the image of the belief of every type which realises it. -/
theorem finiteTypes_belief {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : (finiteTypes hΘ).belief i (toFiniteType 𝒯 i x) =
      (𝒯.belief i x).map (mapOthers (toFiniteType 𝒯) i) :=
  map_toFiniteType_eq (toFiniteType 𝒯 i x).2.choose_spec.choose_spec.choose_spec.2

/-- Every finite type comes from a type of a finite type space. -/
theorem exists_toFiniteType {i : ι} (p : FiniteType Θ i) :
    ∃ (n : ι → ℕ) (𝒯 : TypeSpace Θ fun j => Fin (n j)) (x : Fin (n i)),
      toFiniteType 𝒯 i x = p := by
  obtain ⟨n, 𝒯, x, h1, h2⟩ := p.2
  exact ⟨n, 𝒯, x, Subtype.ext (Prod.ext h1 h2)⟩

/-- The hierarchy of beliefs of the finite type `(θᵢ, bᵢ)` in the space of finite types is `bᵢ`
(Börgers, pp. 176-177). -/
theorem finiteTypes_hierarchy {i : ι} (p : FiniteType Θ i) :
    (finiteTypes hΘ).hierarchy i p = p.1.2 := by
  obtain ⟨n, 𝒯, x, rfl⟩ := exists_toFiniteType p
  exact TypeSpace.hierarchy_eq_of_morphism 𝒯.isBeliefClosed_univ (toFiniteType 𝒯)
    (fun _ _ _ => rfl) (fun i x _ => finiteTypes_belief 𝒯 i x) (Set.mem_univ x)

/-- The image of a finite type space is a belief-closed subset of the space of finite types. -/
theorem isBeliefClosed_range {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) :
    (finiteTypes hΘ).IsBeliefClosed fun i => Set.range (toFiniteType 𝒯 i) := by
  rw [TypeSpace.isBeliefClosed_iff]
  rintro i _ ⟨x, rfl⟩ η hη j
  rw [finiteTypes_belief, mem_support_map] at hη
  obtain ⟨ζ, _, rfl⟩ := hη
  exact ⟨ζ j, rfl⟩

/-- Every finite type lies in a finite belief-closed subset. -/
theorem exists_finite_closed {i : ι} (p : FiniteType Θ i) :
    ∃ C : (j : ι) → Set (FiniteType Θ j), (finiteTypes hΘ).IsBeliefClosed C ∧
      (∀ j, (C j).Finite) ∧ p ∈ C i := by
  obtain ⟨n, 𝒯, x, rfl⟩ := exists_toFiniteType p
  exact ⟨_, isBeliefClosed_range 𝒯, fun j => Set.finite_range _, x, rfl⟩

/-- Every vector of finite types lies in a finite belief-closed subset (Börgers, p. 181). -/
theorem finiteTypes_isLocallyFinite [Finite ι] : (finiteTypes hΘ).IsLocallyFinite := by
  intro τ
  choose C hC hfin hmem using fun i => exists_finite_closed (hΘ := hΘ) (τ i)
  exact ⟨fun i => ⋃ k, C k i, TypeSpace.isBeliefClosed_iUnion hC,
    fun i => Set.finite_iUnion fun k => hfin k i, fun i => Set.mem_iUnion.2 ⟨i, hmem i⟩⟩

/-- Extends a belief-closed subset `C` by one new type `none` for every agent. For agent `i` the new
type has payoff type `x` and the belief `β`. -/
noncomputable def adjoin [DecidableEq ι] {T : ι → Type*} (𝒯 : TypeSpace Θ T)
    (C : (j : ι) → Set (T j)) (i : ι) (x : Θ i) (β : Lottery (Others T i)) :
    TypeSpace Θ fun j => Option (C j) := by
  classical
  exact
  { nonempty := fun _ => ⟨none⟩
    payoffType := fun j y => y.elim
      (if h : i = j then h ▸ x else 𝒯.payoffType j (𝒯.nonempty j).some)
      fun y => 𝒯.payoffType j y
    belief := fun j y => y.elim
      (if h : i = j then (h ▸ β : Lottery (Others T j)).map
        (mapOthers (fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none) j)
        else dirac fun _ => none)
      fun y => (𝒯.belief j y).map
        (mapOthers (fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none) j) }

/-- In the space of finite types every belief of finite support is held together with every payoff
type. -/
theorem finiteTypes_isBeliefComplete [Finite ι] : (finiteTypes hΘ).IsBeliefComplete := by
  classical
  intro i x β
  -- a finite belief-closed subset which contains the support of `β`
  obtain ⟨C, hC, hfin, hβ⟩ : ∃ C : (j : ι) → Set (FiniteType Θ j),
      (finiteTypes hΘ).IsBeliefClosed C ∧ (∀ j, (C j).Finite) ∧
      ∀ η ∈ β.weights.support, ∀ j : {j // j ≠ i}, η j ∈ C j := by
    choose D hD hfin hmem using
      fun q : β.weights.support × {j // j ≠ i} => exists_finite_closed (hΘ := hΘ) (q.1.1 q.2)
    exact ⟨fun j => ⋃ q, D q j, TypeSpace.isBeliefClosed_iUnion hD,
      fun j => Set.finite_iUnion fun q => hfin q j,
      fun η hη j => Set.mem_iUnion.2 ⟨(⟨η, hη⟩, j), hmem (⟨η, hη⟩, j)⟩⟩
  have : ∀ j, Finite (C j) := hfin
  set 𝒯 := adjoin (finiteTypes hΘ) C i x β with h𝒯
  let f : (k : ι) → FiniteType Θ k → Option (C k) :=
    fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none
  have hf : ∀ k z (hz : z ∈ C k), f k z = some ⟨z, hz⟩ := fun k z hz => by
    simp only [f, hz, ↓reduceDIte]
  have hpay : ∀ k, ∀ z ∈ C k, 𝒯.payoffType k (f k z) = z.1.1 := by
    intro k z hz
    rw [hf k z hz]; rfl
  have hhier : ∀ k, ∀ z ∈ C k, 𝒯.hierarchy k (f k z) = z.1.2 := by
    intro k z hz
    rw [← finiteTypes_hierarchy (hΘ := hΘ) z]
    refine TypeSpace.hierarchy_eq_of_morphism hC f hpay (fun k z hz => ?_) hz
    rw [hf k z hz]; rfl
  refine ⟨toFiniteType 𝒯 i none, by simp [toFiniteType, finiteTypes, h𝒯, adjoin], ?_⟩
  have hb : 𝒯.belief i none = β.map (mapOthers f i) := by simp [h𝒯, adjoin, f]
  rw [finiteTypes_belief, hb, Convexity.StdSimplex.map_map]
  refine (map_congr_support (g := id) fun η hη => funext fun j => ?_).trans β.map_id
  exact Subtype.ext (Prod.ext (hpay j _ (hβ η hη j)) (hhier j _ (hβ η hη j)))

/-- The space of finite types has a large variety of certainties (Börgers, p. 177). -/
theorem finiteTypes_largeVariety [Finite ι] : (finiteTypes hΘ).LargeVarietyOfCertainties :=
  finiteTypes_isBeliefComplete.largeVariety

end Borgers.RobustDesign
