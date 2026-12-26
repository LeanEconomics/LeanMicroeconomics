/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.TypeSpaces

/-!
# Hierarchies of beliefs

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.3.1 and pp. 172-173.

* `stage Θ n` contains the sets `ℬ_{i,n+1}` of coherent hierarchies of the first `n + 1` beliefs, by
  recursion as in (10.1)-(10.4): a hierarchy with one more level is a hierarchy `h` together with a
  belief about the payoff types and the hierarchies of the others whose marginal distribution on one
  level less is the last belief in `h`.
* `Hierarchy Θ i` is the set `ℬᵢ` of infinite hierarchies (**Definition 10.1**).
* `TypeSpace.hierarchy` is the map `b̂ᵢ : Tᵢ → ℬᵢ` which gives the hierarchy of beliefs of each type
  (pp. 172-173). It is preserved by maps of type spaces which preserve payoff types and beliefs
  (`hierarchy_eq_of_morphism`).
* `lottery_eq_of_levels`: a belief about payoff types and infinite hierarchies is determined by the
  beliefs about the finite levels (the claim on p. 172 that no further beliefs have to be specified,
  for beliefs with finite support).
* `claim_10_3_common_certainty`: in a belief-closed subset it is common certainty that the types are
  in the subset (p. 173).

As in all of the chapter, beliefs have finite support. The first-order belief is about
`∏_{j ≠ i} (Θ_j × {*})` in place of `∏_{j ≠ i} Θ_j`, which makes all levels have the same form.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} {Θ : ι → Type u}

/-! ## Images of lotteries and of vectors -/

/-- Applies the functions `f j` to the entries of the agents `j ≠ i`. -/
def mapOthers {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι) (η : Others X i) :
    Others Y i := fun j => f j (η j)

@[simp]
theorem mapOthers_apply {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι) (η : Others X i)
    (j : {j // j ≠ i}) : mapOthers f i η j = f j (η j) := rfl

theorem map_congr_support {X Y : Type*} {μ : Lottery X} {f g : X → Y}
    (h : ∀ x ∈ μ.weights.support, f x = g x) : μ.map f = μ.map g :=
  lottery_ext_expect fun k => by
    rw [expect_map, expect_map]
    exact expect_congr fun x hx => by rw [h x hx]

/-- A map which is injective on the supports determines the lottery. -/
theorem lottery_eq_of_map_injOn {X Y : Type*} {μ ν : Lottery X} {f : X → Y}
    (hf : Set.InjOn f (↑μ.weights.support ∪ ↑ν.weights.support : Set X))
    (h : μ.map f = ν.map f) : μ = ν := by
  refine Convexity.StdSimplex.ext (Finsupp.mapDomain_injOn _ hf Set.subset_union_left
    Set.subset_union_right ?_)
  exact congrArg Convexity.StdSimplex.weights h

/-! ## Coherent hierarchies -/

/-- One stage of the construction (10.1)-(10.4) (Börgers, pp. 170-171): the sets `Upto i` of
coherent hierarchies up to some level `n`, the sets `Below i` of those up to level `n - 1`, the
map which leaves out the last belief, and the last belief, which is about the payoff types of the
others and their hierarchies up to level `n - 1`. -/
structure BeliefStage {ι : Type v} (Θ : ι → Type u) where
  /-- The coherent hierarchies up to this level. -/
  Upto : ι → Type (max u v)
  /-- The coherent hierarchies with one level less. -/
  Below : ι → Type (max u v)
  /-- Leaves out the last belief. -/
  restrict : (i : ι) → Upto i → Below i
  /-- The last belief. -/
  last : (i : ι) → Upto i → Lottery (Others (fun j => Θ j × Below j) i)

/-- **Display (10.1)** (Börgers, p. 170): the first-order beliefs are the distributions of the
payoff types of the others. -/
noncomputable def firstStage (Θ : ι → Type u) : BeliefStage Θ where
  Upto i := Lottery (Others (fun j => Θ j × PUnit.{max u v + 1}) i)
  Below _ := PUnit
  restrict _ _ := PUnit.unit
  last _ b := b

/-- Applies a function to the second component of the entry of every other agent. -/
def mapSecond {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι)
    (h : Others (fun j => Θ j × X j) i) : Others (fun j => Θ j × Y j) i :=
  mapOthers (fun j (p : Θ j × X j) => (p.1, f j p.2)) i h

/-- **Displays (10.2)-(10.4)** (Börgers, p. 171): the next level. A hierarchy with one more level
is a hierarchy `h` with a belief about the payoff types and the hierarchies of the others; it is
coherent if the marginal distribution on one level less is the last belief in `h`. -/
noncomputable def BeliefStage.next (s : BeliefStage Θ) : BeliefStage Θ where
  Upto i := {p : s.Upto i × Lottery (Others (fun j => Θ j × s.Upto j) i) //
    p.2.map (mapSecond s.restrict i) = s.last i p.1}
  Below := s.Upto
  restrict _ p := p.1.1
  last _ p := p.1.2

/-- The sets `ℬ_{i,n+1}` of coherent hierarchies with `n + 1` levels (Börgers, p. 171). -/
noncomputable def stage (Θ : ι → Type u) : ℕ → BeliefStage Θ
  | 0 => firstStage Θ
  | n + 1 => (stage Θ n).next

/-- Leaves out the last belief of a hierarchy. -/
def truncate (n : ℕ) (i : ι) (h : (stage Θ (n + 1)).Upto i) : (stage Θ n).Upto i := h.1.1

/-- **Definition 10.1** (Börgers, p. 171). The set `ℬᵢ` of the infinite hierarchies of beliefs of
agent `i`: sequences of beliefs whose first `n` elements are a coherent hierarchy, for every `n`. -/
def Hierarchy (Θ : ι → Type u) (i : ι) : Type (max u v) :=
  {h : (n : ℕ) → (stage Θ n).Upto i // ∀ n, truncate n i (h (n + 1)) = h n}

/-- Two hierarchies which agree up to level `m` agree up to every lower level. -/
theorem Hierarchy.eq_of_le {i : ι} {h k : Hierarchy Θ i} {n m : ℕ} (hnm : n ≤ m)
    (hm : h.1 m = k.1 m) : h.1 n = k.1 n := by
  induction m, hnm using Nat.le_induction with
  | base => exact hm
  | succ m _ ih =>
    refine ih ?_
    rw [← h.2 m, ← k.2 m, hm]

/-- A belief about payoff types and infinite hierarchies of the others is determined by the induced
beliefs about payoff types and hierarchies up to level `n`, for all `n` (Börgers, pp. 171-172). -/
theorem lottery_eq_of_levels {i : ι}
    {μ ν : Lottery (Others (fun j => Θ j × Hierarchy Θ j) i)}
    (h : ∀ n, μ.map (mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i) =
      ν.map (mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i)) : μ = ν := by
  classical
  set F := μ.weights.support ∪ ν.weights.support with hF
  let p : (n : ℕ) → Others (fun j => Θ j × Hierarchy Θ j) i →
      Others (fun j => Θ j × (stage Θ n).Upto j) i :=
    fun n => mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i
  have hmono : ∀ {n m : ℕ} (a b), n ≤ m → p m a = p m b → p n a = p n b := by
    intro n m a b hnm hab
    funext j
    have h1 := congrFun hab j
    have h2 : (a j).1 = (b j).1 := by have := congrArg Prod.fst h1; exact this
    have h3 : (a j).2.1 m = (b j).2.1 m := by have := congrArg Prod.snd h1; exact this
    exact Prod.ext h2 (Hierarchy.eq_of_le hnm h3)
  have hsep : ∀ a b, (∀ n, p n a = p n b) → a = b := by
    intro a b hab
    funext j
    have h2 : (a j).1 = (b j).1 := by
      have := congrArg Prod.fst (congrFun (hab 0) j); exact this
    have h3 : ∀ n, (a j).2.1 n = (b j).2.1 n := fun n => by
      have := congrArg Prod.snd (congrFun (hab n) j); exact this
    exact Prod.ext h2 (Subtype.ext (funext h3))
  have hsep' : ∀ a b, ∃ n, p n a = p n b → a = b := by
    intro a b
    by_contra! hc
    exact (hc 0).2 (hsep a b fun n => (hc n).1)
  choose N hN using hsep'
  set M := (F ×ˢ F).sup fun q => N q.1 q.2 with hM
  refine lottery_eq_of_map_injOn (f := p M) ?_ (h M)
  rw [← Finset.coe_union]
  intro a ha b hb hab
  exact hN a b (hmono a b (Finset.le_sup (f := fun q => N q.1 q.2)
    (Finset.mem_product.2 ⟨ha, hb⟩ : (a, b) ∈ F ×ˢ F)) hab)

/-! ## The hierarchy of a type -/

namespace TypeSpace

variable {T T' : ι → Type*}

/-- The coherent hierarchies up to level `n + 1` of all types of a type space (Börgers,
pp. 172-173), with the property that the last belief is the distribution of the payoff types and
lower-order hierarchies of the others under the belief of the type. -/
noncomputable def hierarchyUpto (𝒯 : TypeSpace Θ T) : (n : ℕ) →
    {e : (i : ι) → T i → (stage Θ n).Upto i // ∀ i x, (stage Θ n).last i (e i x) =
      (𝒯.belief i x).map (mapOthers (fun j y =>
        (𝒯.payoffType j y, (stage Θ n).restrict j (e j y))) i)}
  | 0 => ⟨fun i x => (𝒯.belief i x).map
      (mapOthers (fun j y => (𝒯.payoffType j y, PUnit.unit)) i), fun _ _ => rfl⟩
  | n + 1 => ⟨fun i x => ⟨((𝒯.hierarchyUpto n).1 i x, (𝒯.belief i x).map
        (mapOthers (fun j y => (𝒯.payoffType j y, (𝒯.hierarchyUpto n).1 j y)) i)), by
          rw [Convexity.StdSimplex.map_map]
          exact ((𝒯.hierarchyUpto n).2 i x).symm⟩, fun _ _ => rfl⟩

/-- The map `b̂ᵢ : Tᵢ → ℬᵢ` (Börgers, p. 173): the infinite hierarchy of beliefs of a type. -/
noncomputable def hierarchy (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) : Hierarchy Θ i :=
  ⟨fun n => (𝒯.hierarchyUpto n).1 i x, fun _ => rfl⟩

/-- The first-order belief of a type is the distribution of the payoff types of the others under his
belief (Börgers, pp. 172-173). -/
theorem claim_10_3_first_order (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    ((stage Θ 0).last i ((𝒯.hierarchy i x).1 0)).map (fun h j => (h j).1) =
      (𝒯.belief i x).map (𝒯.payoffTypesOthers i) :=
  Convexity.StdSimplex.map_map _ _ _

/-- The belief of order `n + 2` of a type is the distribution of the payoff types and of the
hierarchies up to order `n + 1` of the others under his belief (Börgers, p. 173). -/
theorem claim_10_3_higher_order (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (n : ℕ) :
    (stage Θ (n + 1)).last i ((𝒯.hierarchy i x).1 (n + 1)) =
      (𝒯.belief i x).map
        (mapOthers (fun j y => (𝒯.payoffType j y, (𝒯.hierarchy j y).1 n)) i) := rfl

/-- A map between type spaces which preserves payoff types and beliefs on a belief-closed subset
preserves the hierarchies of beliefs of the types in this subset. -/
theorem hierarchy_eq_of_morphism {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'}
    {D : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D) (f : (i : ι) → T i → T' i)
    (hp : ∀ i, ∀ x ∈ D i, 𝒯'.payoffType i (f i x) = 𝒯.payoffType i x)
    (hb : ∀ i, ∀ x ∈ D i, 𝒯'.belief i (f i x) = (𝒯.belief i x).map (mapOthers f i))
    {i : ι} {x : T i} (hx : x ∈ D i) : 𝒯'.hierarchy i (f i x) = 𝒯.hierarchy i x := by
  rw [isBeliefClosed_iff] at hD
  have h : ∀ n, ∀ i, ∀ x ∈ D i, (𝒯'.hierarchyUpto n).1 i (f i x) = (𝒯.hierarchyUpto n).1 i x := by
    intro n
    induction n with
    | zero =>
      intro i x hx
      change (𝒯'.belief i (f i x)).map _ = (𝒯.belief i x).map _
      rw [hb i x hx, Convexity.StdSimplex.map_map]
      exact map_congr_support fun η hη => funext fun j => by
        simp only [mapOthers_apply]
        rw [hp _ _ (hD i x hx η hη j)]
    | succ n ih =>
      intro i x hx
      refine Subtype.ext (Prod.ext (ih i x hx) ?_)
      change (𝒯'.belief i (f i x)).map _ = (𝒯.belief i x).map _
      rw [hb i x hx, Convexity.StdSimplex.map_map]
      exact map_congr_support fun η hη => funext fun j => by
        simp only [mapOthers_apply]
        rw [hp _ _ (hD i x hx η hη j), ih _ _ (hD i x hx η hη j)]
  exact Subtype.ext (funext fun n => h n i x hx)

/-- The belief of a type about the payoff types and the infinite hierarchies of the others. -/
noncomputable def typeBelief (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    Lottery (Others (fun j => Θ j × Hierarchy Θ j) i) :=
  (𝒯.belief i x).map (mapOthers (fun j y => (𝒯.payoffType j y, 𝒯.hierarchy j y)) i)

/-- The hierarchy of beliefs of a type determines his belief about the payoff types and the infinite
hierarchies of the others (Börgers, p. 172): no further beliefs need to be specified. -/
theorem claim_10_3_hierarchy_determines {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'} {i : ι} {x : T i}
    {x' : T' i} (h : 𝒯.hierarchy i x = 𝒯'.hierarchy i x') :
    𝒯.typeBelief i x = 𝒯'.typeBelief i x' := by
  refine lottery_eq_of_levels fun n => ?_
  unfold typeBelief
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  have h1 : (stage Θ (n + 1)).last i ((𝒯.hierarchy i x).1 (n + 1)) =
    (stage Θ (n + 1)).last i ((𝒯'.hierarchy i x').1 (n + 1)) := by rw [h]
  exact h1

/-! ## Belief-closed subsets and common certainty -/

/-- The event that every agent is certain of the event `E`. -/
def Certain [DecidableEq ι] (𝒯 : TypeSpace Θ T) (E : Set ((i : ι) → T i)) :
    Set ((i : ι) → T i) :=
  {τ | ∀ i, prob (𝒯.belief i (τ i)) {η | combine i (τ i) η ∈ E} = 1}

/-- If the types are in a belief-closed subset, then everyone is certain that all types are in this
subset, everyone is certain that everyone is certain of this, and so on (Börgers, p. 173). -/
theorem claim_10_3_common_certainty [DecidableEq ι] {𝒯 : TypeSpace Θ T}
    {C : (i : ι) → Set (T i)} (hC : 𝒯.IsBeliefClosed C) (n : ℕ) :
    {τ | ∀ i, τ i ∈ C i} ⊆ 𝒯.Certain^[n] {τ | ∀ i, τ i ∈ C i} := by
  rw [isBeliefClosed_iff] at hC
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    intro τ hτ
    rw [Function.iterate_succ_apply']
    refine fun i => prob_eq_one_iff.2 fun η hη => ih fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hτ j
    · rw [combine_ne _ _ _ hj]
      exact hC i _ (hτ i) η hη ⟨j, hj⟩

/-- Conversely, a set of type vectors of the form `∏ᵢ Cᵢ` with nonempty factors on which everyone is
certain of the set is belief-closed. -/
theorem isBeliefClosed_of_certain [DecidableEq ι] {𝒯 : TypeSpace Θ T} {C : (i : ι) → Set (T i)}
    (hne : ∀ i, (C i).Nonempty) (h : {τ | ∀ i, τ i ∈ C i} ⊆ 𝒯.Certain {τ | ∀ i, τ i ∈ C i}) :
    𝒯.IsBeliefClosed C := by
  rw [isBeliefClosed_iff]
  intro i x hx η hη j
  choose τ hτ using hne
  have h1 : Function.update τ i x ∈ {τ | ∀ i, τ i ∈ C i} := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa using hx
    · rw [Function.update_of_ne hk]; exact hτ k
  have h2 := h h1 i
  rw [Function.update_self] at h2
  have h3 := prob_eq_one_iff.1 h2 η hη j
  rwa [combine_ne _ _ _ j.2] at h3

end TypeSpace

end Borgers.RobustDesign
