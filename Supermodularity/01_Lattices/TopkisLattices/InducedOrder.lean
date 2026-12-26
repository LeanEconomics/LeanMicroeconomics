/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.IntervalTopology
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# The induced set order

Topkis, *Supermodularity and Complementarity*, Section 2.4, pp. 32-38.

The relation `InducedLE` of module `Basics` is studied here: it is a partial order on the nonempty
sublattices of a lattice, and those are the largest collection of nonempty sets on which it is one
(Theorem 2.4.1); increasing correspondences are closed under intersection and products, have
increasing greatest and least selections, and correspond to sublattices of a product when the
parameters form a chain (Theorems 2.4.2-2.4.6); and Theorem 2.4.7 compares it with the weak order.

`InducedLE` holds vacuously when one of the sets is empty, so nonemptiness is an explicit hypothesis
where the result needs it, and is dropped where it does not. Correspondences are stated on a set `D`
of parameters; for a correspondence on all of `T` take `D = Set.univ`. Suprema and infima are stated
with `IsLUB`, `IsGLB`, `IsGreatest`, `IsLeast`.
-/

namespace Topkis.Lattices

/-! ### The induced set order as a partial order -/

/-- One-point sets are ordered by the induced set order exactly as their elements are
(Topkis, p. 32). -/
theorem claim_2_4_singleton {α : Type*} [Lattice α] (a b : α) :
    InducedLE ({a} : Set α) {b} ↔ a ≤ b := by
  constructor
  · intro h
    exact inf_eq_left.1 (h rfl rfl).1
  · rintro h _ rfl _ rfl
    exact ⟨inf_eq_left.2 h, sup_eq_right.2 h⟩

/-- **Lemma 2.4.1**, antisymmetry (Topkis, p. 32): the induced set order is antisymmetric on the
nonempty subsets of a lattice. -/
theorem lemma_2_4_1_antisymm {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (hT : T.Nonempty) (h1 : InducedLE S T) (h2 : InducedLE T S) : S = T := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  apply Set.Subset.antisymm
  · intro x hx
    have := (h2 (h1 hx hb).2 hx).1
    rwa [inf_comm, inf_sup_self] at this
  · intro y hy
    have := (h2 hy (h1 ha hy).1).2
    rwa [inf_comm, sup_inf_self] at this

/-- **Lemma 2.4.1**, transitivity (Topkis, p. 32): the induced set order is transitive on the
nonempty subsets of a lattice. Only the middle set has to be nonempty. -/
theorem lemma_2_4_1_trans {α : Type*} [Lattice α] {S T U : Set α} (hT : T.Nonempty)
    (h1 : InducedLE S T) (h2 : InducedLE T U) : InducedLE S U := by
  obtain ⟨y, hy⟩ := hT
  intro x hx z hz
  constructor
  · have h3 : (x ⊔ y) ⊓ z ∈ T := (h2 (h1 hx hy).2 hz).1
    have h4 := (h1 hx h3).1
    rwa [← inf_assoc, inf_sup_self] at h4
  · have h3 : x ⊔ (y ⊓ z) ∈ T := (h1 hx (h2 hy hz).1).2
    have h4 := (h2 h3 hz).2
    rwa [sup_assoc, sup_comm (y ⊓ z), inf_comm, sup_inf_self] at h4

/-- With the empty set included the induced set order is not antisymmetric: in every nonempty
lattice the whole space and the empty set are related both ways (Topkis, p. 33). -/
theorem claim_2_4_not_antisymm {α : Type*} [Lattice α] [Nonempty α] :
    ∃ S T : Set α, InducedLE S T ∧ InducedLE T S ∧ S ≠ T :=
  ⟨Set.univ, ∅, fun _ _ _ h => h.elim, fun _ h => h.elim, Set.univ_nonempty.ne_empty⟩

/-- With the empty set included the induced set order is not transitive, in every lattice with more
than one element (Topkis, p. 33). -/
theorem claim_2_4_not_transitive {α : Type*} [Lattice α] [Nontrivial α] :
    ∃ S T U : Set α, InducedLE S T ∧ InducedLE T U ∧ ¬ InducedLE S U := by
  have key : ∃ a b : α, ¬ a ≤ b := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    by_cases h : a ≤ b
    · exact ⟨b, a, fun h' => hab (le_antisymm h h')⟩
    · exact ⟨a, b, h⟩
  obtain ⟨a, b, hab⟩ := key
  exact ⟨{a}, ∅, {b}, fun _ _ _ h => h.elim, fun _ h => h.elim,
    fun h => hab ((claim_2_4_singleton a b).1 h)⟩

/-- The collection `𝓛(X)` of the nonempty sublattices of a lattice (Topkis, p. 32). -/
abbrev nonemptySublattices (α : Type*) [Lattice α] : Set (Set α) :=
  {S | S.Nonempty ∧ IsSublattice S}

/-- A set is a nonempty sublattice exactly when it is nonempty and related to itself, so the
nonempty sublattices are the largest collection of nonempty sets on which the induced set order is
reflexive (Topkis, p. 33). -/
theorem claim_2_4_reflexive_iff {α : Type*} [Lattice α] :
    (∀ S : Set α, S ∈ nonemptySublattices α ↔ S.Nonempty ∧ InducedLE S S) ∧
      ∀ 𝒞 : Set (Set α), (∀ S ∈ 𝒞, S.Nonempty) → (∀ S ∈ 𝒞, InducedLE S S) →
        𝒞 ⊆ nonemptySublattices α :=
  ⟨fun _ => and_congr_right fun _ => inducedLE_self_iff.symm,
    fun _ hne hrefl S hS => ⟨hne S hS, inducedLE_self_iff.1 (hrefl S hS)⟩⟩

/-- **Theorem 2.4.1**, first part (Topkis, p. 33): the nonempty sublattices of a lattice, with the
induced set order, are a partially ordered set. -/
abbrev inducedPartialOrder (α : Type*) [Lattice α] : PartialOrder (nonemptySublattices α) where
  le S T := InducedLE S.1 T.1
  lt S T := InducedLE S.1 T.1 ∧ ¬ InducedLE T.1 S.1
  le_refl S := inducedLE_self_iff.2 S.2.2
  le_trans _ T _ h1 h2 := lemma_2_4_1_trans T.2.1 h1 h2
  le_antisymm S T h1 h2 := Subtype.ext (lemma_2_4_1_antisymm S.2.1 T.2.1 h1 h2)

/-- **Theorem 2.4.1** (Topkis, p. 33). The induced set order is a partial order on the nonempty
sublattices of a lattice, and every collection of nonempty subsets on which it is a partial order
consists of sublattices. -/
theorem theorem_2_4_1 {α : Type*} [Lattice α] :
    IsPartialOrder (nonemptySublattices α) (fun S T => InducedLE S.1 T.1) ∧
      ∀ 𝒞 : Set (Set α), (∀ S ∈ 𝒞, S.Nonempty) →
        IsPartialOrder 𝒞 (fun S T => InducedLE S.1 T.1) → 𝒞 ⊆ nonemptySublattices α := by
  refine ⟨{ refl := (inducedPartialOrder α).le_refl
            trans := (inducedPartialOrder α).le_trans
            antisymm := (inducedPartialOrder α).le_antisymm }, fun 𝒞 hne h => ?_⟩
  exact claim_2_4_reflexive_iff.2 𝒞 hne fun S hS => h.refl ⟨S, hS⟩

/-- A correspondence with nonempty values is increasing on `D` in the sense of `IncreasingCorrOn`
exactly when it is an increasing function from `D` into the partially ordered set of nonempty
sublattices, which is the book's definition (Topkis, p. 33). -/
theorem claim_2_4_increasing_iff_monotone {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (hne : ∀ t ∈ D, (S t).Nonempty) :
    IncreasingCorrOn S D ↔ ∃ F : D → nonemptySublattices α, (∀ t, (F t).1 = S t) ∧
      ∀ s t, s ≤ t → (inducedPartialOrder α).le (F s) (F t) := by
  constructor
  · intro h
    exact ⟨fun t => ⟨S t, hne t t.2, h.isSublattice t.2⟩, fun _ => rfl,
      fun s t hst => h s.2 t.2 hst⟩
  · rintro ⟨F, hF, hmono⟩ s hs t ht hst
    have := hmono ⟨s, hs⟩ ⟨t, ht⟩ hst
    change InducedLE (F _).1 (F _).1 at this
    rwa [hF, hF] at this

/-- A correspondence that is increasing on `D` is increasing on every subset of `D`. -/
theorem IncreasingCorrOn.mono {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D E : Set τ} (h : IncreasingCorrOn S D) (hE : E ⊆ D) : IncreasingCorrOn S E :=
  fun _ hs _ ht hst => h (hE hs) (hE ht) hst

/-- A correspondence is decreasing exactly when it is increasing for the dual order of the
parameter. -/
theorem induced_decreasing_iff {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} : DecreasingCorrOn S D ↔
      IncreasingCorrOn (fun t : τᵒᵈ => S (OrderDual.ofDual t)) (OrderDual.ofDual ⁻¹' D) :=
  ⟨fun h _ hs _ ht hst => h ht hs hst, fun h _ hs _ ht hst => h ht hs hst⟩

/-- A function gives an increasing correspondence with one-point values exactly when it is
increasing. -/
theorem induced_singleton_corr {α τ : Type*} [Lattice α] [Preorder τ] {f : τ → α} {D : Set τ} :
    IncreasingCorrOn (fun t => {f t}) D ↔ MonotoneOn f D :=
  ⟨fun h _ hs _ ht hst => (claim_2_4_singleton _ _).1 (h hs ht hst),
    fun h _ hs _ ht hst => (claim_2_4_singleton _ _).2 (h hs ht hst)⟩

/-! ### Operations on increasing correspondences -/

/-- The induced set order is kept by intersections taken member by member. -/
theorem induced_iInter {α ι : Type*} [Lattice α] {S T : ι → Set α}
    (h : ∀ i, InducedLE (S i) (T i)) : InducedLE (⋂ i, S i) (⋂ i, T i) := by
  intro x hx y hy
  rw [Set.mem_iInter] at hx hy
  exact ⟨Set.mem_iInter.2 fun i => (h i (hx i) (hy i)).1,
    Set.mem_iInter.2 fun i => (h i (hx i) (hy i)).2⟩

/-- The induced set order is kept by the intersection of two pairs of sets. -/
theorem induced_inter {α : Type*} [Lattice α] {S T S' T' : Set α}
    (h : InducedLE S T) (h' : InducedLE S' T') : InducedLE (S ∩ S') (T ∩ T') :=
  fun _ hx _ hy => ⟨⟨(h hx.1 hy.1).1, (h' hx.2 hy.2).1⟩, ⟨(h hx.1 hy.1).2, (h' hx.2 hy.2).2⟩⟩

/-- **Theorem 2.4.2** (Topkis, p. 34). The intersection of any family of increasing correspondences
is an increasing correspondence. The book assumes that the intersections are nonempty; this only
serves to make them members of the collection of nonempty sublattices. -/
theorem theorem_2_4_2 {α τ ι : Type*} [Lattice α] [Preorder τ] {S : ι → τ → Set α} {D : Set τ}
    (h : ∀ i, IncreasingCorrOn (S i) D) : IncreasingCorrOn (fun t => ⋂ i, S i t) D :=
  fun _ hs _ ht hst => induced_iInter fun i => h i hs ht hst

/-- **Theorem 2.4.2** for two correspondences. -/
theorem theorem_2_4_2_inter {α τ : Type*} [Lattice α] [Preorder τ] {S S' : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) (h' : IncreasingCorrOn S' D) :
    IncreasingCorrOn (fun t => S t ∩ S' t) D :=
  fun _ hs _ ht hst => induced_inter (h hs ht hst) (h' hs ht hst)

/-- The closed interval `[x, ∞)` is increasing in `x` (Topkis, p. 34). -/
theorem claim_2_4_Ici_increasing {α : Type*} [Lattice α] :
    IncreasingCorrOn (fun x : α => Set.Ici x) Set.univ :=
  fun _ _ _ _ hst _ hx _ hy => ⟨le_inf hx (hst.trans hy), le_sup_of_le_right hy⟩

/-- The closed interval `(-∞, x]` is increasing in `x` (Topkis, p. 34). -/
theorem claim_2_4_Iic_increasing {α : Type*} [Lattice α] :
    IncreasingCorrOn (fun x : α => Set.Iic x) Set.univ :=
  fun _ _ _ _ hst _ hx _ hy => ⟨inf_le_of_left_le hx, sup_le (le_trans hx hst) hy⟩

/-- **Example 2.4.1**(a) (Topkis, p. 35). For a sublattice `S` the set `S ∩ [x, ∞)` is increasing in
`x` on the set of `x` for which it is nonempty. -/
theorem example_2_4_1_a {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun x => S ∩ Set.Ici x) {x | (S ∩ Set.Ici x).Nonempty} :=
  fun _ _ _ _ hst => induced_inter (inducedLE_self_iff.2 hS)
    (claim_2_4_Ici_increasing trivial trivial hst)

/-- **Example 2.4.1**(b) (Topkis, p. 35). For a sublattice `S` the set `S ∩ (-∞, x]` is increasing
in `x` on the set of `x` for which it is nonempty. -/
theorem example_2_4_1_b {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun x => S ∩ Set.Iic x) {x | (S ∩ Set.Iic x).Nonempty} :=
  fun _ _ _ _ hst => induced_inter (inducedLE_self_iff.2 hS)
    (claim_2_4_Iic_increasing trivial trivial hst)

/-- **Example 2.4.1**(c) (Topkis, p. 35). For a sublattice `S` the set `S ∩ [x', x'']` is increasing
in `(x', x'')` on the set of pairs for which it is nonempty. -/
theorem example_2_4_1_c {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun p : α × α => S ∩ Set.Icc p.1 p.2)
      {p | (S ∩ Set.Icc p.1 p.2).Nonempty} := by
  intro p _ q _ hpq
  exact induced_inter (inducedLE_self_iff.2 hS)
    (induced_inter (claim_2_4_Ici_increasing trivial trivial hpq.1)
      (claim_2_4_Iic_increasing trivial trivial hpq.2))

/-- **Example 2.4.2** (Topkis, p. 35). The direct product of increasing correspondences is an
increasing correspondence into the direct product of the lattices. -/
theorem example_2_4_2 {ι τ : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [Preorder τ]
    {S : ∀ i, τ → Set (X i)} {D : Set τ} (h : ∀ i, IncreasingCorrOn (S i) D) :
    IncreasingCorrOn (fun t => Set.univ.pi fun i => S i t) D :=
  fun _ hs _ ht hst _ hx _ hy => ⟨fun i _ => (h i hs ht hst (hx i trivial) (hy i trivial)).1,
    fun i _ => (h i hs ht hst (hx i trivial) (hy i trivial)).2⟩

/-! ### Increasing selections -/

/-- The function `x` is a **selection** from the correspondence `S` on the set `D` of parameters
(Topkis, p. 35). An increasing selection is one that is also `MonotoneOn` on `D`, a decreasing
selection one that is `AntitoneOn` on `D`. -/
def IsSelectionOn {α τ : Type*} (x : τ → α) (S : τ → Set α) (D : Set τ) : Prop :=
  ∀ t ∈ D, x t ∈ S t

/-- **Lemma 2.4.2**, suprema (Topkis, p. 35): `S ⊑ T` implies `sup S ≤ sup T` when both suprema
exist. Only `T` has to be nonempty. -/
theorem lemma_2_4_2_sup {α : Type*} [Lattice α] {S T : Set α} (hT : T.Nonempty)
    (h : InducedLE S T) {s t : α} (hs : IsLUB S s) (ht : IsLUB T t) : s ≤ t := by
  obtain ⟨y, hy⟩ := hT
  exact hs.2 fun x hx => le_trans le_sup_left (ht.1 (h hx hy).2)

/-- **Lemma 2.4.2**, infima (Topkis, p. 35): `S ⊑ T` implies `inf S ≤ inf T` when both infima exist.
Only `S` has to be nonempty. -/
theorem lemma_2_4_2_inf {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (h : InducedLE S T) {s t : α} (hs : IsGLB S s) (ht : IsGLB T t) : s ≤ t := by
  obtain ⟨x, hx⟩ := hS
  exact ht.2 fun y hy => le_trans (hs.1 (h hx hy).1) inf_le_right

/-- **Theorem 2.4.3**, greatest elements (Topkis, p. 35): if each value of an increasing
correspondence has a greatest element, then the greatest element is an increasing selection. -/
theorem theorem_2_4_3_greatest {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {x : τ → α} (hx : ∀ t ∈ D, IsGreatest (S t) (x t)) :
    IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => (hx t ht).1, fun s hs t ht hst =>
    lemma_2_4_2_sup ⟨_, (hx t ht).1⟩ (h hs ht hst) (hx s hs).isLUB (hx t ht).isLUB⟩

/-- **Theorem 2.4.3**, least elements (Topkis, p. 35): if each value of an increasing correspondence
has a least element, then the least element is an increasing selection. -/
theorem theorem_2_4_3_least {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {x : τ → α} (hx : ∀ t ∈ D, IsLeast (S t) (x t)) :
    IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => (hx t ht).1, fun s hs t ht hst =>
    lemma_2_4_2_inf ⟨_, (hx s hs).1⟩ (h hs ht hst) (hx s hs).isGLB (hx t ht).isGLB⟩

/-- **Theorem 2.4.3** for nonempty subcomplete values: each value has a greatest and a least
element, and the greatest and the least elements are increasing selections. The finite case and the
compact case of the theorem are instances. -/
theorem theorem_2_4_3_subcomplete {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsSubcomplete (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => ⟨(hc t ht).exists_isGreatest (hne t ht), (hc t ht).exists_isLeast (hne t ht)⟩,
    fun _ hx => theorem_2_4_3_greatest h hx, fun _ hx => theorem_2_4_3_least h hx⟩

/-- **Theorem 2.4.3**, finite values (Topkis, pp. 35-36): if an increasing correspondence has finite
nonempty values, then each value has a greatest and a least element, and these are increasing
selections. -/
theorem theorem_2_4_3_finite {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hfin : ∀ t ∈ D, (S t).Finite) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht =>
    claim_2_3_finite_subcomplete (h.isSublattice ht) (hfin t ht)

/-- **Theorem 2.4.3**, compact values in `R^n` (Topkis, pp. 35-36): if an increasing correspondence
has nonempty compact values in `R^n`, then each value has a greatest and a least element, and these
are increasing selections. -/
theorem theorem_2_4_3_compact {ι τ : Type*} [Preorder τ] {S : τ → Set (ι → ℝ)}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsCompact (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → ι → ℝ, (∀ t ∈ D, IsGreatest (S t) (x t)) →
        IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → ι → ℝ, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht => (theorem_2_3_1 (h.isSublattice ht)).2 (hc t ht)

/-- **Theorem 2.4.3**, compact values in a lattice with a topology in which the closed intervals are
closed. The book remarks (pp. 31-32) that the last part of the theorem extends beyond `R^n`. -/
theorem theorem_2_4_3_compact_general {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsCompact (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht =>
    topology_isSubcomplete_of_isCompact (h.isSublattice ht) (hc t ht)

/-- **Theorem 2.4.4**, suprema (Topkis, p. 36). Let `S` be an increasing correspondence and let the
lattice or the set of parameters be finite. For any selection `x`, increasing or not, the supremum
of the `x τ` with `τ ≤ t` exists and is an increasing selection. -/
theorem theorem_2_4_4_sup {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (hfin : Finite α ∨ D.Finite) (h : IncreasingCorrOn S D) {x : τ → α}
    (hx : IsSelectionOn x S D) :
    ∃ y : τ → α, (∀ t ∈ D, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y S D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t ∈ D, ∃ y ∈ S t, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) y := by
    intro t ht
    have hA : (x '' {s | s ∈ D ∧ s ≤ t}).Finite := by
      rcases hfin with hα | hD
      · exact Set.toFinite _
      · exact (hD.subset fun s hs => hs.1).image x
    have hind : ∃ y ∈ S t, IsLUB (insert (x t) (x '' {s | s ∈ D ∧ s ≤ t})) y := by
      refine Set.Finite.induction_on_subset
        (motive := fun F _ => ∃ y ∈ S t, IsLUB (insert (x t) F) y) _ hA ?_ ?_
      · exact ⟨x t, hx t ht, by simp⟩
      · rintro _ F ⟨s, ⟨hs, hst⟩, rfl⟩ _ _ ⟨y, hy, hl⟩
        exact ⟨x s ⊔ y, (h hs ht hst (hx s hs) hy).2, by rw [Set.insert_comm]; exact hl.insert _⟩
    rwa [Set.insert_eq_of_mem (Set.mem_image_of_mem x
      (show t ∈ {s | s ∈ D ∧ s ≤ t} from ⟨ht, le_rfl⟩))] at hind
  refine ⟨fun t => if ht : t ∈ D then (key t ht).choose else x t, ?_⟩
  have hl : ∀ t ∈ D, (if ht : t ∈ D then (key t ht).choose else x t) ∈ S t ∧
      IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (if ht : t ∈ D then (key t ht).choose else x t) := by
    intro t ht
    simpa [ht] using (key t ht).choose_spec
  refine ⟨fun t ht => (hl t ht).2, fun t ht => (hl t ht).1, fun s hs t ht hst => ?_⟩
  exact isLUB_le_iff (hl s hs).2 |>.2 fun a ha => (hl t ht).2.1
    (Set.image_mono (show {r | r ∈ D ∧ r ≤ s} ⊆ {r | r ∈ D ∧ r ≤ t} from
      fun _ hr => ⟨hr.1, hr.2.trans hst⟩) ha)

/-- **Theorem 2.4.4**, infima (Topkis, p. 36). Let `S` be an increasing correspondence and let the
lattice or the set of parameters be finite. For any selection `x`, increasing or not, the infimum
of the `x τ` with `t ≤ τ` exists and is an increasing selection. -/
theorem theorem_2_4_4_inf {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (hfin : Finite α ∨ D.Finite) (h : IncreasingCorrOn S D) {x : τ → α}
    (hx : IsSelectionOn x S D) :
    ∃ y : τ → α, (∀ t ∈ D, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y S D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t ∈ D, ∃ y ∈ S t, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) y := by
    intro t ht
    have hA : (x '' {s | s ∈ D ∧ t ≤ s}).Finite := by
      rcases hfin with hα | hD
      · exact Set.toFinite _
      · exact (hD.subset fun s hs => hs.1).image x
    have hind : ∃ y ∈ S t, IsGLB (insert (x t) (x '' {s | s ∈ D ∧ t ≤ s})) y := by
      refine Set.Finite.induction_on_subset
        (motive := fun F _ => ∃ y ∈ S t, IsGLB (insert (x t) F) y) _ hA ?_ ?_
      · exact ⟨x t, hx t ht, by simp⟩
      · rintro _ F ⟨s, ⟨hs, hst⟩, rfl⟩ _ _ ⟨y, hy, hl⟩
        exact ⟨x s ⊓ y, inf_comm (x s) y ▸ (h ht hs hst hy (hx s hs)).1, by
          rw [Set.insert_comm]; exact hl.insert _⟩
    rwa [Set.insert_eq_of_mem (Set.mem_image_of_mem x
      (show t ∈ {s | s ∈ D ∧ t ≤ s} from ⟨ht, le_rfl⟩))] at hind
  refine ⟨fun t => if ht : t ∈ D then (key t ht).choose else x t, ?_⟩
  have hl : ∀ t ∈ D, (if ht : t ∈ D then (key t ht).choose else x t) ∈ S t ∧
      IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (if ht : t ∈ D then (key t ht).choose else x t) := by
    intro t ht
    simpa [ht] using (key t ht).choose_spec
  refine ⟨fun t ht => (hl t ht).2, fun t ht => (hl t ht).1, fun s hs t ht hst => ?_⟩
  exact le_isGLB_iff (hl t ht).2 |>.2 fun a ha => (hl s hs).2.1
    (Set.image_mono (show {r | r ∈ D ∧ t ≤ r} ⊆ {r | r ∈ D ∧ s ≤ r} from
      fun _ hr => ⟨hr.1, hst.trans hr.2⟩) ha)

/-! ### Comparison with orders given by selections -/

/-- The induced set order is stronger than "there are ordered selections": nonempty sets with
`S ⊑ T` contain `a ∈ S` and `b ∈ T` with `a ≤ b` (Topkis, p. 32). -/
theorem claim_2_4_exists_ordered_selection {α : Type*} [Lattice α] {S T : Set α}
    (hS : S.Nonempty) (hT : T.Nonempty) (h : InducedLE S T) : ∃ a ∈ S, ∃ b ∈ T, a ≤ b := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  exact ⟨a, ha, _, (h ha hb).2, le_sup_left⟩

/-- The induced set order is weaker than "all selections are ordered": if every element of `S` lies
below every element of `T`, then `S ⊑ T` (Topkis, p. 32). -/
theorem claim_2_4_all_selections_ordered {α : Type*} [Lattice α] {S T : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ T, a ≤ b) : InducedLE S T :=
  fun a ha b hb => ⟨by rwa [inf_eq_left.2 (h a ha b hb)], by rwa [sup_eq_right.2 (h a ha b hb)]⟩

/-- Both comparisons with the orders by selections are strict, for sublattices of a two-point chain
(Topkis, p. 32): `{0, 1}` and `{0}` have ordered selections but are not related by the induced set
order, and `{0, 1}` is related to itself but not all of its selections are ordered. -/
theorem claim_2_4_selection_orders_strict :
    ((∃ a ∈ ({0, 1} : Set (Fin 2)), ∃ b ∈ ({0} : Set (Fin 2)), a ≤ b) ∧
      ¬ InducedLE ({0, 1} : Set (Fin 2)) {0}) ∧
    (InducedLE ({0, 1} : Set (Fin 2)) {0, 1} ∧
      ¬ ∀ a ∈ ({0, 1} : Set (Fin 2)), ∀ b ∈ ({0, 1} : Set (Fin 2)), a ≤ b) := by
  refine ⟨⟨⟨0, by simp, 0, rfl, le_rfl⟩, fun h => ?_⟩, fun a _ b _ => ?_, fun h => ?_⟩
  · have := (h (show (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp) (Set.mem_singleton 0)).2
    simp at this
  · have key : ∀ c : Fin 2, c ∈ ({0, 1} : Set (Fin 2)) := by
      intro c; fin_cases c <;> simp
    exact ⟨key _, key _⟩
  · exact absurd (h 1 (by simp) 0 (by simp)) (by decide)

/-! ### Increasing correspondences and sublattices of a product -/

/-- **Theorem 2.4.5**(a) (Topkis, p. 37). The section `S_t` of a sublattice of `X × T` is increasing
in `t` on the projection of the sublattice on `T`, the set of `t` with a nonempty section. -/
theorem theorem_2_4_5_a {α τ : Type*} [Lattice α] [Lattice τ] {S : Set (α × τ)}
    (hS : IsSublattice S) : IncreasingCorrOn (sectionAt S) {t | (sectionAt S t).Nonempty} := by
  intro s _ t _ hst x hx y hy
  have h1 := hS.infClosed (mem_sectionAt.1 hx) (mem_sectionAt.1 hy)
  have h2 := hS.supClosed (mem_sectionAt.1 hx) (mem_sectionAt.1 hy)
  rw [Prod.mk_inf_mk, inf_eq_left.2 hst] at h1
  rw [Prod.mk_sup_mk, sup_eq_right.2 hst] at h2
  exact ⟨h1, h2⟩

/-- **Theorem 2.4.5**(b) (Topkis, p. 37). Let the parameters form a chain and let the correspondence
`S` be increasing on the set of `t` with `S t` nonempty. Then the graph `{(x, t) | x ∈ S t}` is a
sublattice of `X × T`. -/
theorem theorem_2_4_5_b {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α}
    (h : IncreasingCorrOn S {t | (S t).Nonempty}) :
    IsSublattice {p : α × τ | p.1 ∈ S p.2} := by
  have key : ∀ (x y : α) (s t : τ), x ∈ S s → y ∈ S t → s ≤ t →
      x ⊓ y ∈ S (s ⊓ t) ∧ x ⊔ y ∈ S (s ⊔ t) := by
    intro x y s t hx hy hst
    have := h ⟨x, hx⟩ ⟨y, hy⟩ hst hx hy
    rwa [inf_eq_left.2 hst, sup_eq_right.2 hst]
  constructor
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    rcases le_total s t with hst | hst
    · exact (key x y s t hx hy hst).2
    · rw [sup_comm]; exact (key y x t s hy hx hst).2
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    rcases le_total s t with hst | hst
    · exact (key x y s t hx hy hst).1
    · rw [inf_comm]; exact (key y x t s hy hx hst).1

/-- For a chain `T` of parameters, a correspondence with nonempty values is increasing if and only
if its values are the sections of a sublattice of `X × T` (Topkis, p. 36). -/
theorem claim_2_4_increasing_iff_sections {α τ : Type*} [Lattice α] [LinearOrder τ]
    {S : τ → Set α} (hne : ∀ t, (S t).Nonempty) :
    IncreasingCorrOn S Set.univ ↔
      ∃ P : Set (α × τ), IsSublattice P ∧ ∀ t, sectionAt P t = S t := by
  constructor
  · intro h
    exact ⟨_, theorem_2_4_5_b (h.mono (Set.subset_univ _)), fun t => rfl⟩
  · rintro ⟨P, hP, hsec⟩
    have h := theorem_2_4_5_a hP
    rw [show sectionAt P = S from funext hsec] at h
    exact h.mono fun t _ => hne t

/-- The set `{(0, (0, 0)), (1, (0, 1)), (1, (1, 0)), (2, (1, 1))}` of **Example 2.4.3**
(Topkis, p. 37). -/
abbrev example243Set : Set (Fin 3 × (Fin 2 × Fin 2)) :=
  {(0, (0, 0)), (1, (0, 1)), (1, (1, 0)), (2, (1, 1))}

/-- **Example 2.4.3** (Topkis, p. 37). With `X = {0, 1, 2}` and `T = {0, 1} × {0, 1}`, which is not
a chain, the sections of `example243Set` are nonempty and increasing in `t` on all of `T`, but the
set is not a sublattice of `X × T`; no sublattice has these sections. So part (b) of
Theorem 2.4.5 needs the parameters to form a chain. -/
theorem example_2_4_3 :
    (∀ t, (sectionAt example243Set t).Nonempty) ∧
      IncreasingCorrOn (sectionAt example243Set) Set.univ ∧
      ¬ IsSublattice example243Set ∧
      ¬ ∃ P : Set (Fin 3 × (Fin 2 × Fin 2)), IsSublattice P ∧
        ∀ t, sectionAt P t = sectionAt example243Set t := by
  let f : Fin 2 × Fin 2 → Fin 3 := fun t => ⟨t.1.1 + t.2.1, by omega⟩
  have hsec : ∀ t, sectionAt example243Set t = {f t} := by
    intro t
    ext x
    simp only [sectionAt, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x t
    decide
  have hnot : ¬ IsSublattice example243Set := by
    intro h
    have := h.supClosed (show ((1 : Fin 3), ((0 : Fin 2), (1 : Fin 2))) ∈ example243Set by simp)
      (show ((1 : Fin 3), ((1 : Fin 2), (0 : Fin 2))) ∈ example243Set by simp)
    revert this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine ⟨fun t => ⟨f t, by rw [hsec]; rfl⟩, ?_, hnot, ?_⟩
  · rw [show sectionAt example243Set = fun t => {f t} from funext hsec, induced_singleton_corr]
    intro s _ t _ hst
    revert s t
    decide
  · rintro ⟨P, hP, hPs⟩
    refine hnot ?_
    have : P = example243Set := by
      ext ⟨x, t⟩
      exact Set.ext_iff.1 (hPs t) x
    exact this ▸ hP

/-- **Lemma 2.4.3** (Topkis, p. 37). If the parameters form a chain, then the union of the values of
an increasing correspondence is a sublattice. -/
theorem lemma_2_4_3 {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) : IsSublattice (⋃ t ∈ D, S t) := by
  constructor
  · intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    rcases le_total s t with hst | hst
    · exact Set.mem_iUnion₂.2 ⟨t, ht, (h hs ht hst hxs hyt).2⟩
    · exact Set.mem_iUnion₂.2 ⟨s, hs, sup_comm x y ▸ (h ht hs hst hyt hxs).2⟩
  · intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    rcases le_total s t with hst | hst
    · exact Set.mem_iUnion₂.2 ⟨s, hs, (h hs ht hst hxs hyt).1⟩
    · exact Set.mem_iUnion₂.2 ⟨t, ht, inf_comm x y ▸ (h ht hs hst hyt hxs).1⟩

/-- **Theorem 2.4.6** (Topkis, p. 38). Let the parameters form a chain and let each value of the
increasing correspondence `S` have a greatest element `g t` and a least element `l t`. Then there is
one sublattice `X'`, the union of the values, with `S t = X' ∩ [l t, g t]` for each `t`. -/
theorem theorem_2_4_6 {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {g l : τ → α} (hg : ∀ t ∈ D, IsGreatest (S t) (g t))
    (hl : ∀ t ∈ D, IsLeast (S t) (l t)) :
    ∃ X' : Set α, IsSublattice X' ∧ (∀ t ∈ D, S t = X' ∩ Set.Icc (l t) (g t)) ∧
      X' = ⋃ t ∈ D, S t := by
  refine ⟨_, lemma_2_4_3 h, fun t ht => Set.Subset.antisymm ?_ ?_, rfl⟩
  · exact fun x hx => ⟨Set.mem_iUnion₂.2 ⟨t, ht, hx⟩, (hl t ht).2 hx, (hg t ht).2 hx⟩
  · rintro x ⟨hx, hlx, hxg⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    rcases le_total t s with hts | hst
    · have := (h ht hs hts (hg t ht).1 hxs).1
      rwa [inf_eq_right.2 hxg] at this
    · have := (h hs ht hst hxs (hl t ht).1).2
      rwa [sup_eq_left.2 hlx] at this

/-! ### The weak induced set order -/

/-- The weak induced set order in terms of closed intervals (Topkis, p. 38). -/
theorem claim_2_4_weak_iff {α : Type*} [Preorder α] {S T : Set α} :
    WeakInducedLE S T ↔
      (∀ a ∈ S, (T ∩ Set.Ici a).Nonempty) ∧ ∀ b ∈ T, (S ∩ Set.Iic b).Nonempty :=
  Iff.rfl

/-- The weak induced set order is reflexive (Topkis, p. 38). -/
theorem claim_2_4_weak_refl {α : Type*} [Preorder α] (S : Set α) : WeakInducedLE S S :=
  ⟨fun a ha => ⟨a, ha, le_rfl⟩, fun a ha => ⟨a, ha, le_rfl⟩⟩

/-- The weak induced set order is transitive (Topkis, p. 38). -/
theorem claim_2_4_weak_trans {α : Type*} [Preorder α] {S T U : Set α} (h1 : WeakInducedLE S T)
    (h2 : WeakInducedLE T U) : WeakInducedLE S U := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := h1.1 a ha
    obtain ⟨c, hc, hbc⟩ := h2.1 b hb
    exact ⟨c, hc, hab.trans hbc⟩
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := h2.2 c hc
    obtain ⟨a, ha, hab⟩ := h1.2 b hb
    exact ⟨a, ha, hab.trans hbc⟩

/-- The weak induced set order is not antisymmetric (Topkis, p. 38): `{0, 1, 3}` and `{0, 2, 3}` are
related both ways. -/
theorem claim_2_4_weak_not_antisymm :
    WeakInducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} ∧ WeakInducedLE ({0, 2, 3} : Set ℕ) {0, 1, 3} ∧
      ({0, 1, 3} : Set ℕ) ≠ {0, 2, 3} := by
  refine ⟨⟨fun a ha => ⟨3, by simp, ?_⟩, fun b _ => ⟨0, by simp, Nat.zero_le b⟩⟩,
    ⟨fun a ha => ⟨3, by simp, ?_⟩, fun b _ => ⟨0, by simp, Nat.zero_le b⟩⟩, fun h => ?_⟩
  · rcases ha with rfl | rfl | rfl <;> omega
  · rcases ha with rfl | rfl | rfl <;> omega
  · have : (1 : ℕ) ∈ ({0, 2, 3} : Set ℕ) := h ▸ (by simp)
    simp at this

/-- On nonempty sets the induced set order is stronger than the weak induced set order
(Topkis, p. 38). -/
theorem claim_2_4_induced_weak {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (hT : T.Nonempty) (h : InducedLE S T) : WeakInducedLE S T := by
  obtain ⟨a₀, ha₀⟩ := hS
  obtain ⟨b₀, hb₀⟩ := hT
  exact ⟨fun a ha => ⟨_, (h ha hb₀).2, le_sup_left⟩, fun b hb => ⟨_, (h ha₀ hb).1, inf_le_right⟩⟩

/-- The induced set order is strictly stronger than the weak one, also for sublattices: `{0, 1, 3}`
and `{0, 2, 3}` are related by the weak order but not by the induced set order (Topkis, p. 38). -/
theorem claim_2_4_weak_not_induced :
    WeakInducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} ∧ ¬ InducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} := by
  refine ⟨claim_2_4_weak_not_antisymm.1, fun h => ?_⟩
  have := (h (show (1 : ℕ) ∈ ({0, 1, 3} : Set ℕ) by simp)
    (show (0 : ℕ) ∈ ({0, 2, 3} : Set ℕ) by simp)).2
  simp at this

/-- **Theorem 2.4.7** (Topkis, p. 38). Let `S` and `T` be sublattices. If
`S ∩ [a, b] ⊑_w T ∩ [a, b]` for each interval `[a, b]` that meets both `S` and `T`, then `S ⊑ T`.
Nonemptiness of `S` and `T` is not needed. -/
theorem theorem_2_4_7 {α : Type*} [Lattice α] {S T : Set α} (hS : IsSublattice S)
    (hT : IsSublattice T)
    (h : ∀ a b, (S ∩ Set.Icc a b).Nonempty → (T ∩ Set.Icc a b).Nonempty →
      WeakInducedLE (S ∩ Set.Icc a b) (T ∩ Set.Icc a b)) : InducedLE S T := by
  intro x hx y hy
  have hx' : x ∈ S ∩ Set.Icc (x ⊓ y) (x ⊔ y) := ⟨hx, inf_le_left, le_sup_left⟩
  have hy' : y ∈ T ∩ Set.Icc (x ⊓ y) (x ⊔ y) := ⟨hy, inf_le_right, le_sup_right⟩
  have hw := h _ _ ⟨x, hx'⟩ ⟨y, hy'⟩
  constructor
  · obtain ⟨z, hz, hzy⟩ := hw.2 y hy'
    have : x ⊓ y = x ⊓ z :=
      le_antisymm (le_inf inf_le_left hz.2.1) (le_inf inf_le_left (inf_le_of_right_le hzy))
    exact this ▸ hS.infClosed hx hz.1
  · obtain ⟨z, hz, hxz⟩ := hw.1 x hx'
    have : x ⊔ y = z ⊔ y :=
      le_antisymm (sup_le (le_sup_of_le_left hxz) le_sup_right) (sup_le hz.2.2 le_sup_right)
    exact this ▸ hT.supClosed hz.1 hy

/-- The converse of **Theorem 2.4.7**, so that the theorem characterises the induced set order in
terms of the weak one, as the text says (Topkis, p. 38). -/
theorem theorem_2_4_7_iff {α : Type*} [Lattice α] {S T : Set α} (hS : IsSublattice S)
    (hT : IsSublattice T) :
    InducedLE S T ↔ ∀ a b, (S ∩ Set.Icc a b).Nonempty → (T ∩ Set.Icc a b).Nonempty →
      WeakInducedLE (S ∩ Set.Icc a b) (T ∩ Set.Icc a b) := by
  refine ⟨fun h a b hSn hTn => claim_2_4_induced_weak hSn hTn ?_, theorem_2_4_7 hS hT⟩
  exact fun x hx y hy => ⟨⟨(h hx.1 hy.1).1, le_inf hx.2.1 hy.2.1, inf_le_of_left_le hx.2.2⟩,
    ⟨(h hx.1 hy.1).2, le_sup_of_le_left hx.2.1, sup_le hx.2.2 hy.2.2⟩⟩

end Topkis.Lattices
