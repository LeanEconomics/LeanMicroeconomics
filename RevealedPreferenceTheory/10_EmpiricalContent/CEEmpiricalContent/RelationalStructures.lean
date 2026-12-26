/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Languages, data sets, theories and empirical content

Chambers and Echenique, *Revealed Preference Theory*, Section 13.1 (pp. 188-192).

A language is a finite set of relation symbols with positive arities. A structure interprets the
symbols on a nonempty domain; a data set is a structure with a finite domain, read as a finite
list of observations. A structure rationalizes a data set when the observed objects belong to its
domain and the observed relations hold in it. A theory is a class of structures closed under
isomorphism. The empirical content `ec T` consists of the structures that rationalize no data set
falsifying `T`. Theorem 13.1, which the book states without proof, says that `ec T` is
axiomatized by the universal negations of conjunctions of atomic formulas (UNCAF axioms) that
are true in `T`.

Domains are types, not sets, so "the domain of the data is a subset of the domain of the
structure" is expressed by an injective map. Since theories are closed under isomorphism this is
the notion of the book: see `claim_13_1_rationalizes_iff_subset`.
-/

namespace CE.EmpiricalContent

universe u

/-- A **language** (Chambers-Echenique, p. 188): finitely many relation symbols, each with a
positive arity. -/
structure Language where
  /-- the relation symbols -/
  Sym : Type
  /-- the arity of a symbol -/
  arity : Sym → ℕ
  finite_sym : Finite Sym
  arity_pos : ∀ R, 0 < arity R

/-- An `L`-**structure** (p. 189): a nonempty domain with a relation for every symbol. -/
structure RelStructure (L : Language) where
  /-- the domain -/
  carrier : Type u
  nonempty : Nonempty carrier
  /-- the interpretation of the symbols -/
  rel : (R : L.Sym) → (Fin (L.arity R) → carrier) → Prop

/-- An `L`-**data set** (p. 188): finitely many objects, at least one, and observed relations
among them. -/
structure Dataset (L : Language) where
  /-- the observed objects and relations -/
  obs : RelStructure.{u} L
  finite : Finite obs.carrier

variable {L : Language}

/-- `M` is contained in `N` up to the names of the objects: an injective map preserves all
relations that hold in `M`. -/
def Embeds (M N : RelStructure.{u} L) : Prop :=
  ∃ f : M.carrier → N.carrier, Function.Injective f ∧ ∀ R v, M.rel R v → N.rel R (f ∘ v)

/-- `M` and `N` are **isomorphic** (p. 189): a bijection preserves the interpretations of all
symbols. -/
def Isomorphic (M N : RelStructure.{u} L) : Prop :=
  ∃ e : M.carrier ≃ N.carrier, ∀ R v, M.rel R v ↔ N.rel R (e ∘ v)

/-- `M` **rationalizes** the data set `D` (p. 189): the observed objects are in the domain of `M`
and the observed relations hold in `M`. Relations of `M` need not have been observed. -/
def Rationalizes (M : RelStructure.{u} L) (D : Dataset.{u} L) : Prop := Embeds D.obs M

theorem Embeds.refl (M : RelStructure.{u} L) : Embeds M M :=
  ⟨id, Function.injective_id, fun _ _ h => h⟩

theorem Embeds.trans {M N K : RelStructure.{u} L} (h : Embeds M N) (h' : Embeds N K) :
    Embeds M K := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨g, hg, hs⟩ := h'
  exact ⟨g ∘ f, hg.comp hf, fun R v hv => hs R _ (hr R v hv)⟩

theorem Isomorphic.refl (M : RelStructure.{u} L) : Isomorphic M M :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem Isomorphic.symm {M N : RelStructure.{u} L} (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun R v => ?_⟩
  rw [he R (e.symm ∘ v)]
  have : e ∘ (e.symm ∘ v) = v := by
    funext i
    simp
  rw [this]

theorem Isomorphic.trans {M N K : RelStructure.{u} L} (h : Isomorphic M N)
    (h' : Isomorphic N K) : Isomorphic M K := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨e.trans g, fun R v => (he R v).trans (hg R _)⟩

theorem Isomorphic.embeds {M N : RelStructure.{u} L} (h : Isomorphic M N) : Embeds M N := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, e.injective, fun R v => (he R v).1⟩

/-- Rationalization in the words of the book (p. 189): up to the names of the objects, `M`
rationalizes `D` iff the domain of `D` is a finite set of elements of `M` and every relation of
`D` is a subset of the relation of `M`. -/
theorem claim_13_1_rationalizes_iff_subset (M : RelStructure.{u} L) (D : Dataset.{u} L) :
    Rationalizes M D ↔ ∃ (S : Set M.carrier) (hS : Nonempty S)
      (r : (R : L.Sym) → (Fin (L.arity R) → S) → Prop), S.Finite ∧
        (∀ R v, r R v → M.rel R (fun i => (v i : M.carrier))) ∧
          Isomorphic D.obs ⟨S, hS, r⟩ := by
  constructor
  · rintro ⟨f, hf, hr⟩
    have hfin := D.finite
    let e := Equiv.ofInjective f hf
    refine ⟨Set.range f, D.obs.nonempty.map e, fun R v => D.obs.rel R (e.symm ∘ v),
      Set.finite_range f, fun R v hv => ?_, e, fun R v => ?_⟩
    · have h := hr R _ hv
      have h2 : f ∘ (e.symm ∘ v) = fun i => (v i : M.carrier) := by
        funext i
        exact congrArg Subtype.val (e.apply_symm_apply (v i))
      rwa [h2] at h
    · have h2 : e.symm ∘ (e ∘ v) = v := by
        funext i
        simp
      change _ ↔ D.obs.rel R (e.symm ∘ (e ∘ v))
      rw [h2]
  · rintro ⟨S, hS, r, -, hr, e, he⟩
    exact ⟨fun a => (e a : M.carrier), Subtype.val_injective.comp e.injective,
      fun R v hv => hr R _ ((he R v).1 hv)⟩

/-- An `L`-**theory** (p. 189): a class of structures closed under isomorphism. -/
structure Theory (L : Language) where
  /-- the structures of the theory -/
  mem : RelStructure.{u} L → Prop
  iso_closed : ∀ M N, Isomorphic M N → mem M → mem N

theorem theory_ext {T T' : Theory.{u} L} (h : ∀ M, T.mem M ↔ T'.mem M) : T = T' := by
  cases T
  cases T'
  congr
  funext M
  exact propext (h M)

/-- `T ⊆ T'`: every structure of `T` is one of `T'`. -/
def Theory.Sub (T T' : Theory.{u} L) : Prop := ∀ M, T.mem M → T'.mem M

/-- The intersection `T ∩ T'`. -/
def Theory.inter (T T' : Theory.{u} L) : Theory L where
  mem M := T.mem M ∧ T'.mem M
  iso_closed M N h hM := ⟨T.iso_closed M N h hM.1, T'.iso_closed M N h hM.2⟩

/-- The data set `D` is `T`-**rationalizable** (p. 189). -/
def Rationalizable (T : Theory.{u} L) (D : Dataset.{u} L) : Prop :=
  ∃ M, T.mem M ∧ Rationalizes M D

/-- The data set `D` **falsifies** `T` (p. 189): it is not `T`-rationalizable. -/
def Falsifies (D : Dataset.{u} L) (T : Theory.{u} L) : Prop := ¬ Rationalizable T D

/-- The **empirical content** of `T` (p. 190): the structures that do not rationalize any data
set that falsifies `T`. -/
def ec (T : Theory.{u} L) : Theory.{u} L where
  mem M := ∀ D, Falsifies D T → ¬ Rationalizes M D
  iso_closed _ _ h hM D hD hN := hM D hD (hN.trans h.symm.embeds)

/-- A structure contained in a structure of `T` belongs to the empirical content of `T`. -/
theorem mem_ec_of_embeds {T : Theory.{u} L} {M N : RelStructure.{u} L} (h : Embeds M N)
    (hN : T.mem N) : (ec T).mem M :=
  fun _ hD hM => hD ⟨N, hN, hM.trans h⟩

/-- For a finite structure the converse holds. -/
theorem mem_ec_iff_of_finite {T : Theory.{u} L} {M : RelStructure.{u} L}
    (hM : Finite M.carrier) : (ec T).mem M ↔ ∃ N, T.mem N ∧ Embeds M N := by
  refine ⟨fun h => ?_, fun ⟨N, hN, h⟩ => mem_ec_of_embeds h hN⟩
  by_contra hn
  exact h ⟨M, hM⟩ hn (Embeds.refl M)

/-- `T ⊆ ec T`: the empirical content weakens the theory. -/
theorem claim_13_1_subset_ec (T : Theory.{u} L) : T.Sub (ec T) :=
  fun M hM => mem_ec_of_embeds (Embeds.refl M) hM

/-- The theory `T` and its empirical content are falsified by the same data sets. -/
theorem claim_13_1_ec_same_data (T : Theory.{u} L) (D : Dataset.{u} L) :
    Rationalizable (ec T) D ↔ Rationalizable T D := by
  refine ⟨fun ⟨M, hM, h⟩ => ?_, fun ⟨M, hM, h⟩ => ⟨M, claim_13_1_subset_ec T M hM, h⟩⟩
  by_contra hn
  exact hM D hn h

/-- The empirical content is the most one can weaken a theory without changing the data sets
that falsify it (p. 190): it contains every theory rationalizing only `T`-rationalizable data. -/
theorem claim_13_1_ec_greatest (T T' : Theory.{u} L)
    (h : ∀ D, Rationalizable T' D → Rationalizable T D) : T'.Sub (ec T) :=
  fun M hM D hD hMD => hD (h D ⟨M, hM, hMD⟩)

theorem ec_mono {T T' : Theory.{u} L} (h : T.Sub T') : (ec T).Sub (ec T') :=
  fun _ hM D hD => hM D fun ⟨N, hN, hND⟩ => hD ⟨N, h N hN, hND⟩

theorem ec_ec (T : Theory.{u} L) : ec (ec T) = ec T :=
  theory_ext fun M => ⟨fun hM D hD => hM D fun h => hD ((claim_13_1_ec_same_data T D).1 h),
    claim_13_1_subset_ec _ M⟩

/-- Two theories have the same empirical content iff the same data sets are rationalizable
(p. 190). -/
theorem claim_13_1_same_ec_iff (T T' : Theory.{u} L) :
    ec T = ec T' ↔ ∀ D, Rationalizable T D ↔ Rationalizable T' D := by
  constructor
  · intro h D
    rw [← claim_13_1_ec_same_data T, h, claim_13_1_ec_same_data]
  · intro h
    exact theory_ext fun M => ⟨fun hM D hD => hM D fun h' => hD ((h D).1 h'),
      fun hM D hD => hM D fun h' => hD ((h D).2 h')⟩

/-! ### UNCAF axioms -/

/-- **Atomic formulas** with variables in `V` (p. 191): `x = y`, `x ≠ y`, or `R(x₁, …, xₙ)` for
a relation symbol `R`. The three summands are these three cases. -/
abbrev Atom (L : Language) (V : Type) : Type :=
  (V × V) ⊕ (V × V) ⊕ ((R : L.Sym) × (Fin (L.arity R) → V))

/-- The atomic formula holds in `M` when the variables have the values `v`. -/
def atomHolds (M : RelStructure.{u} L) {V : Type} (v : V → M.carrier) : Atom L V → Prop
  | .inl (a, b) => v a = v b
  | .inr (.inl (a, b)) => v a ≠ v b
  | .inr (.inr ⟨R, t⟩) => M.rel R (v ∘ t)

/-- The axiom `∀ v₁ … ∀ vₙ ¬ (φ₁ ∧ ⋯ ∧ φₘ)`, a **universal negation of a conjunction of atomic
formulas** (UNCAF axiom, p. 191), given by the number of variables and the list of conjuncts. -/
structure UncafAxiom (L : Language) where
  /-- the number of variables -/
  numVars : ℕ
  /-- the atomic formulas in the conjunction -/
  atoms : List (Atom L (Fin numVars))
  atoms_ne : atoms ≠ []

/-- The UNCAF axiom is true in `M`: no values of the variables satisfy all the atomic
formulas. -/
def UncafAxiom.TrueIn (φ : UncafAxiom L) (M : RelStructure.{u} L) : Prop :=
  ∀ v : Fin φ.numVars → M.carrier, ¬ ∀ a ∈ φ.atoms, atomHolds M v a

/-- Renaming the variables of an atomic formula. -/
def atomMap {V W : Type} (e : V → W) : Atom L V → Atom L W
  | .inl (a, b) => .inl (e a, e b)
  | .inr (.inl (a, b)) => .inr (.inl (e a, e b))
  | .inr (.inr ⟨R, t⟩) => .inr (.inr ⟨R, e ∘ t⟩)

theorem atomHolds_map (M : RelStructure.{u} L) {V W : Type} (e : V → W) (v : W → M.carrier)
    (a : Atom L V) : atomHolds M v (atomMap e a) ↔ atomHolds M (v ∘ e) a := by
  rcases a with ⟨a, b⟩ | ⟨a, b⟩ | ⟨R, t⟩ <;> exact Iff.rfl

/-- The UNCAF axiom whose variables are named by a finite type. -/
noncomputable def mkAxiom {V : Type} [Fintype V] (atoms : List (Atom L V)) (h : atoms ≠ []) :
    UncafAxiom L where
  numVars := Fintype.card V
  atoms := atoms.map (atomMap (Fintype.equivFin V))
  atoms_ne := by simpa using h

theorem mkAxiom_trueIn {V : Type} [Fintype V] (atoms : List (Atom L V)) (h : atoms ≠ [])
    (M : RelStructure.{u} L) :
    (mkAxiom atoms h).TrueIn M ↔ ∀ v : V → M.carrier, ¬ ∀ a ∈ atoms, atomHolds M v a := by
  constructor
  · intro hφ v hv
    refine hφ (v ∘ (Fintype.equivFin V).symm) fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have h2 : (v ∘ (Fintype.equivFin V).symm) ∘ Fintype.equivFin V = v := by
      funext i
      simp
    have h3 := hv b hb
    rw [← h2] at h3
    exact (atomHolds_map M _ _ b).2 h3
  · intro hφ v hv
    exact hφ (v ∘ Fintype.equivFin V) fun a ha =>
      (atomHolds_map M _ v a).1 (hv _ (List.mem_map_of_mem ha))

/-- UNCAF axioms are inherited by contained structures. -/
theorem UncafAxiom.TrueIn.of_embeds {φ : UncafAxiom L} {M N : RelStructure.{u} L}
    (hN : φ.TrueIn N) (h : Embeds M N) : φ.TrueIn M := by
  obtain ⟨f, hf, hr⟩ := h
  intro v hv
  refine hN (f ∘ v) fun a ha => ?_
  have := hv a ha
  rcases a with ⟨a, b⟩ | ⟨a, b⟩ | ⟨R, t⟩
  · exact congrArg f this
  · exact fun hab => this (hf hab)
  · exact hr R _ this

/-- `T(Φ)`, the theory of the structures in which all axioms of `Φ` are true (p. 191). -/
def theoryOf (Φ : Set (UncafAxiom L)) : Theory.{u} L where
  mem M := ∀ φ ∈ Φ, φ.TrueIn M
  iso_closed _ _ h hM φ hφ := (hM φ hφ).of_embeds h.symm.embeds

/-- `uncaf(T)`, the UNCAF axioms that are true in all members of `T` (p. 191). -/
def uncaf (T : Theory.{u} L) : Set (UncafAxiom L) := {φ | ∀ M, T.mem M → φ.TrueIn M}

/-- The UNCAF axiom that rules out a data set: its variables are the observed objects, and it
negates the conjunction of everything observed. It is true exactly in the structures that do not
rationalize the data set. -/
theorem exists_uncaf_of_dataset (D : Dataset.{u} L) :
    ∃ φ : UncafAxiom L, ∀ M : RelStructure.{u} L, φ.TrueIn M ↔ ¬ Rationalizes M D := by
  classical
  have hD := D.finite
  have hL := L.finite_sym
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D.obs.carrier
  have hfin : Set.Finite {a : Atom L (Fin n) | atomHolds D.obs e.symm a} := by
    have : ∀ R : L.Sym, Finite (Fin (L.arity R) → Fin n) := fun R => inferInstance
    exact Set.toFinite _
  obtain ⟨d⟩ := D.obs.nonempty
  have hmem : ∀ a, a ∈ hfin.toFinset.toList ↔ atomHolds D.obs e.symm a := fun a => by simp
  have hne : hfin.toFinset.toList ≠ [] := by
    have : (Sum.inl (e d, e d) : Atom L (Fin n)) ∈ hfin.toFinset.toList := (hmem _).2 rfl
    exact List.ne_nil_of_mem this
  refine ⟨⟨n, _, hne⟩, fun M => not_iff_not.1 ?_⟩
  rw [not_not]
  constructor
  · intro h
    unfold UncafAxiom.TrueIn at h
    push Not at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v ∘ e, fun a b hab => ?_, fun R t ht => ?_⟩
    · by_contra hne
      have := hv (Sum.inr (Sum.inl (e a, e b))) ((hmem _).2 (by simpa [atomHolds] using hne))
      exact this hab
    · have h2 : e.symm ∘ (e ∘ t) = t := by
        funext i
        simp
      have := hv (Sum.inr (Sum.inr ⟨R, e ∘ t⟩)) ((hmem _).2 (by
        change D.obs.rel R (e.symm ∘ (e ∘ t))
        rwa [h2]))
      exact this
  · rintro ⟨f, hf, hr⟩ h
    refine h (f ∘ e.symm) fun a ha => ?_
    have h3 := (hmem a).1 ha
    rcases a with ⟨a, b⟩ | ⟨a, b⟩ | ⟨R, t⟩
    · exact congrArg f h3
    · exact fun hab => h3 (hf hab)
    · exact hr R _ h3

/-- **Theorem 13.1** (Chambers-Echenique, p. 191): the empirical content of a theory is
axiomatized by the UNCAF axioms that are true in the theory. The book gives no proof. -/
theorem theorem_13_1 (T : Theory.{u} L) : ec T = theoryOf (uncaf T) := by
  refine theory_ext fun M => ⟨fun hM φ hφ v hv => ?_, fun hM D hD => ?_⟩
  · -- the values of the variables form a data set
    obtain ⟨m⟩ := M.nonempty
    let S : Set M.carrier := insert m (Set.range v)
    let N : RelStructure.{u} L :=
      ⟨S, ⟨⟨m, Set.mem_insert _ _⟩⟩, fun R t => M.rel R (fun i => (t i : M.carrier))⟩
    have hS : Finite S := ((Set.finite_range v).insert m).to_subtype
    have hN : Embeds N M := ⟨Subtype.val, Subtype.val_injective, fun R t ht => ht⟩
    have hr : Rationalizable T ⟨N, hS⟩ := by
      by_contra hn
      exact hM ⟨N, hS⟩ hn hN
    obtain ⟨K, hK, hNK⟩ := hr
    refine ((hφ K hK).of_embeds hNK) (fun i => ⟨v i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩)
      fun a ha => ?_
    have h3 := hv a ha
    rcases a with ⟨a, b⟩ | ⟨a, b⟩ | ⟨R, t⟩
    · exact Subtype.ext h3
    · exact fun hab => h3 (congrArg Subtype.val hab)
    · exact h3
  · obtain ⟨φ, hφ⟩ := exists_uncaf_of_dataset D
    exact (hφ M).1 (hM φ fun N hN => (hφ N).2 fun h => hD ⟨N, hN, h⟩)

/-- A theory coincides with its empirical content iff it has an UNCAF axiomatization. -/
theorem claim_13_1_eq_ec_iff (T : Theory.{u} L) :
    ec T = T ↔ ∃ Φ : Set (UncafAxiom L), T = theoryOf Φ := by
  constructor
  · exact fun h => ⟨uncaf T, by rw [← theorem_13_1, h]⟩
  · rintro ⟨Φ, rfl⟩
    refine theory_ext fun M => ⟨fun hM φ hφ => ?_, claim_13_1_subset_ec _ M⟩
    rw [theorem_13_1] at hM
    exact hM φ fun N hN => hN φ hφ

/-! ### Relative theories (p. 192) -/

/-- The **empirical content of `T` relative to `T'`** (p. 192): the structures of `T'` that do
not rationalize any data set falsifying `T`. -/
def ecRel (T' T : Theory.{u} L) : Theory.{u} L where
  mem M := T'.mem M ∧ ∀ D, Falsifies D T → ¬ Rationalizes M D
  iso_closed M N h hM := ⟨T'.iso_closed M N h hM.1, (ec T).iso_closed M N h hM.2⟩

/-- Display (13.2), p. 192. -/
theorem claim_13_1_display_13_2 (T' T : Theory.{u} L) : ecRel T' T = (ec T).inter T' :=
  theory_ext fun _ => and_comm

/-- **Corollary 13.2** (Chambers-Echenique, p. 192). -/
theorem corollary_13_2 (T T' : Theory.{u} L) (_h : T.Sub T') :
    ecRel T' T = (theoryOf (uncaf T)).inter T' := by
  rw [claim_13_1_display_13_2, theorem_13_1]

/-- Consequence of Corollary 13.2 (p. 192): `T ⊆ T'` makes no non-falsifiable claims relative to
`T'` iff it has an UNCAF axiomatization relative to `T'`. -/
theorem claim_13_1_relative_iff (T T' : Theory.{u} L) (h : T.Sub T') :
    ecRel T' T = T ↔ ∃ Φ : Set (UncafAxiom L), T = (theoryOf Φ).inter T' := by
  constructor
  · exact fun hT => ⟨uncaf T, by rw [← corollary_13_2 T T' h, hT]⟩
  · rintro ⟨Φ, hΦ⟩
    refine theory_ext fun M => ⟨fun hM => ?_, fun hM => ⟨h M hM, claim_13_1_subset_ec T M hM⟩⟩
    have h2 : (theoryOf (uncaf T)).mem M := by
      rw [← theorem_13_1]
      exact hM.2
    rw [hΦ]
    exact ⟨fun φ hφ => h2 φ fun N hN => by
      rw [hΦ] at hN
      exact hN.1 φ hφ, hM.1⟩

/-- The empirical content of `T` relative to `T'` admits an UNCAF axiomatization relative to
`T'` (p. 192). -/
theorem claim_13_1_relative_axiomatized (T T' : Theory.{u} L) :
    ∃ Φ : Set (UncafAxiom L), ecRel T' T = (theoryOf Φ).inter T' :=
  ⟨uncaf T, by rw [claim_13_1_display_13_2, theorem_13_1]⟩

/-! ### Languages with binary relation symbols -/

/-- The language with a finite set `S` of binary relation symbols. -/
def binLang (S : Type) [h : Finite S] : Language := ⟨S, fun _ => 2, h, fun _ => Nat.two_pos⟩

variable {S : Type} [Finite S]

/-- The structure given by binary relations on a nonempty type. -/
def binStr (α : Type u) [h : Nonempty α] (r : S → α → α → Prop) : RelStructure.{u} (binLang S) :=
  ⟨α, h, fun R (v : Fin 2 → α) => r R (v 0) (v 1)⟩

/-- The binary relation of a symbol in a structure. -/
def RelStructure.bin (M : RelStructure.{u} (binLang S)) (R : S) (a b : M.carrier) : Prop :=
  M.rel R (fun i : Fin 2 => ![a, b] i)

theorem bin_iff_rel (M : RelStructure.{u} (binLang S)) (R : S) (v : Fin 2 → M.carrier) :
    M.rel R v ↔ M.bin R (v 0) (v 1) := by
  have : v = fun i : Fin 2 => ![v 0, v 1] i := by
    funext i
    fin_cases i <;> rfl
  unfold RelStructure.bin
  rw [← this]

theorem binStr_bin (α : Type u) [Nonempty α] (r : S → α → α → Prop) (R : S) (a b : α) :
    (binStr α r).bin R a b ↔ r R a b := Iff.rfl

theorem bin_embeds_iff {M N : RelStructure.{u} (binLang S)} : Embeds M N ↔
    ∃ f : M.carrier → N.carrier, Function.Injective f ∧
      ∀ R a b, M.bin R a b → N.bin R (f a) (f b) := by
  refine exists_congr fun f => and_congr_right fun _ => ⟨fun h R a b hab => ?_, fun h R v hv => ?_⟩
  · exact (bin_iff_rel N R _).1 (h R _ hab)
  · exact (bin_iff_rel N R _).2 (h R _ _ ((bin_iff_rel M R v).1 hv))

theorem bin_isomorphic_iff {M N : RelStructure.{u} (binLang S)} : Isomorphic M N ↔
    ∃ e : M.carrier ≃ N.carrier, ∀ R a b, M.bin R a b ↔ N.bin R (e a) (e b) := by
  refine exists_congr fun f => ⟨fun h R a b => ?_, fun h R v => ?_⟩
  · exact (h R _).trans (bin_iff_rel N R _)
  · exact ((bin_iff_rel M R v).trans (h R _ _)).trans (bin_iff_rel N R (f ∘ v)).symm

/-- The atomic formula `x R y`. -/
def binAtom {V : Type} (R : S) (a b : V) : Atom (binLang S) V :=
  .inr (.inr ⟨R, fun i : Fin 2 => ![a, b] i⟩)

theorem binAtom_holds (M : RelStructure.{u} (binLang S)) {V : Type} (v : V → M.carrier) (R : S)
    (a b : V) : atomHolds M v (binAtom R a b) ↔ M.bin R (v a) (v b) :=
  bin_iff_rel M R _

end CE.EmpiricalContent
