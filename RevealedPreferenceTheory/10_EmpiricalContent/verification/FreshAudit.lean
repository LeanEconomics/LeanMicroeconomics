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
import Mathlib.ModelTheory.Semantics
import CEFoundations.UtilityRepresentation
import CEAbstractChoice.WeakAxiomTheorems
import CEFoundations.IntegerAlternative
import CEFoundations.OrderPairs
import CEFoundations.Supergradients
import CEAbstractChoice.Satisficing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Function
import CEFoundations.LinearAlternative
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# UNCAF axioms as first-order sentences

Chambers and Echenique, *Revealed Preference Theory*, Section 13.1.1 (pp. 190-191). The book
writes its axioms as strings of a first-order language and refers to Marker's textbook. This
module connects the notions of `CEEmpiricalContent.RelationalStructures` with Mathlib's
first-order languages: every UNCAF axiom is a first-order sentence, and it is true in a structure
exactly when the sentence is realized.
-/

namespace CE.EmpiricalContent

open FirstOrder

universe u

variable {L : Language}

/-- The first-order language, in the sense of Mathlib, with the relation symbols of `L` and no
function symbols. -/
def firstOrderLang (L : Language) : FirstOrder.Language :=
  ⟨fun _ => Empty, fun n => {R : L.Sym // L.arity R = n}⟩

/-- A structure for `L` as a first-order structure. -/
abbrev firstOrderStructure (M : RelStructure.{u} L) : (firstOrderLang L).Structure M.carrier where
  funMap f := Empty.elim f
  RelMap R v := M.rel R.1 (v ∘ Fin.cast R.2)

/-- An atomic formula as a first-order formula with bound variables. -/
def atomFormula {n : ℕ} : Atom L (Fin n) → (firstOrderLang L).BoundedFormula Empty n
  | .inl (a, b) => (FirstOrder.Language.Term.var (Sum.inr a)).bdEqual
      (FirstOrder.Language.Term.var (Sum.inr b))
  | .inr (.inl (a, b)) => ((FirstOrder.Language.Term.var (Sum.inr a)).bdEqual
      (FirstOrder.Language.Term.var (Sum.inr b))).not
  | .inr (.inr ⟨R, t⟩) => FirstOrder.Language.Relations.boundedFormula
      (⟨R, rfl⟩ : (firstOrderLang L).Relations (L.arity R))
      fun i => FirstOrder.Language.Term.var (Sum.inr (t i))

theorem atomFormula_realize (M : RelStructure.{u} L) {n : ℕ} (a : Atom L (Fin n))
    (v : Fin n → M.carrier) :
    letI := firstOrderStructure M
    (atomFormula a).Realize (Empty.elim : Empty → M.carrier) v ↔ atomHolds M v a := by
  let _ := firstOrderStructure M
  rcases a with ⟨a, b⟩ | ⟨a, b⟩ | ⟨R, t⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

/-- The sentence `∀ v₁ … ∀ vₙ ¬ (φ₁ ∧ ⋯ ∧ φₘ)`. -/
def UncafAxiom.sentence (φ : UncafAxiom L) : (firstOrderLang L).Sentence :=
  (((φ.atoms.map atomFormula).foldr (· ⊓ ·) ⊤).not).alls

/-- An UNCAF axiom is true in `M` iff the corresponding first-order sentence holds in `M`
(p. 191). -/
theorem claim_13_1_uncaf_sentence (φ : UncafAxiom L) (M : RelStructure.{u} L) :
    letI := firstOrderStructure M
    φ.TrueIn M ↔ M.carrier ⊨ φ.sentence := by
  let _ := firstOrderStructure M
  unfold UncafAxiom.sentence UncafAxiom.TrueIn FirstOrder.Language.Sentence.Realize
    FirstOrder.Language.Formula.Realize
  refine Iff.trans ?_ FirstOrder.Language.BoundedFormula.realize_alls.symm
  refine forall_congr' fun v => ?_
  rw [FirstOrder.Language.BoundedFormula.realize_not]
  refine not_congr ?_
  rw [FirstOrder.Language.BoundedFormula.realize_foldr_inf, List.forall_mem_map]
  refine forall₂_congr fun a _ => ?_
  rw [← atomFormula_realize M a v]
  exact iff_of_eq (congrArg (fun w => (atomFormula a).Realize w v) (Subsingleton.elim _ _))

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The empirical content of rational choice

Chambers and Echenique, *Revealed Preference Theory*, Chapter 13 (pp. 186-192): Popper's swans,
the axioms of a weak order and its strict part, the theories of rational choice and of utility
maximization, the data sets `D₁` and `D₂`, and the sense in which the generalized axiom of
revealed preference (GARP) is the empirical content of completeness and transitivity.

Display (13.1) allows only the closing comparison of a cycle to be strict. That is enough when
every observed strict comparison is also observed as a weak one, but not for general data sets:
`D₂` satisfies (13.1) and falsifies the theory (`claim_13_0_display_13_1_printed_false`). The
corrected axioms allow every link to be weak or strict (`claim_13_1_garp`).
-/

namespace CE.EmpiricalContent

open CE.Foundations Relation

universe u

/-! ### Cycles indexed by `Fin (m + 1)` -/

/-- A transitive relation holds between any two members of a cycle. -/
theorem fin_cycle_all {X : Type*} {B : X → X → Prop} (hr : ∀ x, B x x)
    (ht : ∀ x y z, B x y → B y z → B x z) {m : ℕ} {x : Fin (m + 1) → X}
    (h : ∀ i, B (x i) (x (i + 1))) (i j : Fin (m + 1)) : B (x i) (x j) := by
  have h0 : ∀ j, B (x 0) (x j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact hr _
    | succ k ih =>
      have := h k.castSucc
      rw [Fin.coeSucc_eq_succ] at this
      exact ht _ _ _ ih this
  have h1 : ∀ j, B (x j) (x (Fin.last m)) := by
    intro j
    induction j using Fin.reverseInduction with
    | last => exact hr _
    | cast k ih =>
      have := h k.castSucc
      rw [Fin.coeSucc_eq_succ] at this
      exact ht _ _ _ this ih
  have h2 := h (Fin.last m)
  rw [Fin.last_add_one] at h2
  exact ht _ _ _ (h1 i) (ht _ _ _ h2 (h0 j))

/-- Cycles in which each comparison is weak or strict and at least one is strict: the pair
`⟨R ∪ P, P⟩` is acyclic iff there are none. -/
theorem acyclic_iff_no_mixed_cycle {X : Type*} {R P : X → X → Prop} :
    AcyclicPair (fun x y => R x y ∨ P x y) P ↔
      ¬ ∃ (m : ℕ) (s : Fin (m + 1) → Bool) (x : Fin (m + 1) → X), (∃ i, s i = true) ∧
        ∀ i, if s i = true then P (x i) (x (i + 1)) else R (x i) (x (i + 1)) := by
  constructor
  · rintro h ⟨m, s, x, ⟨i, hi⟩, hx⟩
    have h1 : ∀ i, ReflTransGen (fun x y => R x y ∨ P x y) (x i) (x (i + 1)) := by
      intro i
      have := hx i
      split_ifs at this
      · exact ReflTransGen.single (Or.inr this)
      · exact ReflTransGen.single (Or.inl this)
    have h2 := hx i
    rw [hi] at h2
    exact h _ _ (fin_cycle_all (fun _ => ReflTransGen.refl) (fun _ _ _ => ReflTransGen.trans)
      h1 (i + 1) i) (by simpa using h2)
  · intro h
    rw [claim_1_3_acyclic_iff_no_cycle]
    rintro ⟨L, x, hL, hR, hP⟩
    classical
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by lia⟩
    refine h ⟨m, fun i => decide (P (x i) (x (i + 1 : Fin (m + 1)))), fun i => x i,
      ⟨Fin.last m, ?_⟩, fun i => ?_⟩
    · simpa using hP
    · split_ifs with hi
      · simpa using hi
      · have hi' : ¬ P (x i) (x (i + 1 : Fin (m + 1))) := by simpa using hi
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [Fin.coeSucc_eq_succ] at hi' ⊢
          have := hR k (by lia)
          simp only [Fin.val_castSucc, Fin.val_succ] at hi' ⊢
          exact this.resolve_right hi'
        · exact absurd (by simpa using hP) hi'

/-- Cycles in which only the closing comparison is strict. -/
theorem acyclic_iff_no_closing_cycle {X : Type*} {R P : X → X → Prop} :
    AcyclicPair R P ↔ ¬ ∃ (m : ℕ) (x : Fin (m + 1) → X),
      ∀ i, if i = Fin.last m then P (x i) (x (i + 1)) else R (x i) (x (i + 1)) := by
  rw [claim_1_3_acyclic_iff_no_cycle, not_iff_not]
  constructor
  · rintro ⟨L, x, hL, hR, hP⟩
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by lia⟩
    refine ⟨m, fun i => x i, fun i => ?_⟩
    split_ifs with hi
    · subst hi
      simpa using hP
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · rw [Fin.coeSucc_eq_succ]
        simpa using hR k (by lia)
      · exact absurd rfl hi
  · rintro ⟨m, x, hx⟩
    refine ⟨m + 1, fun k => x (Fin.ofNat (m + 1) k), by lia, fun i hi => ?_, ?_⟩
    · have hne : (⟨i, by lia⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_last] at this
        lia
      have := hx ⟨i, by lia⟩
      simp only [hne, ↓reduceIte] at this
      have e1 : Fin.ofNat (m + 1) i = ⟨i, by lia⟩ := Fin.ext (Nat.mod_eq_of_lt (by lia))
      have e2 : Fin.ofNat (m + 1) (i + 1) = (⟨i, by lia⟩ : Fin (m + 1)) + 1 := by
        have : (⟨i, by lia⟩ : Fin (m + 1)) = (⟨i, by lia⟩ : Fin m).castSucc := rfl
        rw [this, Fin.coeSucc_eq_succ]
        exact Fin.ext (Nat.mod_eq_of_lt (by lia))
      beta_reduce
      rw [e1, e2]
      exact this
    · have := hx (Fin.last m)
      simp only [↓reduceIte, Fin.last_add_one] at this
      have e1 : Fin.ofNat (m + 1) (m + 1 - 1) = Fin.last m := Fin.ext (Nat.mod_eq_of_lt (by lia))
      have e2 : Fin.ofNat (m + 1) 0 = 0 := rfl
      beta_reduce
      rw [e1, e2]
      exact this

/-! ### Popper's swans (p. 186) -/

/-- The language of swans: two unary symbols, `0` for white and `1` for black. -/
def swanLang : Language := ⟨Fin 2, fun _ => 1, inferInstance, fun _ => Nat.one_pos⟩

/-- "All swans are white" (and none is black). -/
def allWhite : Theory.{u} swanLang where
  mem M := ∀ a : M.carrier, M.rel (0 : Fin 2) (fun _ => a) ∧ ¬ M.rel (1 : Fin 2) (fun _ => a)
  iso_closed M N := by
    rintro ⟨e, he⟩ hM b
    have h0 := he (0 : Fin 2) (fun _ => e.symm b)
    have h1 := he (1 : Fin 2) (fun _ => e.symm b)
    have : e ∘ (fun _ => e.symm b) = fun _ : Fin 1 => b := funext fun _ => e.apply_symm_apply b
    exact ⟨this ▸ h0.1 (hM _).1, fun h => (hM _).2 (h1.2 (this.symm ▸ h))⟩

/-- "There exists a black swan." -/
def someBlack : Theory.{u} swanLang where
  mem M := ∃ a : M.carrier, M.rel (1 : Fin 2) (fun _ => a)
  iso_closed _ _ := fun ⟨e, he⟩ ⟨a, ha⟩ => ⟨e a, (he (1 : Fin 2) (fun _ => a)).1 ha⟩

/-- The universal theory is falsified by the observation of a single black swan (p. 186). -/
theorem claim_13_0_all_white_falsifiable :
    Falsifies (⟨⟨PUnit, inferInstance, fun R _ => R = (1 : Fin 2)⟩, inferInstanceAs (Finite PUnit)⟩
      : Dataset.{u} swanLang) allWhite := by
  rintro ⟨M, hM, f, -, hr⟩
  exact (hM (f PUnit.unit)).2 (hr (1 : Fin 2) (fun _ => PUnit.unit) rfl)

/-- The existential theory cannot be falsified (p. 186): every data set is consistent with it,
and it has no empirical content at all. -/
theorem claim_13_0_some_black_not_falsifiable :
    (∀ D : Dataset.{u} swanLang, Rationalizable someBlack D) ∧
      ∀ M : RelStructure.{u} swanLang, (ec someBlack).mem M := by
  have h : ∀ D : Dataset.{u} swanLang, Rationalizable someBlack D := by
    intro D
    refine ⟨⟨Option D.obs.carrier, ⟨none⟩, fun R v => R = (1 : Fin 2) ∨
      ∃ w, D.obs.rel R w ∧ v = some ∘ w⟩, ⟨none, Or.inl rfl⟩, some, Option.some_injective _, ?_⟩
    exact fun R v hv => Or.inr ⟨v, hv, rfl⟩
  exact ⟨h, fun M D hD => absurd (h D) hD⟩

/-! ### Rational choice and utility maximization -/

/-- The language with a symbol `0` for revealed weak preference and a symbol `1` for revealed
strict preference (p. 188). -/
abbrev prefLang : Language := binLang (Fin 2)

/-- `T_wo`, the theory of rational choice (p. 189): `≽` is a preference relation and `≻` is its
strict part. -/
def weakOrderTheory : Theory.{u} prefLang where
  mem M := IsPreference (M.bin 0) ∧ ∀ a b, M.bin 1 a b ↔ StrictPart (M.bin 0) a b
  iso_closed M N h := by
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    have h' : ∀ R a b, N.bin R a b ↔ M.bin R (e.symm a) (e.symm b) := fun R a b => by
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
    rintro ⟨hp, hs⟩
    refine ⟨⟨fun a b => ?_, fun a b c => ?_⟩, fun a b => ?_⟩
    · rw [h', h']
      exact hp.complete _ _
    · rw [h', h', h']
      exact hp.trans _ _ _
    · unfold StrictPart
      rw [h', h', h']
      exact hs _ _

/-- The axioms (I), (II), (III) of p. 187 axiomatize `T_wo`. -/
theorem claim_13_0_axiomatization (M : RelStructure.{u} prefLang) :
    weakOrderTheory.mem M ↔ (∀ x y, M.bin 0 x y ∨ M.bin 0 y x) ∧
      (∀ x y z, M.bin 0 x y ∧ M.bin 0 y z → M.bin 0 x z) ∧
        ∀ x y, M.bin 1 x y ↔ M.bin 0 x y ∧ ¬ M.bin 0 y x :=
  ⟨fun ⟨hp, hs⟩ => ⟨hp.complete, fun x y z h => hp.trans x y z h.1 h.2, hs⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun x y z h h' => h2 x y z ⟨h, h'⟩⟩, h3⟩⟩

/-- `T_u`, the theory of utility maximization (p. 190). -/
def utilityTheory : Theory.{u} prefLang where
  mem M := weakOrderTheory.mem M ∧ ∃ u : M.carrier → ℝ, Represents u (M.bin 0)
  iso_closed M N h := by
    rintro ⟨hM, u, hu⟩
    refine ⟨weakOrderTheory.iso_closed M N h hM, ?_⟩
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    refine ⟨u ∘ e.symm, fun a b => ?_⟩
    have := (he 0 (e.symm a) (e.symm b)).symm.trans (hu _ _)
    rwa [e.apply_symm_apply, e.apply_symm_apply] at this

/-- The structure of a relation and its strict part. -/
abbrev prefStr (α : Type u) [Nonempty α] (R P : α → α → Prop) : RelStructure.{u} prefLang :=
  binStr α ![R, P]

theorem prefStr_mem {α : Type u} [Nonempty α] {R : α → α → Prop} (hR : IsPreference R) :
    weakOrderTheory.mem (prefStr α R (StrictPart R)) := ⟨hR, fun _ _ => Iff.rfl⟩

/-- `T_u` is strictly more stringent than `T_wo` (p. 190): some preference relations have no
utility representation. -/
theorem claim_13_1_utility_ssubset :
    utilityTheory.{u}.Sub weakOrderTheory ∧
      ∃ M : RelStructure.{u} prefLang, weakOrderTheory.mem M ∧ ¬ utilityTheory.mem M := by
  refine ⟨fun M hM => hM.1, ?_⟩
  obtain ⟨B, hB, -⟩ := theorem_1_4 (X := ULift.{u} (Set ℝ)) (R := fun x y => x = y)
    ⟨fun _ => rfl, fun _ _ _ h h' => h.trans h', fun _ _ hne h => absurd h hne⟩
  refine ⟨prefStr _ B (StrictPart B), prefStr_mem ⟨hB.complete, hB.trans⟩, ?_⟩
  rintro ⟨-, u, hu⟩
  have hu' : Represents u B := hu
  refine Function.cantor_injective (fun s => u ⟨s⟩) fun s t hst => ?_
  have hst' : u ⟨s⟩ = u ⟨t⟩ := hst
  by_contra hne
  exact hB.antisymm ⟨s⟩ ⟨t⟩ (fun h => hne (congrArg ULift.down h))
    ((hu' _ _).2 hst'.ge) ((hu' _ _).2 hst'.le)

/-- Every `T_wo`-rationalizable data set is `T_u`-rationalizable (p. 190). -/
theorem claim_13_1_utility_same_data (D : Dataset.{u} prefLang) :
    Rationalizable utilityTheory D ↔ Rationalizable weakOrderTheory D := by
  refine ⟨fun ⟨M, hM, h⟩ => ⟨M, hM.1, h⟩, ?_⟩
  rintro ⟨M, ⟨hp, hs⟩, h⟩
  obtain ⟨f, hf, hr⟩ := bin_embeds_iff.1 h
  have := D.finite
  have := D.obs.nonempty
  have hB : IsPreference (fun a b => M.bin 0 (f a) (f b)) :=
    ⟨fun _ _ => hp.complete _ _, fun _ _ _ => hp.trans _ _ _⟩
  have hC : Countable D.obs.carrier := Finite.to_countable
  have hu := theorem_1_1_countable hB
  refine ⟨prefStr _ _ (StrictPart fun a b => M.bin 0 (f a) (f b)), ⟨prefStr_mem hB, hu⟩,
    bin_embeds_iff.2 ⟨id, Function.injective_id, ?_⟩⟩
  intro R a b hab
  fin_cases R
  · exact hr 0 a b hab
  · exact (hs _ _).1 (hr 1 a b hab)

/-- `T_u` and `T_wo` have the same empirical content (p. 190). In particular the existence of a
countable order-dense set adds nothing falsifiable to rational choice (p. 186). -/
theorem claim_13_1_utility_same_content : ec utilityTheory.{u} = ec weakOrderTheory :=
  (claim_13_1_same_ec_iff _ _).2 claim_13_1_utility_same_data

/-- Completeness cannot be falsified (p. 188): every data set is consistent with it. -/
def completeTheory : Theory.{u} prefLang where
  mem M := CompleteRel (M.bin 0)
  iso_closed M N h := by
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    intro hc a b
    have := hc (e.symm a) (e.symm b)
    rwa [he, he, e.apply_symm_apply, e.apply_symm_apply] at this

theorem claim_13_0_completeness_not_falsifiable (D : Dataset.{u} prefLang) :
    Rationalizable completeTheory D := by
  have := D.obs.nonempty
  refine ⟨binStr D.obs.carrier fun _ _ _ => True, fun _ _ => Or.inl trivial,
    bin_embeds_iff.2 ⟨id, Function.injective_id, fun _ _ _ _ => trivial⟩⟩

/-- A violation of transitivity falsifies the theory (p. 188): `x ≽ y`, `y ≽ z` and `z ≻ x`. -/
theorem claim_13_0_transitivity_falsifiable (D : Dataset.{u} prefLang) {x y z : D.obs.carrier}
    (h1 : D.obs.bin 0 x y) (h2 : D.obs.bin 0 y z) (h3 : D.obs.bin 1 z x) :
    Falsifies D weakOrderTheory := by
  rintro ⟨M, ⟨hp, hs⟩, h⟩
  obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
  exact ((hs _ _).1 (hr 1 _ _ h3)).2 (hp.trans _ _ _ (hr 0 _ _ h1) (hr 0 _ _ h2))

/-! ### The data sets `D₁` and `D₂` -/

/-- The data set `D₁` (p. 188): `a ≽ b` and `b ≽ c` are observed, no strict comparison is. -/
def dataOne : Dataset.{0} prefLang :=
  ⟨prefStr (Fin 3) (fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) fun _ _ => False,
    inferInstanceAs (Finite (Fin 3))⟩

/-- The data set `D₂` (p. 190): `a ≻ b ≻ c ≻ a` is observed, no weak comparison is. -/
def dataTwo : Dataset.{0} prefLang :=
  ⟨prefStr (Fin 3) (fun _ _ => False) fun x y => y = x + 1, inferInstanceAs (Finite (Fin 3))⟩

/-- The structure of the letters of the English alphabet in lexicographic order (p. 189): the
letter `a` is the best one. -/
def letterStr : RelStructure.{0} prefLang := prefStr (Fin 26) (fun x y => x ≤ y) fun x y => x < y

theorem claim_13_1_letters :
    utilityTheory.mem letterStr ∧ Rationalizes letterStr dataOne := by
  have hp : IsPreference fun x y : Fin 26 => x ≤ y := ⟨le_total, fun _ _ _ => le_trans⟩
  have hu := theorem_1_1_countable hp
  refine ⟨⟨⟨hp, fun a b => ?_⟩, hu⟩,
    bin_embeds_iff.2 ⟨Fin.castLE (by norm_num), Fin.castLE_injective _, fun R a b hab => ?_⟩⟩
  · exact lt_iff_le_not_ge
  · fin_cases R
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Fin.castLE (by decide : 3 ≤ 26) (0 : Fin 3) ≤
          Fin.castLE (by decide : 3 ≤ 26) (1 : Fin 3)
        decide
      · change Fin.castLE (by decide : 3 ≤ 26) (1 : Fin 3) ≤
          Fin.castLE (by decide : 3 ≤ 26) (2 : Fin 3)
        decide
    · exact hab.elim

/-- `T_wo` and `T_u` rationalize `D₁` (pp. 189-190). -/
theorem claim_13_1_data_one :
    Rationalizable weakOrderTheory dataOne ∧ Rationalizable utilityTheory dataOne :=
  ⟨⟨_, claim_13_1_letters.1.1, claim_13_1_letters.2⟩, _, claim_13_1_letters⟩

/-- In the structure of the letters `a` is strictly preferred to `c`, which is not observed in
`D₁` (p. 190). -/
theorem claim_13_1_letters_strict :
    letterStr.bin 1 (0 : Fin 26) (2 : Fin 26) ∧
      ¬ dataOne.obs.bin 0 (0 : Fin 3) (2 : Fin 3) ∧
        ¬ dataOne.obs.bin 1 (0 : Fin 3) (2 : Fin 3) := by
  refine ⟨?_, ?_, fun h => h⟩
  · change (0 : Fin 26) < 2
    decide
  · change ¬ (((0 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) ∨ ((0 : Fin 3) = 1 ∧ (2 : Fin 3) = 2))
    decide

/-- `D₂` falsifies `T_wo` and `T_u` (p. 190). -/
theorem claim_13_1_data_two :
    Falsifies dataTwo weakOrderTheory ∧ Falsifies dataTwo utilityTheory := by
  have h : Falsifies dataTwo weakOrderTheory := by
    rintro ⟨M, ⟨hp, hs⟩, h⟩
    obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
    have h1 := (hs _ _).1 (hr 1 (0 : Fin 3) (1 : Fin 3) rfl)
    have h2 := (hs _ _).1 (hr 1 (1 : Fin 3) (2 : Fin 3) rfl)
    have h3 := (hs _ _).1 (hr 1 (2 : Fin 3) (0 : Fin 3) rfl)
    exact h3.2 (hp.trans _ _ _ h1.1 h2.1)
  exact ⟨h, fun h' => h ((claim_13_1_utility_same_data _).1 h')⟩

/-! ### GARP as an UNCAF axiomatization -/

/-- The axiom `∀ x₀ … ∀ xₘ ¬ ⋀ᵢ (xᵢ Rᵢ xᵢ₊₁)`, indices modulo `m + 1`, where `Rᵢ` is `≻` if `s i`
is true and `≽` otherwise. -/
noncomputable def cycleAxiom (m : ℕ) (s : Fin (m + 1) → Bool) : UncafAxiom prefLang :=
  mkAxiom (V := Fin (m + 1))
    ((List.finRange (m + 1)).map fun i => binAtom (if s i = true then 1 else 0) i (i + 1))
    (by simp [List.finRange_succ])

theorem cycleAxiom_trueIn (m : ℕ) (s : Fin (m + 1) → Bool) (M : RelStructure.{u} prefLang) :
    (cycleAxiom m s).TrueIn M ↔ ¬ ∃ x : Fin (m + 1) → M.carrier,
      ∀ i, if s i = true then M.bin 1 (x i) (x (i + 1)) else M.bin 0 (x i) (x (i + 1)) := by
  unfold cycleAxiom
  rw [mkAxiom_trueIn, not_exists]
  refine forall_congr' fun v => not_congr ?_
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  rw [binAtom_holds]
  split_ifs <;> exact Iff.rfl

/-- GARP for data in which a strict comparison need not be recorded as a weak one: all cycles
with weak and strict links, at least one of them strict, are ruled out. -/
def garpAxioms : Set (UncafAxiom prefLang) :=
  {φ | ∃ (m : ℕ) (s : Fin (m + 1) → Bool), (∃ i, s i = true) ∧ φ = cycleAxiom m s}

/-- Display (13.1) as printed (p. 187): for every length, the cycles in which the closing
comparison is strict and all others are weak. -/
def printedAxioms : Set (UncafAxiom prefLang) :=
  {φ | ∃ m : ℕ, φ = cycleAxiom m fun i => decide (i = Fin.last m)}

theorem garpAxioms_iff (M : RelStructure.{u} prefLang) : (theoryOf garpAxioms).mem M ↔
    AcyclicPair (fun x y => M.bin 0 x y ∨ M.bin 1 x y) (M.bin 1) := by
  rw [acyclic_iff_no_mixed_cycle]
  constructor
  · rintro h ⟨m, s, x, hs, hx⟩
    exact (cycleAxiom_trueIn m s M).1 (h _ ⟨m, s, hs, rfl⟩) ⟨x, hx⟩
  · rintro h φ ⟨m, s, hs, rfl⟩
    exact (cycleAxiom_trueIn m s M).2 fun ⟨x, hx⟩ => h ⟨m, s, x, hs, hx⟩

/-- Display (13.1) expresses acyclicity of the pair `⟨≽, ≻⟩` (p. 187). -/
theorem claim_13_0_display_13_1 (M : RelStructure.{u} prefLang) :
    (theoryOf printedAxioms).mem M ↔ AcyclicPair (M.bin 0) (M.bin 1) := by
  rw [acyclic_iff_no_closing_cycle]
  constructor
  · rintro h ⟨m, x, hx⟩
    refine (cycleAxiom_trueIn m _ M).1 (h _ ⟨m, rfl⟩) ⟨x, fun i => ?_⟩
    simpa using hx i
  · rintro h φ ⟨m, rfl⟩
    exact (cycleAxiom_trueIn m _ M).2 fun ⟨x, hx⟩ => h ⟨m, x, fun i => by simpa using hx i⟩

/-- **GARP is the empirical content of completeness and transitivity** (pp. 188, 192), corrected:
the empirical content of rational choice is axiomatized by the exclusion of all cycles whose
links are weak or strict, with at least one strict link. -/
theorem claim_13_1_garp : ec weakOrderTheory.{u} = theoryOf garpAxioms := by
  refine theory_ext fun M => ?_
  rw [garpAxioms_iff]
  constructor
  · intro hM
    rw [theorem_13_1] at hM
    refine (garpAxioms_iff M).1 fun φ hφ => hM φ fun N hN => ?_
    refine (garpAxioms_iff N).2 ?_ φ hφ
    obtain ⟨hp, hs⟩ := hN
    refine ((theorem_1_5 fun x y h => ((hs x y).1 h).1).1 ⟨_, hp, fun _ _ h => h,
      fun x y h => (hs x y).1 h⟩ : AcyclicPair (N.bin 0) (N.bin 1)).of_extends
      ⟨fun x y h => h.elim id fun h' => ((hs x y).1 h').1, fun _ _ h => h⟩
  · intro h
    obtain ⟨B, hB, he⟩ := (theorem_1_5 fun _ _ h' => Or.inr h').2 h
    have := M.nonempty
    refine mem_ec_of_embeds (N := prefStr M.carrier B (StrictPart B))
      (bin_embeds_iff.2 ⟨id, Function.injective_id, fun R a b hab => ?_⟩) (prefStr_mem hB)
    fin_cases R
    · exact he.1 a b (Or.inl hab)
    · exact he.2 a b hab

/-- The empirical content of rational choice in terms of the revealed pair. -/
theorem claim_13_1_garp_iff (M : RelStructure.{u} prefLang) : (ec weakOrderTheory).mem M ↔
    AcyclicPair (fun x y => M.bin 0 x y ∨ M.bin 1 x y) (M.bin 1) := by
  rw [claim_13_1_garp, garpAxioms_iff]

/-- When every strict comparison is also recorded as a weak one, as for the revealed preference
pairs of the earlier chapters, (13.1) as printed is the empirical content. -/
theorem claim_13_1_garp_order_pair (M : RelStructure.{u} prefLang)
    (h : IsOrderPair (M.bin 0) (M.bin 1)) :
    (ec weakOrderTheory).mem M ↔ (theoryOf printedAxioms).mem M := by
  rw [claim_13_1_garp_iff, claim_13_0_display_13_1]
  have : (fun x y => M.bin 0 x y ∨ M.bin 1 x y) = M.bin 0 := by
    funext x y
    exact propext ⟨fun h' => h'.elim id (h x y), Or.inl⟩
  rw [this]

/-- For general data sets (13.1) as printed (p. 187) is not the empirical content of
completeness and transitivity: `D₂` satisfies it and falsifies the theory. -/
theorem claim_13_0_display_13_1_printed_false :
    (theoryOf printedAxioms).mem dataTwo.obs ∧ Falsifies dataTwo weakOrderTheory ∧
      ec weakOrderTheory.{0} ≠ theoryOf printedAxioms := by
  have h1 : (theoryOf printedAxioms).mem dataTwo.obs := by
    rw [claim_13_0_display_13_1]
    intro x y hxy hyx
    rcases ReflTransGen.cases_head hxy with rfl | ⟨_, h, _⟩
    · have h3 : ∀ z : Fin 3, ¬ z = z + 1 := by decide
      exact h3 x hyx
    · exact h
  refine ⟨h1, claim_13_1_data_two.1, fun h => ?_⟩
  rw [← h] at h1
  exact h1 dataTwo claim_13_1_data_two.1 (Embeds.refl _)

/-- The hypothesis that `≽` is a weak order and `≻` its strict part has no UNCAF axiomatization
(p. 187), and it differs from its empirical content. -/
theorem claim_13_0_not_uncaf :
    ec weakOrderTheory.{u} ≠ weakOrderTheory ∧
      ¬ ∃ Φ : Set (UncafAxiom prefLang), weakOrderTheory.{u} = theoryOf Φ := by
  have h : ec weakOrderTheory.{u} ≠ weakOrderTheory := by
    intro h
    have h1 : (ec weakOrderTheory.{u}).mem (binStr PUnit fun _ _ _ => False) := by
      rw [claim_13_1_garp_iff]
      exact fun _ _ _ h => h
    rw [h] at h1
    exact (h1.1.complete PUnit.unit PUnit.unit).elim id id
  exact ⟨h, fun h' => h ((claim_13_1_eq_ec_iff _).2 h')⟩

/-- The example of an UNCAF axiom on p. 191, "which we might call the weak axiom of revealed
preference": `∀ x ∀ y ¬ (x ≽ y ∧ y ≻ x)`. -/
theorem claim_13_1_warp_axiom : ∃ φ : UncafAxiom prefLang, ∀ M : RelStructure.{u} prefLang,
    φ.TrueIn M ↔ ∀ x y, ¬ (M.bin 0 x y ∧ M.bin 1 y x) := by
  refine ⟨mkAxiom (V := Fin 2) [binAtom 0 0 1, binAtom 1 1 0] (by simp), fun M => ?_⟩
  rw [mkAxiom_trueIn]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    binAtom_holds]
  exact ⟨fun h x y hxy => h ![x, y] hxy, fun h v => h _ _⟩

/-- An UNCAF axiomatization of "all swans are white" up to partial observability (p. 186): its
empirical content is the axiom `∀ x ¬ black(x)`. -/
theorem claim_13_0_all_white_content (M : RelStructure.{u} swanLang) :
    (ec allWhite).mem M ↔ ∀ a : M.carrier, ¬ M.rel (1 : Fin 2) (fun _ => a) := by
  constructor
  · intro hM a ha
    refine hM _ claim_13_0_all_white_falsifiable ⟨fun _ => a, fun _ _ _ => rfl, ?_⟩
    intro R v hR
    have hR' : R = (1 : Fin 2) := hR
    subst hR'
    exact ha
  · intro h
    refine mem_ec_of_embeds (N := ⟨M.carrier, M.nonempty, fun R _ => R = (0 : Fin 2)⟩)
      ⟨id, Function.injective_id, fun R v hv => ?_⟩ fun a =>
        ⟨rfl, fun h' => absurd h' (by decide : ¬ (1 : Fin 2) = 0)⟩
    change R = (0 : Fin 2)
    rcases (by decide : ∀ R : Fin 2, R = 0 ∨ R = 1) R with hR | hR
    · exact hR
    · subst hR
      have h2 : v = fun _ => v (0 : Fin 1) :=
        funext fun i => congrArg v (Subsingleton.elim (α := Fin 1) i 0)
      rw [h2] at hv
      exact absurd hv (h _)

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice theories as theories of relational structures

Chambers and Echenique, *Revealed Preference Theory*, Section 13.3 (pp. 194-195): the languages
`{∈, ∉, c, c̃}` and `{∈, ∉, c, c̃, ⊆, ⊈}`, choice functions as structures, choice theories,
Example 13.4, and the congruence axiom and the weak axiom of revealed preference as UNCAF axioms.

The domain of the structure of a choice function on `X` is the disjoint union of `X` and the
family of budgets. The symbols `∈, ∉, c, c̃` relate an alternative to a budget, and `⊆, ⊈` relate
two budgets; all other pairs are unrelated. A structure has a nonempty domain, so the set of
alternatives is assumed to be nonempty.
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation

universe u

/-- The language `{∈, ∉, c, c̃}` (p. 195), with symbols `0, 1, 2, 3` in this order. -/
abbrev choiceLang : Language := binLang (Fin 4)

/-- The language `{∈, ∉, c, c̃, ⊆, ⊈}` (p. 195), with symbols `0, …, 5` in this order. -/
abbrev choiceLangSub : Language := binLang (Fin 6)

variable {X Y : Type u}

/-- The relations `∈, ∉, c, c̃, ⊆, ⊈` of a choice function. -/
def choiceRelSub (c : ChoiceFunction X) (R : Fin 6) : X ⊕ c.budgets → X ⊕ c.budgets → Prop
  | .inl a, .inr B => ![a ∈ B.1, a ∉ B.1, a ∈ c.choice B.1, a ∉ c.choice B.1, False, False] R
  | .inr B, .inr B' => ![False, False, False, False, B.1 ⊆ B'.1, ¬ B.1 ⊆ B'.1] R
  | _, _ => False

/-- The relations `∈, ∉, c, c̃` of a choice function. -/
def choiceRel (c : ChoiceFunction X) (R : Fin 4) : X ⊕ c.budgets → X ⊕ c.budgets → Prop
  | .inl a, .inr B => ![a ∈ B.1, a ∉ B.1, a ∈ c.choice B.1, a ∉ c.choice B.1] R
  | _, _ => False

/-- The structure of a choice function in the language `{∈, ∉, c, c̃}` (p. 195). -/
abbrev choiceStr [Nonempty X] (c : ChoiceFunction X) : RelStructure.{u} choiceLang :=
  binStr (X ⊕ c.budgets) (choiceRel c)

/-- The structure of a choice function in the language `{∈, ∉, c, c̃, ⊆, ⊈}` (p. 195). -/
abbrev choiceStrSub [Nonempty X] (c : ChoiceFunction X) : RelStructure.{u} choiceLangSub :=
  binStr (X ⊕ c.budgets) (choiceRelSub c)

/-- The choice theory of a class `P` of choice functions (p. 195): the structures isomorphic to
the structure of a member of the class. -/
def choiceTheory (P : ∀ X : Type u, ChoiceFunction X → Prop) : Theory.{u} choiceLang where
  mem M := ∃ (X : Type u) (_ : Nonempty X) (c : ChoiceFunction X),
    P X c ∧ Isomorphic (choiceStr c) M
  iso_closed _ _ h := fun ⟨X, hX, c, hc, hi⟩ => ⟨X, hX, c, hc, hi.trans h⟩

/-- The same in the language with set containment. -/
def choiceTheorySub (P : ∀ X : Type u, ChoiceFunction X → Prop) : Theory.{u} choiceLangSub where
  mem M := ∃ (X : Type u) (_ : Nonempty X) (c : ChoiceFunction X),
    P X c ∧ Isomorphic (choiceStrSub c) M
  iso_closed _ _ h := fun ⟨X, hX, c, hc, hi⟩ => ⟨X, hX, c, hc, hi.trans h⟩

/-- `T_choice`, the theory of all choice functions (p. 195). -/
def allChoice : Theory.{u} choiceLang := choiceTheory fun _ _ => True

/-- `T'_choice`, the theory of all choice functions in the language with containment (p. 195). -/
def allChoiceSub : Theory.{u} choiceLangSub := choiceTheorySub fun _ _ => True

theorem choiceStr_mem_all [Nonempty X] (c : ChoiceFunction X) : allChoice.mem (choiceStr c) :=
  ⟨X, inferInstance, c, trivial, Isomorphic.refl _⟩

theorem choiceStrSub_mem_all [Nonempty X] (c : ChoiceFunction X) :
    allChoiceSub.mem (choiceStrSub c) :=
  ⟨X, inferInstance, c, trivial, Isomorphic.refl _⟩

/-! ### Isomorphic choice functions -/

/-- An isomorphism of the structures of two choice functions comes from a bijection of the
alternatives that carries budgets to budgets and choices to choices. -/
theorem choice_iso [Nonempty X] [Nonempty Y] {c : ChoiceFunction X} {c' : ChoiceFunction Y}
    (h : Isomorphic (choiceStr c) (choiceStr c')) : ∃ e : X ≃ Y,
      ∀ B ∈ c.budgets, ∃ B' ∈ c'.budgets, (∀ a, a ∈ B ↔ e a ∈ B') ∧
        ∀ a, a ∈ c.choice B ↔ e a ∈ c'.choice B' := by
  obtain ⟨η, hη⟩ : ∃ η : X ⊕ c.budgets ≃ Y ⊕ c'.budgets, ∀ R a b,
      choiceRel c R a b ↔ choiceRel c' R (η a) (η b) := bin_isomorphic_iff.1 h
  have key : ∀ (a : X) (B : c.budgets), a ∈ B.1 →
      ∃ b B', η (.inl a) = .inl b ∧ η (.inr B) = .inr B' := by
    intro a B ha
    have h1 : choiceRel c' 0 (η (.inl a)) (η (.inr B)) := (hη 0 (.inl a) (.inr B)).1 ha
    rcases h2 : η (.inl a) with b | b <;> rcases h3 : η (.inr B) with B' | B' <;>
      rw [h2, h3] at h1
    · exact h1.elim
    · exact ⟨b, B', rfl, rfl⟩
    · exact h1.elim
    · exact h1.elim
  have key' : ∀ (b : Y) (B : c'.budgets), b ∈ B.1 → ∃ B', η.symm (.inr B) = .inr B' := by
    intro b B hb
    have h1 : choiceRel c 0 (η.symm (.inl b)) (η.symm (.inr B)) := by
      refine (hη 0 _ _).2 ?_
      rw [η.apply_symm_apply, η.apply_symm_apply]
      exact hb
    rcases h2 : η.symm (.inl b) with a | a <;> rcases h3 : η.symm (.inr B) with B' | B' <;>
      rw [h2, h3] at h1
    · exact h1.elim
    · exact ⟨B', rfl⟩
    · exact h1.elim
    · exact h1.elim
  have hB : ∀ B : c.budgets, ∃ B', η (.inr B) = .inr B' := fun B => by
    obtain ⟨a, ha⟩ := c.budget_nonempty B.1 B.2
    obtain ⟨-, B', -, h⟩ := key a B ha
    exact ⟨B', h⟩
  have hB' : ∀ B : c'.budgets, ∃ B', η.symm (.inr B) = .inr B' := fun B => by
    obtain ⟨a, ha⟩ := c'.budget_nonempty B.1 B.2
    exact key' a B ha
  have ha : ∀ a : X, ∃ b, η (.inl a) = .inl b := by
    intro a
    rcases h2 : η (.inl a) with b | B
    · exact ⟨b, rfl⟩
    · obtain ⟨B', h3⟩ := hB' B
      rw [← h2, η.symm_apply_apply] at h3
      cases h3
  have hb : ∀ b : Y, ∃ a, η.symm (.inl b) = .inl a := by
    intro b
    rcases h2 : η.symm (.inl b) with a | B
    · exact ⟨a, rfl⟩
    · obtain ⟨B', h3⟩ := hB B
      rw [← h2, η.apply_symm_apply] at h3
      cases h3
  choose f hf using ha
  choose g hg using hb
  refine ⟨⟨f, g, fun a => ?_, fun b => ?_⟩, fun B hBc => ?_⟩
  · have : (Sum.inl (g (f a)) : X ⊕ c.budgets) = .inl a := by
      rw [← hg, ← hf, η.symm_apply_apply]
    exact Sum.inl.inj this
  · have : (Sum.inl (f (g b)) : Y ⊕ c'.budgets) = .inl b := by
      rw [← hf, ← hg, η.apply_symm_apply]
    exact Sum.inl.inj this
  · obtain ⟨B', h3⟩ := hB ⟨B, hBc⟩
    refine ⟨B'.1, B'.2, fun a => ?_, fun a => ?_⟩
    · have h4 := hη 0 (.inl a) (.inr ⟨B, hBc⟩)
      rw [hf, h3] at h4
      exact h4
    · have h4 := hη 2 (.inl a) (.inr ⟨B, hBc⟩)
      rw [hf, h3] at h4
      exact h4

/-- An isomorphism in the language with containment is one in the smaller language. -/
theorem choice_iso_of_sub [Nonempty X] [Nonempty Y] {c : ChoiceFunction X}
    {c' : ChoiceFunction Y} (h : Isomorphic (choiceStrSub c) (choiceStrSub c')) :
    Isomorphic (choiceStr c) (choiceStr c') := by
  have red : ∀ {Z : Type u} (d : ChoiceFunction Z) (R : Fin 4) (a b : Z ⊕ d.budgets),
      choiceRel d R a b ↔ choiceRelSub d (Fin.castLE (by decide) R) a b := by
    intro Z d R a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases R <;> exact Iff.rfl
  obtain ⟨η, hη⟩ := bin_isomorphic_iff.1 h
  exact bin_isomorphic_iff.2 ⟨η, fun R a b =>
    ((red c R a b).trans (hη _ a b)).trans (red c' R _ _).symm⟩

/-- Strong rationalization is carried along an isomorphism. -/
theorem stronglyRationalizes_of_iso [Nonempty X] [Nonempty Y] {c : ChoiceFunction X}
    {c' : ChoiceFunction Y} (h : Isomorphic (choiceStr c) (choiceStr c')) : ∃ e : X ≃ Y,
      ∀ R : Y → Y → Prop, c'.StronglyRationalizes R →
        c.StronglyRationalizes fun a b => R (e a) (e b) := by
  obtain ⟨e, he⟩ := choice_iso h
  refine ⟨e, fun R hR B hB => ?_⟩
  obtain ⟨B', hB', h1, h2⟩ := he B hB
  ext a
  rw [h2, hR B' hB']
  refine ⟨fun ⟨h3, h4⟩ => ⟨(h1 a).2 h3, fun b hb => h4 _ ((h1 b).1 hb)⟩,
    fun ⟨h3, h4⟩ => ⟨(h1 a).1 h3, fun b hb => ?_⟩⟩
  have : R (e a) (e (e.symm b)) := h4 (e.symm b) ((h1 _).2 (by rwa [e.apply_symm_apply]))
  rwa [e.apply_symm_apply] at this

/-! ### Choice functions observed on part of the data -/

/-- What is seen of a choice function `c` when only the alternatives in `S` and the budgets in
`𝓑` are observed. -/
def subChoice (c : ChoiceFunction X) (S : Set X) (𝓑 : Set (Set X)) (h𝓑 : 𝓑 ⊆ c.budgets)
    (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B) : ChoiceFunction S where
  budgets := {D | ∃ B ∈ 𝓑, D = {a : S | a.1 ∈ B}}
  choice D := {a | ∃ B ∈ 𝓑, D = {a : S | a.1 ∈ B} ∧ a.1 ∈ c.choice B}
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨a, haS, ha⟩ := hne B hB
    exact ⟨⟨a, haS⟩, c.choice_subset B (h𝓑 hB) ha⟩
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨a, haS, ha⟩ := hne B hB
    exact ⟨⟨a, haS⟩, B, hB, rfl, ha⟩
  choice_subset := by
    rintro _ - a ⟨B, hB, rfl, ha⟩
    exact c.choice_subset B (h𝓑 hB) ha

theorem subChoice_choice (c : ChoiceFunction X) {S : Set X} {𝓑 : Set (Set X)}
    (h𝓑 : 𝓑 ⊆ c.budgets) (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B)
    (hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B') {B : Set X} (hB : B ∈ 𝓑)
    (a : S) : a ∈ (subChoice c S 𝓑 h𝓑 hne).choice {a : S | a.1 ∈ B} ↔ a.1 ∈ c.choice B := by
  refine ⟨fun ⟨B', hB', h1, h2⟩ => ?_, fun h => ⟨B, hB, rfl, h⟩⟩
  have : B = B' := hinj B hB B' hB' fun b hb => by
    have := congrArg (fun D => (⟨b, hb⟩ : S) ∈ D) h1
    exact Iff.of_eq this
  rwa [this]

/-- If the observed alternatives distinguish the observed budgets, then what is seen of `c` is
contained in the structure of `c`. -/
theorem subChoice_embeds (c : ChoiceFunction X) {S : Set X} [Nonempty X] [Nonempty S]
    {𝓑 : Set (Set X)} (h𝓑 : 𝓑 ⊆ c.budgets) (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B)
    (hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B') :
    Embeds (choiceStr (subChoice c S 𝓑 h𝓑 hne)) (choiceStr c) ∧
      ((∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B → a ∈ B') → B ⊆ B') →
        Embeds (choiceStrSub (subChoice c S 𝓑 h𝓑 hne)) (choiceStrSub c)) := by
  have hg : ∀ D : (subChoice c S 𝓑 h𝓑 hne).budgets, ∃ B ∈ 𝓑, D.1 = {a : S | a.1 ∈ B} :=
    fun D => D.2
  choose g hg𝓑 hgD using hg
  let f : S ⊕ (subChoice c S 𝓑 h𝓑 hne).budgets → X ⊕ c.budgets :=
    Sum.map Subtype.val fun D => ⟨g D, h𝓑 (hg𝓑 D)⟩
  have hf : Function.Injective f := by
    refine Subtype.val_injective.sumMap fun D D' h => ?_
    have h' : g D = g D' := congrArg Subtype.val h
    exact Subtype.ext (by rw [hgD D, hgD D', h'])
  have h0 : ∀ (a : S) (D : (subChoice c S 𝓑 h𝓑 hne).budgets), a ∈ D.1 ↔ a.1 ∈ g D := by
    intro a D
    nth_rw 1 [hgD D]
    exact Iff.rfl
  have h2 : ∀ (a : S) (D : (subChoice c S 𝓑 h𝓑 hne).budgets),
      a ∈ (subChoice c S 𝓑 h𝓑 hne).choice D.1 ↔ a.1 ∈ c.choice (g D) := by
    intro a D
    nth_rw 1 [hgD D]
    exact subChoice_choice c h𝓑 hne hinj (hg𝓑 D) a
  constructor
  · refine bin_embeds_iff.2 ⟨f, hf, fun R a b hab => ?_⟩
    rcases a with a | a <;> rcases b with D | D <;> try exact hab.elim
    fin_cases R
    · exact (h0 a D).1 hab
    · exact fun h => hab ((h0 a D).2 h)
    · exact (h2 a D).1 hab
    · exact fun h => hab ((h2 a D).2 h)
  · intro hsub
    refine bin_embeds_iff.2 ⟨f, hf, fun R a b hab => ?_⟩
    rcases a with a | D <;> rcases b with D' | D' <;> try exact hab.elim
    · fin_cases R
      · exact (h0 a D').1 hab
      · exact fun h => hab ((h0 a D').2 h)
      · exact (h2 a D').1 hab
      · exact fun h => hab ((h2 a D').2 h)
      · exact hab.elim
      · exact hab.elim
    · fin_cases R
      · exact hab.elim
      · exact hab.elim
      · exact hab.elim
      · exact hab.elim
      · exact hsub _ (hg𝓑 D) _ (hg𝓑 D') fun a haS ha =>
          (h0 ⟨a, haS⟩ D').1 (hab ((h0 ⟨a, haS⟩ D).2 ha))
      · exact fun h => hab fun a ha => (h0 a D').2 (h ((h0 a D).1 ha))

/-! ### Congruence and the weak axiom are UNCAF axioms -/

/-- The formula `x ≽ y` or `x ≻ y` of the revealed preference pair, seen at the budget `E`:
`x ∈ E ∧ y ∈ E ∧ c(x, E)`, with `c̃(y, E)` added in the strict case. -/
def revealedAtoms {V : Type} (strict : Bool) (x y E : V) : List (Atom choiceLang V) :=
  binAtom 0 x E :: binAtom 0 y E :: binAtom 2 x E ::
    (if strict = true then [binAtom 3 y E] else [])

/-- The congruence axiom for cycles of length `m + 1` whose links are weak or strict (p. 191).
The variables `(i, 0)` are the alternatives and `(i, 1)` the budgets. -/
noncomputable def congruenceAxiom (m : ℕ) (s : Fin (m + 1) → Bool) : UncafAxiom choiceLang :=
  mkAxiom (V := Fin (m + 1) × Fin 2)
    ((List.finRange (m + 1)).flatMap fun i => revealedAtoms (s i) (i, 0) (i + 1, 0) (i, 1))
    (by simp [List.finRange_succ, revealedAtoms])

/-- The revealed preference relations of a structure. -/
def strRevealed (M : RelStructure.{u} choiceLang) (x y : M.carrier) : Prop :=
  ∃ E, M.bin 0 x E ∧ M.bin 0 y E ∧ M.bin 2 x E

/-- The strict revealed preference relation of a structure. -/
def strStrictlyRevealed (M : RelStructure.{u} choiceLang) (x y : M.carrier) : Prop :=
  ∃ E, M.bin 0 x E ∧ M.bin 0 y E ∧ M.bin 2 x E ∧ M.bin 3 y E

theorem revealedAtoms_holds (M : RelStructure.{u} choiceLang) {V : Type} (v : V → M.carrier)
    (b : Bool) (x y E : V) : (∀ a ∈ revealedAtoms b x y E, atomHolds M v a) ↔
      M.bin 0 (v x) (v E) ∧ M.bin 0 (v y) (v E) ∧ M.bin 2 (v x) (v E) ∧
        (b = true → M.bin 3 (v y) (v E)) := by
  unfold revealedAtoms
  cases b <;> simp [binAtom_holds]

theorem congruenceAxiom_trueIn (m : ℕ) (s : Fin (m + 1) → Bool)
    (M : RelStructure.{u} choiceLang) : (congruenceAxiom m s).TrueIn M ↔
      ¬ ∃ x : Fin (m + 1) → M.carrier, ∀ i, if s i = true then
        strStrictlyRevealed M (x i) (x (i + 1)) else strRevealed M (x i) (x (i + 1)) := by
  unfold congruenceAxiom
  rw [mkAxiom_trueIn, not_exists]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
  have hcomm : ∀ v : Fin (m + 1) × Fin 2 → M.carrier,
      (∀ a i, a ∈ revealedAtoms (s i) (i, (0 : Fin 2)) (i + 1, 0) (i, 1) → atomHolds M v a) ↔
        ∀ i, M.bin 0 (v (i, 0)) (v (i, 1)) ∧ M.bin 0 (v (i + 1, 0)) (v (i, 1)) ∧
          M.bin 2 (v (i, 0)) (v (i, 1)) ∧ (s i = true → M.bin 3 (v (i + 1, 0)) (v (i, 1))) :=
    fun v => ⟨fun h i => (revealedAtoms_holds M v _ _ _ _).1 fun a ha => h a i ha,
      fun h a i ha => (revealedAtoms_holds M v _ _ _ _).2 (h i) a ha⟩
  constructor
  · intro h x hx
    have hE : ∀ i, ∃ E, M.bin 0 (x i) E ∧ M.bin 0 (x (i + 1)) E ∧ M.bin 2 (x i) E ∧
        (s i = true → M.bin 3 (x (i + 1)) E) := by
      intro i
      have := hx i
      split_ifs at this with hi
      · obtain ⟨E, h1, h2, h3, h4⟩ := this
        exact ⟨E, h1, h2, h3, fun _ => h4⟩
      · obtain ⟨E, h1, h2, h3⟩ := this
        exact ⟨E, h1, h2, h3, fun h => absurd h hi⟩
    choose E hE using hE
    exact h (fun p => if p.2 = 0 then x p.1 else E p.1) ((hcomm _).2 fun i => by simpa using hE i)
  · intro h v hv
    refine h (fun i => v (i, 0)) fun i => ?_
    obtain ⟨h1, h2, h3, h4⟩ := (hcomm v).1 hv i
    split_ifs with hi
    · exact ⟨_, h1, h2, h3, h4 hi⟩
    · exact ⟨_, h1, h2, h3⟩

/-- The list of the congruence axioms. -/
def congruenceAxioms : Set (UncafAxiom choiceLang) :=
  {φ | ∃ (m : ℕ) (s : Fin (m + 1) → Bool), (∃ i, s i = true) ∧ φ = congruenceAxiom m s}

theorem choiceStr_member [Nonempty X] {c : ChoiceFunction X} {x E : X ⊕ c.budgets}
    (h : choiceRel c 0 x E) : ∃ a B, x = .inl a ∧ E = .inr B ∧ a ∈ B.1 := by
  rcases x with a | a <;> rcases E with B | B <;> try exact h.elim
  exact ⟨a, B, rfl, rfl, h⟩

/-- The relations of the structure of a choice function are its revealed preference pair. -/
theorem choiceStr_revealed [Nonempty X] (c : ChoiceFunction X) (x y : X ⊕ c.budgets) :
    (strRevealed (choiceStr c) x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ c.Revealed a b) ∧
      (strStrictlyRevealed (choiceStr c) x y ↔
        ∃ a b, x = .inl a ∧ y = .inl b ∧ c.StrictlyRevealed a b) := by
  constructor
  · constructor
    · rintro ⟨E, h1, h2, h3⟩
      obtain ⟨a, B, rfl, rfl, ha⟩ := choiceStr_member h1
      obtain ⟨b, B', rfl, hB, hb⟩ := choiceStr_member h2
      cases hB
      exact ⟨a, b, rfl, rfl, B.1, B.2, ha, hb, h3⟩
    · rintro ⟨a, b, rfl, rfl, B, hB, h1, h2, h3⟩
      exact ⟨.inr ⟨B, hB⟩, h1, h2, h3⟩
  · constructor
    · rintro ⟨E, h1, h2, h3, h4⟩
      obtain ⟨a, B, rfl, rfl, ha⟩ := choiceStr_member h1
      obtain ⟨b, B', rfl, hB, hb⟩ := choiceStr_member h2
      cases hB
      exact ⟨a, b, rfl, rfl, B.1, B.2, ha, hb, h3, h4⟩
    · rintro ⟨a, b, rfl, rfl, B, hB, h1, h2, h3, h4⟩
      exact ⟨.inr ⟨B, hB⟩, h1, h2, h3, h4⟩

/-- **Congruence is UNCAF** (p. 191): a choice function is congruent iff all congruence axioms
are true in its structure. -/
theorem claim_13_1_congruence_uncaf [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf congruenceAxioms).mem (choiceStr c) ↔ c.Congruent := by
  have h0 : c.Congruent ↔
      AcyclicPair (fun x y => c.Revealed x y ∨ c.StrictlyRevealed x y) c.StrictlyRevealed := by
    have : (fun x y => c.Revealed x y ∨ c.StrictlyRevealed x y) = c.Revealed := by
      funext x y
      exact propext ⟨fun h => h.elim id (c.revealed_isOrderPair x y), Or.inl⟩
    rw [this]
    exact Iff.rfl
  rw [h0, acyclic_iff_no_mixed_cycle]
  constructor
  · rintro h ⟨m, s, x, hs, hx⟩
    refine (congruenceAxiom_trueIn m s _).1 (h _ ⟨m, s, hs, rfl⟩) ⟨fun i => .inl (x i), fun i => ?_⟩
    have := hx i
    split_ifs at this ⊢
    · exact (choiceStr_revealed c _ _).2.2 ⟨_, _, rfl, rfl, this⟩
    · exact (choiceStr_revealed c _ _).1.2 ⟨_, _, rfl, rfl, this⟩
  · rintro h φ ⟨m, s, hs, rfl⟩
    refine (congruenceAxiom_trueIn m s _).2 fun ⟨x, hx⟩ => ?_
    have hy : ∀ i, ∃ a, x i = .inl a := by
      intro i
      have := hx i
      split_ifs at this
      · obtain ⟨a, _, ha, _⟩ := (choiceStr_revealed c _ _).2.1 this
        exact ⟨a, ha⟩
      · obtain ⟨a, _, ha, _⟩ := (choiceStr_revealed c _ _).1.1 this
        exact ⟨a, ha⟩
    choose y hy using hy
    refine h ⟨m, s, y, hs, fun i => ?_⟩
    have := hx i
    split_ifs at this ⊢
    · obtain ⟨a, b, ha, hb, hab⟩ := (choiceStr_revealed c _ _).2.1 this
      rw [hy] at ha hb
      cases ha
      cases hb
      exact hab
    · obtain ⟨a, b, ha, hb, hab⟩ := (choiceStr_revealed c _ _).1.1 this
      rw [hy] at ha hb
      cases ha
      cases hb
      exact hab

/-- A choice theory singled out by UNCAF axioms among all choice functions: membership of the
structure of a choice function, and equality with the relative empirical content. -/
theorem choiceTheory_of_axioms {P : ∀ X : Type u, ChoiceFunction X → Prop}
    {Φ : Set (UncafAxiom choiceLang)}
    (h : ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      (theoryOf Φ).mem (choiceStr c) ↔ P X c) :
    choiceTheory P = (theoryOf Φ).inter allChoice ∧
      (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
        (choiceTheory P).mem (choiceStr c) ↔ P X c) ∧
        (ec (choiceTheory P)).inter allChoice = choiceTheory P := by
  have h1 : choiceTheory P = (theoryOf Φ).inter allChoice := by
    refine theory_ext fun M => ⟨?_, ?_⟩
    · rintro ⟨X, hX, c, hc, hi⟩
      exact ⟨(theoryOf Φ).iso_closed _ _ hi ((h X c).2 hc), X, hX, c, trivial, hi⟩
    · rintro ⟨hM, X, hX, c, -, hi⟩
      exact ⟨X, hX, c, (h X c).1 ((theoryOf Φ).iso_closed _ _ hi.symm hM), hi⟩
  refine ⟨h1, fun X _ c => ?_, ?_⟩
  · rw [h1]
    exact ⟨fun hM => (h X c).1 hM.1, fun hc => ⟨(h X c).2 hc, choiceStr_mem_all c⟩⟩
  · have hsub : (choiceTheory P).Sub allChoice := fun M ⟨X, hX, c, _, hi⟩ => ⟨X, hX, c, trivial, hi⟩
    rw [← claim_13_1_display_13_2]
    exact (claim_13_1_relative_iff _ _ hsub).2 ⟨Φ, h1⟩

/-- The theory of choice functions strongly rationalized by a preference relation. -/
def preferenceChoice : Theory.{u} choiceLang :=
  choiceTheory fun _ c => ∃ R, IsPreference R ∧ c.StronglyRationalizes R

/-- The congruence axiom characterizes the empirical content of maximizing a preference relation
(p. 194), and this theory makes no non-falsifiable claims relative to the theory of choice. -/
theorem claim_13_3_congruence :
    preferenceChoice.{u} = (theoryOf congruenceAxioms).inter allChoice ∧
      (ec preferenceChoice.{u}).inter allChoice = preferenceChoice := by
  have := choiceTheory_of_axioms (Φ := congruenceAxioms)
    (P := fun (X : Type u) (c : ChoiceFunction X) => ∃ R, IsPreference R ∧ c.StronglyRationalizes R)
    fun X _ c => (claim_13_1_congruence_uncaf c).trans (theorem_2_6 c).symm
  exact ⟨this.1, this.2.2⟩

/-- The weak axiom of revealed preference in the language `{∈, ∉, c, c̃}`:
`∀ x y E F ¬ (x ∈ E ∧ y ∈ E ∧ c(x, E) ∧ y ∈ F ∧ x ∈ F ∧ c(y, F) ∧ c̃(x, F))`. -/
noncomputable def warpAxiom : UncafAxiom choiceLang :=
  mkAxiom (V := Fin 4) (revealedAtoms false 0 1 2 ++ revealedAtoms true 1 0 3)
    (by simp [revealedAtoms])

theorem warpAxiom_trueIn (M : RelStructure.{u} choiceLang) : warpAxiom.TrueIn M ↔
    ∀ x y, strRevealed M x y → ¬ strStrictlyRevealed M y x := by
  unfold warpAxiom
  rw [mkAxiom_trueIn]
  simp only [List.mem_append, or_imp, forall_and, revealedAtoms_holds]
  constructor
  · rintro h x y ⟨E, h1, h2, h3⟩ ⟨F, h4, h5, h6, h7⟩
    exact h ![x, y, E, F] ⟨⟨h1, h2, h3, by simp⟩, h4, h5, h6, fun _ => h7⟩
  · rintro h v ⟨⟨h1, h2, h3, -⟩, h4, h5, h6, h7⟩
    exact h _ _ ⟨_, h1, h2, h3⟩ ⟨_, h4, h5, h6, h7 trivial⟩

/-- **The weak axiom is an UNCAF axiom** (p. 196). -/
theorem claim_13_3_warp_uncaf [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf {warpAxiom}).mem (choiceStr c) ↔ c.WeakAxiom := by
  change (∀ φ ∈ ({warpAxiom} : Set (UncafAxiom choiceLang)), φ.TrueIn (choiceStr c)) ↔ _
  rw [Set.forall_mem_singleton, warpAxiom_trueIn]
  constructor
  · exact fun h x y h1 h2 => h _ _ ((choiceStr_revealed c _ _).1.2 ⟨x, y, rfl, rfl, h1⟩)
      ((choiceStr_revealed c _ _).2.2 ⟨y, x, rfl, rfl, h2⟩)
  · intro h x y h1 h2
    obtain ⟨a, b, rfl, rfl, hab⟩ := (choiceStr_revealed c _ _).1.1 h1
    obtain ⟨b', a', hb, ha, hba⟩ := (choiceStr_revealed c _ _).2.1 h2
    cases ha
    cases hb
    exact h _ _ hab hba

/-! ### Example 13.4 -/

/-- The observations of Example 13.4 (p. 194). The objects `0, 1, 2` are the alternatives
`x, y, z`; the objects `3, 4, 5` are the budgets `A, B, D`. -/
def exampleRel (R : Fin 4) (a b : Fin 6) : Prop :=
  ![(a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨ (a = 0 ∧ b = 5) ∨
      (a = 2 ∧ b = 5), False, (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5),
    a = 0 ∧ b = 5] R

/-- The data set of Example 13.4. -/
def exampleData : Dataset.{0} choiceLang :=
  ⟨binStr (Fin 6) exampleRel, inferInstanceAs (Finite (Fin 6))⟩

/-- **Example 13.4** (Chambers-Echenique, p. 194): `x, y` are feasible in `A`, `y, z` in `B` and
`x, z` in `D`; `x` is chosen from `A`, `y` from `B`, `z` from `D`, and `x` is not chosen from
`D`. These data refute the maximization of a preference relation. -/
theorem example_13_4 : Falsifies exampleData preferenceChoice := by
  rintro ⟨M, hM, h⟩
  rw [claim_13_3_congruence.1] at hM
  obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
  have hr' : ∀ (R : Fin 4) (a b : Fin 6), exampleRel R a b → M.bin R (f a) (f b) := hr
  have h1 := (congruenceAxiom_trueIn 2 ![false, false, true] M).1 (hM.1 _ ⟨2, _, ⟨2, rfl⟩, rfl⟩)
  refine h1 ⟨![f (0 : Fin 6), f (1 : Fin 6), f (2 : Fin 6)], fun i => ?_⟩
  fin_cases i
  · exact ⟨f (3 : Fin 6), hr' 0 0 3 (by simp [exampleRel]),
      hr' 0 1 3 (by simp [exampleRel]),
      hr' 2 0 3 (by simp [exampleRel])⟩
  · exact ⟨f (4 : Fin 6), hr' 0 1 4 (by simp [exampleRel]),
      hr' 0 2 4 (by simp [exampleRel]),
      hr' 2 1 4 (by simp [exampleRel])⟩
  · exact ⟨f (5 : Fin 6), hr' 0 2 5 (by simp [exampleRel]),
      hr' 0 0 5 (by simp [exampleRel]),
      hr' 2 2 5 (by simp [exampleRel]),
      hr' 3 0 5 (by simp [exampleRel])⟩

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theories of choice without non-falsifiable claims

Chambers and Echenique, *Revealed Preference Theory*, Section 13.3 (pp. 195-196): Theorem 13.5,
Corollary 13.6 and Proposition 13.7.

The definition of a rich theory on p. 195 lets the new alternative belong to no budget at all.
With that definition Theorem 13.5 is false (`theorem_13_5_printed_false`). The proof uses that the
new alternative can be added to one chosen budget and to no other; with this definition (`Rich`)
the theorem holds (`theorem_13_5`, `theorem_13_5_greatest`). In Proposition 13.7 the right-hand
side must be `T_R` instead of `ec(T_R)`.
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation

universe u

variable {X : Type u}

/-! ### Adding an alternative that is never chosen -/

/-- The budget `B` after a new alternative `none` has been added to the budget `E` only. -/
def extendBudget (E B : Set X) : Set (Option X) :=
  {a | (∃ x ∈ B, a = some x) ∨ (a = none ∧ B = E)}

theorem some_mem_extendBudget {E B : Set X} {x : X} : some x ∈ extendBudget E B ↔ x ∈ B := by
  simp [extendBudget]

theorem none_mem_extendBudget {E B : Set X} : none ∈ extendBudget E B ↔ B = E := by
  simp [extendBudget]

theorem extendBudget_injective {E B B' : Set X} (h : extendBudget E B = extendBudget E B') :
    B = B' := by
  ext x
  rw [← some_mem_extendBudget (E := E), h, some_mem_extendBudget]

/-- The choice function `c*` of the proof of Theorem 13.5 (p. 195): a new alternative is added to
the budget `E` and to no other budget, and it is never chosen. -/
def addAt (c : ChoiceFunction X) (E : Set X) : ChoiceFunction (Option X) where
  budgets := {D | ∃ B ∈ c.budgets, D = extendBudget E B}
  choice D := {a | ∃ B ∈ c.budgets, D = extendBudget E B ∧ ∃ x ∈ c.choice B, a = some x}
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := c.budget_nonempty B hB
    exact ⟨some x, some_mem_extendBudget.2 hx⟩
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := c.choice_nonempty B hB
    exact ⟨some x, B, hB, rfl, x, hx, rfl⟩
  choice_subset := by
    rintro _ - _ ⟨B, hB, rfl, x, hx, rfl⟩
    exact some_mem_extendBudget.2 (c.choice_subset B hB hx)

theorem addAt_choice (c : ChoiceFunction X) (E : Set X) {B : Set X} (hB : B ∈ c.budgets)
    (a : Option X) :
    a ∈ (addAt c E).choice (extendBudget E B) ↔ ∃ x ∈ c.choice B, a = some x := by
  refine ⟨fun ⟨B', _, h, hx⟩ => ?_, fun h => ⟨B, hB, rfl, h⟩⟩
  rwa [extendBudget_injective h]

/-- A theory of choice is **rich** (corrected definition, p. 195): to any budget of any of its
choice functions, and to that budget only, one can add a new alternative that is never chosen. -/
def Rich (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) →
    ∀ E ∈ c.budgets, T.mem (choiceStr (addAt c E))

/-- The definition of rich as printed (p. 195): there are a new alternative and a choice function
`c'` in the theory on the enlarged set with `Σ = {E ∩ X : E ∈ Σ'}` and `c'(E) = c(E ∩ X)`. -/
def PrintedRich (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) →
    ∃ c' : ChoiceFunction (Option X), T.mem (choiceStr c') ∧
      c.budgets = {E | ∃ E' ∈ c'.budgets, E = some ⁻¹' E'} ∧
        ∀ E' ∈ c'.budgets, c'.choice E' = some '' c.choice (some ⁻¹' E')

/-- A theory of choice satisfies condition alpha if all its choice functions do (p. 195). -/
def SatisfiesAlpha (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) → c.ConditionAlpha

/-- For choice functions with a budget the corrected condition implies the printed one. -/
theorem claim_13_3_rich_printed {T : Theory.{u} choiceLang} (hT : Rich T) [Nonempty X]
    (c : ChoiceFunction X) (hc : T.mem (choiceStr c)) (hne : c.budgets.Nonempty) :
    ∃ c' : ChoiceFunction (Option X), T.mem (choiceStr c') ∧
      c.budgets = {E | ∃ E' ∈ c'.budgets, E = some ⁻¹' E'} ∧
        ∀ E' ∈ c'.budgets, c'.choice E' = some '' c.choice (some ⁻¹' E') := by
  obtain ⟨E, hE⟩ := hne
  have hpre : ∀ B : Set X, some ⁻¹' extendBudget E B = B := fun B => by
    ext x
    exact some_mem_extendBudget
  refine ⟨addAt c E, hT X c hc E hE, ?_, ?_⟩
  · ext B
    constructor
    · exact fun hB => ⟨_, ⟨B, hB, rfl⟩, (hpre B).symm⟩
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      rwa [hpre]
  · rintro _ ⟨B, hB, rfl⟩
    rw [hpre]
    ext a
    rw [addAt_choice c E hB]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-! ### Theorem 13.5 -/

/-- **Theorem 13.5** (Chambers-Echenique, p. 195), first part, with the corrected definition of
rich: if `T` is rich, satisfies condition alpha and makes no non-falsifiable claims relative to
the theory of choice, then all its choice functions satisfy the weak axiom. -/
theorem theorem_13_5 {T : Theory.{u} choiceLang} (hr : Rich T) (ha : SatisfiesAlpha T)
    (he : (ec T).inter allChoice = T) [Nonempty X] (c : ChoiceFunction X)
    (hc : T.mem (choiceStr c)) : c.WeakAxiom := by
  rintro x y ⟨E, hE, hxE, hyE, hxc⟩ ⟨F, hF, hyF, hxF, hyc, hxn⟩
  have hEF : F ≠ E := by
    rintro rfl
    exact hxn hxc
  let c' := addAt c E
  let S : Set (Option X) := {a | a = some x ∨ a = some y ∨ a = none}
  let 𝓑 : Set (Set (Option X)) := {D | D = extendBudget E E ∨ D = extendBudget E F}
  have h𝓑 : 𝓑 ⊆ c'.budgets := by
    rintro _ (rfl | rfl)
    · exact ⟨E, hE, rfl⟩
    · exact ⟨F, hF, rfl⟩
  have hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c'.choice B := by
    rintro _ (rfl | rfl)
    · exact ⟨some x, Or.inl rfl, (addAt_choice c E hE _).2 ⟨x, hxc, rfl⟩⟩
    · exact ⟨some y, Or.inr (Or.inl rfl), (addAt_choice c E hF _).2 ⟨y, hyc, rfl⟩⟩
  have hnE : (none : Option X) ∈ extendBudget E E := none_mem_extendBudget.2 rfl
  have hnF : (none : Option X) ∉ extendBudget E F := fun h => hEF (none_mem_extendBudget.1 h)
  have hnS : (none : Option X) ∈ S := Or.inr (Or.inr rfl)
  have hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B' := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    · rfl
    · exact absurd ((h none hnS).1 hnE) hnF
    · exact absurd ((h none hnS).2 hnE) hnF
    · rfl
  have : Nonempty S := ⟨⟨none, hnS⟩⟩
  have hmem : T.mem (choiceStr (subChoice c' S 𝓑 h𝓑 hne)) := by
    rw [← he]
    exact ⟨mem_ec_of_embeds (subChoice_embeds c' h𝓑 hne hinj).1 (hr X c hc E hE),
      choiceStr_mem_all _⟩
  have hE𝓑 : extendBudget E E ∈ 𝓑 := Or.inl rfl
  have hF𝓑 : extendBudget E F ∈ 𝓑 := Or.inr rfl
  have h1 := ha _ _ hmem {a : S | a.1 ∈ extendBudget E F} ⟨_, hF𝓑, rfl⟩
    {a : S | a.1 ∈ extendBudget E E} ⟨_, hE𝓑, rfl⟩ ?_
      (show (⟨some x, Or.inl rfl⟩ : S) ∈ _ from
        ⟨(subChoice_choice c' h𝓑 hne hinj hE𝓑 _).2 ((addAt_choice c E hE _).2 ⟨x, hxc, rfl⟩),
          some_mem_extendBudget.2 hxF⟩)
  · obtain ⟨x', hx', h2⟩ :=
      (addAt_choice c E hF _).1 ((subChoice_choice c' h𝓑 hne hinj hF𝓑 _).1 h1)
    cases h2
    exact hxn hx'
  · rintro ⟨a, rfl | rfl | rfl⟩ h
    · exact some_mem_extendBudget.2 hxE
    · exact some_mem_extendBudget.2 hyE
    · exact hnE

/-- The theory of the choice functions that satisfy the weak axiom of revealed preference. -/
def warpTheory : Theory.{u} choiceLang := choiceTheory fun _ c => c.WeakAxiom

theorem warpTheory_facts : warpTheory.{u} = (theoryOf {warpAxiom}).inter allChoice ∧
    (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      warpTheory.mem (choiceStr c) ↔ c.WeakAxiom) ∧
      (ec warpTheory.{u}).inter allChoice = warpTheory :=
  choiceTheory_of_axioms (P := fun X (c : ChoiceFunction X) => c.WeakAxiom)
    fun _ _ c => claim_13_3_warp_uncaf c

theorem warpTheory_rich : Rich warpTheory.{u} := by
  intro X _ c hc E hE
  rw [warpTheory_facts.2.1] at hc ⊢
  rintro a b ⟨_, ⟨B, hB, rfl⟩, h1, h2, h3⟩ ⟨_, ⟨B', hB', rfl⟩, h4, h5, h6, h7⟩
  obtain ⟨x, hx, rfl⟩ := (addAt_choice c E hB _).1 h3
  obtain ⟨y, hy, rfl⟩ := (addAt_choice c E hB' _).1 h6
  exact hc x y ⟨B, hB, some_mem_extendBudget.1 h1, some_mem_extendBudget.1 h2, hx⟩
    ⟨B', hB', some_mem_extendBudget.1 h4, some_mem_extendBudget.1 h5, hy,
      fun h => h7 ((addAt_choice c E hB' _).2 ⟨x, h, rfl⟩)⟩

/-- **Theorem 13.5** (Chambers-Echenique, p. 195), second part, with the corrected definition of
rich: the class of choice functions satisfying the weak axiom is the greatest theory that is
rich, satisfies condition alpha and makes no non-falsifiable claims relative to choice theory. -/
theorem theorem_13_5_greatest :
    (Rich warpTheory.{u} ∧ SatisfiesAlpha warpTheory.{u} ∧
      (ec warpTheory.{u}).inter allChoice = warpTheory) ∧
      ∀ T : Theory.{u} choiceLang, Rich T → SatisfiesAlpha T → (ec T).inter allChoice = T →
        T.Sub warpTheory := by
  refine ⟨⟨warpTheory_rich, fun X _ c hc => ?_, warpTheory_facts.2.2⟩, fun T hr ha he M hM => ?_⟩
  · exact (theorem_2_10_necessity ((warpTheory_facts.2.1 X c).1 hc)).1
  · have hM' := hM
    rw [← he] at hM'
    obtain ⟨-, X, hX, c, -, hi⟩ := hM'
    exact ⟨X, hX, c, theorem_13_5 hr ha he c (T.iso_closed _ _ hi.symm hM), hi⟩

/-! ### The printed definition of rich -/

/-- A violation of the weak axiom at the budgets `B'` and `B` in which `B'` has an element
outside `B`; the axiom rules this out. -/
noncomputable def nestedAxiom : UncafAxiom choiceLang :=
  mkAxiom (V := Fin 5) ((revealedAtoms false 0 1 2 ++ revealedAtoms true 1 0 3) ++
    [binAtom 0 4 2, binAtom 1 4 3]) (by simp)

/-- The property expressed by `nestedAxiom`: the weak axiom may fail only at nested budgets. -/
def NestedWeakAxiom (c : ChoiceFunction X) : Prop :=
  ∀ B' ∈ c.budgets, ∀ B ∈ c.budgets, ∀ x ∈ B, ∀ y ∈ B', x ∈ c.choice B' → y ∈ c.choice B →
    x ∉ c.choice B → B' ⊆ B

theorem nestedAxiom_iff [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf {nestedAxiom}).mem (choiceStr c) ↔ NestedWeakAxiom c := by
  change (∀ φ ∈ ({nestedAxiom} : Set (UncafAxiom choiceLang)), φ.TrueIn (choiceStr c)) ↔ _
  rw [Set.forall_mem_singleton]
  unfold nestedAxiom
  rw [mkAxiom_trueIn]
  simp only [List.mem_append, or_imp, forall_and, revealedAtoms_holds, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, binAtom_holds]
  constructor
  · intro h B' hB' B hB x hx y hy hxc hyc hxn s hs
    by_contra hsB
    exact h ![.inl x, .inl y, .inr ⟨B', hB'⟩, .inr ⟨B, hB⟩, .inl s]
      ⟨⟨⟨c.choice_subset B' hB' hxc, hy, hxc, by simp⟩,
        c.choice_subset B hB hyc, hx, hyc, fun _ => hxn⟩, hs, hsB⟩
  · rintro h v ⟨⟨⟨h1, h2, h3, -⟩, h4, h5, h6, h7⟩, h8, h9⟩
    have h7' := h7 trivial
    obtain ⟨x, B', hx, hB', hxB'⟩ := choiceStr_member (x := v 0) (E := v 2) h1
    obtain ⟨y, B, hy, hB, hyB⟩ := choiceStr_member (x := v 1) (E := v 3) h4
    obtain ⟨s, B'', hs, hB'', hsB⟩ := choiceStr_member (x := v 4) (E := v 2) h8
    rw [hx, hB'] at h3
    rw [hy, hB'] at h2
    rw [hx, hB] at h5 h7'
    rw [hy, hB] at h6
    rw [hs, hB] at h9
    rw [hB'] at hB''
    cases hB''
    exact h9 (h _ B'.2 _ B.2 x h5 y h2 h3 h6 h7' hsB)

/-- The theory of the choice functions with `NestedWeakAxiom`. -/
def nestedTheory : Theory.{u} choiceLang := choiceTheory fun _ c => NestedWeakAxiom c

theorem nestedTheory_facts : nestedTheory.{u} = (theoryOf {nestedAxiom}).inter allChoice ∧
    (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      nestedTheory.mem (choiceStr c) ↔ NestedWeakAxiom c) ∧
      (ec nestedTheory.{u}).inter allChoice = nestedTheory :=
  choiceTheory_of_axioms (P := fun X (c : ChoiceFunction X) => NestedWeakAxiom c)
    fun _ _ c => nestedAxiom_iff c

/-- A new alternative that belongs to no budget. -/
def addIsolated (c : ChoiceFunction X) : ChoiceFunction (Option X) where
  budgets := {D | ∃ B ∈ c.budgets, D = some '' B}
  choice D := some '' c.choice (some ⁻¹' D)
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    exact (c.budget_nonempty B hB).image _
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    rw [Set.preimage_image_eq _ (Option.some_injective X)]
    exact (c.choice_nonempty B hB).image _
  choice_subset := by
    rintro _ ⟨B, hB, rfl⟩
    rw [Set.preimage_image_eq _ (Option.some_injective X)]
    exact Set.image_mono (c.choice_subset B hB)

theorem nestedTheory_printedRich : PrintedRich nestedTheory.{u} := by
  intro X _ c hc
  have hpre : ∀ B : Set X, some ⁻¹' (some '' B) = B :=
    fun B => Set.preimage_image_eq _ (Option.some_injective X)
  refine ⟨addIsolated c, ?_, ?_, fun _ _ => rfl⟩
  · rw [nestedTheory_facts.2.1] at hc ⊢
    rintro _ ⟨B', hB', rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h1 h2 h3
    change some x ∈ some '' c.choice (some ⁻¹' (some '' B')) at h1
    change some y ∈ some '' c.choice (some ⁻¹' (some '' B)) at h2
    change some x ∉ some '' c.choice (some ⁻¹' (some '' B)) at h3
    rw [hpre, (Option.some_injective X).mem_set_image] at h1 h2 h3
    exact Set.image_mono (hc B' hB' B hB x hx y hy h1 h2 h3)
  · ext B
    constructor
    · exact fun hB => ⟨_, ⟨B, hB, rfl⟩, (hpre B).symm⟩
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      rwa [hpre]

theorem nestedTheory_alpha : SatisfiesAlpha nestedTheory.{u} := by
  intro X _ c hc B hB B' hB' hBB x ⟨hx, hxB⟩
  rw [nestedTheory_facts.2.1] at hc
  by_contra hn
  obtain ⟨y, hy⟩ := c.choice_nonempty B hB
  have h := hc B' hB' B hB x hxB y (hBB (c.choice_subset B hB hy)) hx hy hn
  rw [Set.Subset.antisymm h hBB] at hx
  exact hn hx

/-- The choice function of a relation on a family of budgets that have best elements. -/
def bestChoice (R : X → X → Prop) (𝓑 : Set (Set X))
    (h : ∀ B ∈ 𝓑, ∃ x ∈ B, ∀ y ∈ B, R x y) : ChoiceFunction X where
  budgets := 𝓑
  choice B := {x | x ∈ B ∧ ∀ y ∈ B, R x y}
  budget_nonempty B hB := (h B hB).imp fun _ hx => hx.1
  choice_nonempty B hB := (h B hB).imp fun _ hx => hx
  choice_subset _ _ _ hx := hx.1

theorem bestChoice_rationalizes (R : X → X → Prop) (𝓑 : Set (Set X))
    (h : ∀ B ∈ 𝓑, ∃ x ∈ B, ∀ y ∈ B, R x y) :
    (bestChoice R 𝓑 h).StronglyRationalizes R := fun _ _ => rfl

/-- The choice function with alternatives `x = 0`, `y = 1`, `w = 2`, budgets `{x, y}` and
`{x, y, w}`, and choices `{x, y}` and `{y}`. -/
def nestedChoice : ChoiceFunction (Fin 3) where
  budgets := {B | B = {0, 1} ∨ B = Set.univ}
  choice B := {a | a = 1 ∨ (a = 0 ∧ 2 ∉ B)}
  budget_nonempty := by
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, trivial⟩
  choice_nonempty _ _ := ⟨1, Or.inl rfl⟩
  choice_subset := by
    rintro _ (rfl | rfl)
    · rintro a (rfl | ⟨rfl, -⟩) <;> simp
    · exact fun _ _ => trivial

theorem nestedChoice_facts : nestedTheory.mem (choiceStr nestedChoice) ∧
    ¬ nestedChoice.WeakAxiom := by
  constructor
  · rw [nestedTheory_facts.2.1]
    rintro _ (rfl | rfl) _ (rfl | rfl) x hx y hy h1 h2 h3
    · exact subset_rfl
    · exact Set.subset_univ _
    · exact absurd (h1.elim Or.inl fun h => absurd trivial h.2) h3
    · exact subset_rfl
  · intro h
    refine h 0 1 ⟨{0, 1}, Or.inl rfl, by simp, by simp, Or.inr ⟨rfl, by simp⟩⟩
      ⟨Set.univ, Or.inr rfl, trivial, trivial, Or.inl rfl, ?_⟩
    rintro (h | h)
    · exact absurd h (by decide)
    · exact h.2 trivial

/-- **Theorem 13.5 is false with the printed definition of rich** (p. 195): `nestedTheory` is
rich as printed, satisfies condition alpha and makes no non-falsifiable claims, but one of its
members violates the weak axiom. It also strictly contains the theory of the weak axiom, which
therefore is not maximal. -/
theorem theorem_13_5_printed_false : ∃ T : Theory.{0} choiceLang,
    PrintedRich T ∧ SatisfiesAlpha T ∧ (ec T).inter allChoice = T ∧
      (∃ c : ChoiceFunction (Fin 3), T.mem (choiceStr c) ∧ ¬ c.WeakAxiom) ∧
        warpTheory.Sub T ∧ ¬ T.Sub warpTheory := by
  refine ⟨nestedTheory, nestedTheory_printedRich, nestedTheory_alpha, nestedTheory_facts.2.2,
    ⟨nestedChoice, nestedChoice_facts⟩, ?_, fun h => ?_⟩
  · rintro M ⟨X, hX, c, hc, hi⟩
    refine ⟨X, hX, c, fun B' hB' B hB x hx y hy h1 h2 h3 => ?_, hi⟩
    exact absurd ⟨B, hB, c.choice_subset B hB h2, hx, h2, h3⟩
      (hc x y ⟨B', hB', c.choice_subset B' hB' h1, hy, h1⟩)
  · exact nestedChoice_facts.2 ((warpTheory_facts.2.1 _ _).1 (h _ nestedChoice_facts.1))

/-! ### Choice theories given by a class of relations -/

/-- `T_R` (p. 196), for a class `𝓡` of binary relations: the choice functions strongly
rationalized by a member of the class. -/
def relTheory (𝓡 : ∀ X : Type u, (X → X → Prop) → Prop) : Theory.{u} choiceLang :=
  choiceTheory fun X c => ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R

/-- `T_R` in the language with set containment. -/
def relTheorySub (𝓡 : ∀ X : Type u, (X → X → Prop) → Prop) : Theory.{u} choiceLangSub :=
  choiceTheorySub fun X c => ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R

/-- A relation on `X` extended to a new alternative that is worse than all others. -/
def addWorst (R : X → X → Prop) : Option X → Option X → Prop
  | some x, some y => R x y
  | some _, none => True
  | none, none => True
  | none, some _ => False

theorem addWorst_rationalizes {R : X → X → Prop} {c : ChoiceFunction X}
    (h : c.StronglyRationalizes R) (E : Set X) :
    (addAt c E).StronglyRationalizes (addWorst R) := by
  rintro _ ⟨B, hB, rfl⟩
  ext a
  rw [addAt_choice c E hB, h B hB]
  constructor
  · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
    refine ⟨some_mem_extendBudget.2 hx, fun b hb => ?_⟩
    cases b with
    | none => exact trivial
    | some y => exact hxR y (some_mem_extendBudget.1 hb)
  · rintro ⟨ha, haR⟩
    cases a with
    | none =>
      obtain ⟨y, hy⟩ := c.budget_nonempty B hB
      exact (haR _ (some_mem_extendBudget.2 hy)).elim
    | some x =>
      exact ⟨x, ⟨some_mem_extendBudget.1 ha, fun y hy => haR _ (some_mem_extendBudget.2 hy)⟩, rfl⟩

/-- Three alternatives `x = 0`, `y = 1`, `w = 2` of which `w` is better than `x`, and all other
pairs are indifferent. -/
def threeRel (a b : ULift.{u} (Fin 3)) : Prop := ¬ (a.down = 0 ∧ b.down = 2)

/-- The choice function of `threeRel` on `{x, y}` and `{x, y, w}`. -/
def threeChoice : ChoiceFunction (ULift.{u} (Fin 3)) :=
  bestChoice threeRel {B | B = {a | a.down ≠ 2} ∨ B = Set.univ} (by
    rintro B (rfl | rfl)
    · exact ⟨⟨1⟩, (by decide : (1 : Fin 3) ≠ 2), fun _ _ h => absurd h.1 (by decide)⟩
    · exact ⟨⟨1⟩, trivial, fun _ _ h => absurd h.1 (by decide)⟩)

theorem threeChoice_not_warp : ¬ threeChoice.{u}.WeakAxiom := by
  intro h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine h ⟨0⟩ ⟨1⟩ ⟨{a | a.down ≠ 2}, Or.inl rfl, h02, h12, h02, fun b hb h' => hb h'.2⟩
    ⟨Set.univ, Or.inr rfl, trivial, trivial, ⟨trivial, fun b _ h' => absurd h'.1 (by decide)⟩, ?_⟩
  exact fun h' => h'.2 ⟨2⟩ trivial ⟨rfl, rfl⟩

/-- The argument of Corollary 13.6: a class of relations that is closed under renaming the
alternatives and under adding a worst alternative, and that contains `threeRel`, gives a theory
of choice with non-falsifiable claims. -/
theorem relTheory_ne {𝓡 : ∀ X : Type u, (X → X → Prop) → Prop}
    (hiso : ∀ (X Y : Type u) (e : X ≃ Y) R, 𝓡 Y R → 𝓡 X fun a b => R (e a) (e b))
    (hworst : ∀ (X : Type u) R, 𝓡 X R → 𝓡 (Option X) (addWorst R)) (hthree : 𝓡 _ threeRel) :
    (ec (relTheory 𝓡)).inter allChoice ≠ relTheory 𝓡 := by
  have hmem : ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      (relTheory 𝓡).mem (choiceStr c) ↔ ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R := by
    intro X _ c
    constructor
    · rintro ⟨Y, hY, c', ⟨R, hR, hc'⟩, hi⟩
      obtain ⟨e, he⟩ := stronglyRationalizes_of_iso hi.symm
      exact ⟨_, hiso _ _ e R hR, he R hc'⟩
    · exact fun h => ⟨X, inferInstance, c, h, Isomorphic.refl _⟩
  intro he
  refine threeChoice_not_warp.{u} (theorem_13_5 (T := relTheory 𝓡) ?_ ?_ he _ ?_)
  · intro X _ c hc E _
    rw [hmem] at hc ⊢
    obtain ⟨R, hR, hcR⟩ := hc
    exact ⟨_, hworst X R hR, addWorst_rationalizes hcR E⟩
  · intro X _ c hc B hB B' hB' hBB x hx
    obtain ⟨R, -, hcR⟩ := (hmem X c).1 hc
    rw [hcR B' hB'] at hx
    rw [hcR B hB]
    exact ⟨hx.2, fun y hy => hx.1.2 y (hBB hy)⟩
  · exact (hmem _ _).2 ⟨_, hthree, bestChoice_rationalizes _ _ _⟩

/-- The class of all complete binary relations. -/
def completeClass (X : Type u) (R : X → X → Prop) : Prop := CompleteRel R

/-- The class of all complete and quasitransitive binary relations. -/
def quasiClass (X : Type u) (R : X → X → Prop) : Prop := CompleteRel R ∧ Quasitransitive R

/-- The class of the complete relations whose strict part is the intersection of the strict parts
of two linear orders: 2-Pareto rationalizability. -/
def paretoClass (X : Type u) (R : X → X → Prop) : Prop :=
  CompleteRel R ∧ ∃ R₁ R₂ : X → X → Prop, IsStrictPreference R₁ ∧ IsStrictPreference R₂ ∧
    ∀ a b, StrictPart R a b ↔ StrictPart R₁ a b ∧ StrictPart R₂ a b

theorem addWorst_complete {R : X → X → Prop} (h : CompleteRel R) : CompleteRel (addWorst R) := by
  rintro (_ | a) (_ | b)
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial
  · exact h a b

theorem addWorst_strict_iff {R : X → X → Prop} (a b : Option X) :
    StrictPart (addWorst R) a b ↔ ∃ x, a = some x ∧ ∀ y, b = some y → StrictPart R x y := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [StrictPart, addWorst]

theorem addWorst_strictPreference {R : X → X → Prop} (h : IsStrictPreference R) :
    IsStrictPreference (addWorst R) := by
  refine ⟨addWorst_complete h.complete, ?_, ?_⟩
  · rintro (_ | a) (_ | b) (_ | c) h1 h2
    all_goals first | exact trivial | exact h1.elim | exact h2.elim | exact h.trans _ _ _ h1 h2
  · rintro (_ | a) (_ | b) hne h1 h2
    · exact hne rfl
    · exact h1
    · exact h2
    · exact h.antisymm a b (fun h' => hne (congrArg some h')) h1 h2

/-- Two linear orders on three alternatives with `threeRel` as their Pareto relation: the
rankings `y, w, x` and `w, x, y`. -/
theorem threeRel_pareto : paretoClass _ threeRel.{u} := by
  let f₁ : ULift.{u} (Fin 3) → Fin 3 := fun a => ![2, 0, 1] a.down
  let f₂ : ULift.{u} (Fin 3) → Fin 3 := fun a => ![1, 2, 0] a.down
  have hlin : ∀ f : ULift.{u} (Fin 3) → Fin 3, Function.Injective f →
      IsStrictPreference fun a b => f a ≤ f b := fun f hf =>
    ⟨fun a b => le_total _ _, fun a b c => le_trans, fun a b hne h1 h2 =>
      hne (hf (le_antisymm h1 h2))⟩
  have h1 : Function.Injective f₁ := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg ULift.up ((by decide : Function.Injective ![(2 : Fin 3), 0, 1]) h)
  have h2 : Function.Injective f₂ := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg ULift.up ((by decide : Function.Injective ![(1 : Fin 3), 2, 0]) h)
  refine ⟨?_, _, _, hlin f₁ h1, hlin f₂ h2, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    change ¬ (a = 0 ∧ b = 2) ∨ ¬ (b = 0 ∧ a = 2)
    revert a b
    decide
  · rintro ⟨a⟩ ⟨b⟩
    change (¬ (a = 0 ∧ b = 2) ∧ ¬ ¬ (b = 0 ∧ a = 2)) ↔
      ((![(2 : Fin 3), 0, 1] a ≤ ![(2 : Fin 3), 0, 1] b ∧
        ¬ ![(2 : Fin 3), 0, 1] b ≤ ![(2 : Fin 3), 0, 1] a) ∧
      (![(1 : Fin 3), 2, 0] a ≤ ![(1 : Fin 3), 2, 0] b ∧
        ¬ ![(1 : Fin 3), 2, 0] b ≤ ![(1 : Fin 3), 2, 0] a))
    revert a b
    decide

/-- Relations of the third class are quasitransitive. -/
theorem quasiClass_of_pareto {R : X → X → Prop} (h : paretoClass X R) : quasiClass X R := by
  obtain ⟨hc, R₁, R₂, h1, h2, hs⟩ := h
  refine ⟨hc, fun a b c hab hbc => ?_⟩
  rw [hs] at hab hbc ⊢
  exact ⟨h1.trans.quasitransitive _ _ _ hab.1 hbc.1, h2.trans.quasitransitive _ _ _ hab.2 hbc.2⟩

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), first class: complete relations. -/
theorem corollary_13_6_complete :
    (ec (relTheory completeClass.{u})).inter allChoice ≠ relTheory completeClass :=
  relTheory_ne (fun _ _ _ _ h _ _ => h _ _) (fun _ _ h => addWorst_complete h) threeRel_pareto.1

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), second class: complete and quasitransitive
relations. -/
theorem corollary_13_6_quasitransitive :
    (ec (relTheory quasiClass.{u})).inter allChoice ≠ relTheory quasiClass := by
  refine relTheory_ne (fun _ _ _ _ h => ⟨fun a b => h.1 _ _, fun a b c => h.2 _ _ _⟩)
    (fun _ R h => ⟨addWorst_complete h.1, fun a b c hab hbc => ?_⟩)
    (quasiClass_of_pareto threeRel_pareto)
  rw [addWorst_strict_iff] at hab hbc ⊢
  obtain ⟨x, rfl, hx⟩ := hab
  obtain ⟨y, rfl, hy⟩ := hbc
  exact ⟨x, rfl, fun z hz => h.2 _ _ _ (hx y rfl) (hy z hz)⟩

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), third class: 2-Pareto rationalizability. -/
theorem corollary_13_6_pareto :
    (ec (relTheory paretoClass.{u})).inter allChoice ≠ relTheory paretoClass := by
  refine relTheory_ne ?_ ?_ threeRel_pareto
  · rintro X Y e R ⟨hc, R₁, R₂, h1, h2, hs⟩
    have hlin : ∀ Q : Y → Y → Prop, IsStrictPreference Q →
        IsStrictPreference fun a b => Q (e a) (e b) := fun Q hQ =>
      ⟨fun _ _ => hQ.complete _ _, fun _ _ _ => hQ.trans _ _ _,
        fun a b hne => hQ.antisymm _ _ fun h => hne (e.injective h)⟩
    exact ⟨fun _ _ => hc _ _, _, _, hlin _ h1, hlin _ h2, fun a b => hs _ _⟩
  · rintro X R ⟨hc, R₁, R₂, h1, h2, hs⟩
    refine ⟨addWorst_complete hc, _, _, addWorst_strictPreference h1,
      addWorst_strictPreference h2, fun a b => ?_⟩
    rw [addWorst_strict_iff, addWorst_strict_iff, addWorst_strict_iff]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨⟨x, rfl, fun y hy => ((hs _ _).1 (hx y hy)).1⟩,
        x, rfl, fun y hy => ((hs _ _).1 (hx y hy)).2⟩
    · rintro ⟨⟨x, rfl, hx⟩, x', hx', hx2⟩
      cases hx'
      exact ⟨x, rfl, fun y hy => (hs _ _).2 ⟨hx y hy, hx2 y hy⟩⟩

/-! ### Proposition 13.7 -/

/-- The relation `≽*` on `ℤ₊ ∪ {ω}` (p. 196): the usual order on the integers, and `ω = none` is
indifferent to everything. -/
def starRel : Option ℕ → Option ℕ → Prop
  | some n, some m => m ≤ n
  | _, _ => True

theorem starRel_complete : CompleteRel starRel := by
  rintro (_ | n) (_ | m)
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact le_total m n

/-- The choice function `(X, Σ, c)` of the proof of Proposition 13.7: all sets of two elements,
and the whole set. -/
def starChoice : ChoiceFunction (Option ℕ) :=
  bestChoice starRel {B | (∃ a b, a ≠ b ∧ B = {a, b}) ∨ B = Set.univ} (by
    rintro B (⟨a, b, -, rfl⟩ | rfl)
    · have hr : ∀ a, starRel a a := fun a => (starRel_complete a a).elim id id
      rcases starRel_complete a b with h | h
      · refine ⟨a, by simp, ?_⟩
        rintro y (rfl | rfl)
        · exact hr _
        · exact h
      · refine ⟨b, by simp, ?_⟩
        rintro y (rfl | rfl)
        · exact h
        · exact hr _
    · exact ⟨none, trivial, fun y _ => trivial⟩)

/-- The values of the choice function in the proof (p. 196): `c(X) = {ω}`,
`c({i, ω}) = {i, ω}`, and `c({i, j}) = {j}` for `j > i`. -/
theorem claim_13_3_star_choice : starChoice.choice Set.univ = {none} ∧
    (∀ i : ℕ, starChoice.choice {some i, none} = {some i, none}) ∧
      ∀ i j : ℕ, i < j → starChoice.choice {some i, some j} = {some j} := by
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · ext a
    constructor
    · rintro ⟨-, h⟩
      cases a with
      | none => rfl
      | some n =>
        have : n + 1 ≤ n := h (some (n + 1)) trivial
        lia
    · rintro rfl
      exact ⟨trivial, fun _ _ => trivial⟩
  · ext a
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro b hb
    rcases h with rfl | rfl <;> rcases hb with rfl | rfl
    · exact le_refl i
    all_goals exact trivial
  · ext a
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · have : j ≤ i := h (some j) (by simp)
        lia
      · rfl
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rintro b (rfl | rfl)
      · exact hij.le
      · exact le_refl j

/-- The observed alternatives `1, 2, ω` in the proof of Proposition 13.7. -/
def starAlternatives : Set (Option ℕ) := {a | a = some 1 ∨ a = some 2 ∨ a = none}

/-- The observed budgets in the proof of Proposition 13.7. -/
def starBudgets : Set (Set (Option ℕ)) :=
  {B | B = {some 1, some 2} ∨ B = {some 2, none} ∨ B = Set.univ}

theorem starBudgets_sub : starBudgets ⊆ starChoice.budgets := by
  rintro _ (rfl | rfl | rfl)
  · exact Or.inl ⟨_, _, by simp, rfl⟩
  · exact Or.inl ⟨_, _, by simp, rfl⟩
  · exact Or.inr rfl

theorem starBudgets_choice :
    ∀ B ∈ starBudgets, ∃ a ∈ starAlternatives, a ∈ starChoice.choice B := by
  obtain ⟨h1, h2, h3⟩ := claim_13_3_star_choice
  rintro _ (rfl | rfl | rfl)
  · exact ⟨some 2, Or.inr (Or.inl rfl), by rw [h3 1 2 (by lia)]; rfl⟩
  · exact ⟨none, Or.inr (Or.inr rfl), by rw [h2 2]; simp⟩
  · exact ⟨none, Or.inr (Or.inr rfl), by rw [h1]; rfl⟩

/-- The choice function `(X', Σ', c')` of the proof of Proposition 13.7. -/
def starSeen : ChoiceFunction starAlternatives :=
  subChoice starChoice starAlternatives starBudgets starBudgets_sub starBudgets_choice

theorem starBudgets_mono : ∀ B ∈ starBudgets, ∀ B' ∈ starBudgets,
    (∀ a ∈ starAlternatives, a ∈ B → a ∈ B') → B ⊆ B' := by
  have hsmall : ∀ B : Set (Option ℕ), B ⊆ starAlternatives → ∀ B' : Set (Option ℕ),
      (∀ a ∈ starAlternatives, a ∈ B → a ∈ B') → B ⊆ B' := fun B hB B' h a ha => h a (hB ha) ha
  rintro _ (rfl | rfl | rfl) B' hB' h
  · refine hsmall _ ?_ B' h
    rintro a (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine hsmall _ ?_ B' h
    rintro a (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rcases hB' with rfl | rfl | rfl
    · have := h none (Or.inr (Or.inr rfl)) trivial
      simp at this
    · have := h (some 1) (Or.inl rfl) trivial
      simp at this
    · exact subset_rfl

theorem starBudgets_inj : ∀ B ∈ starBudgets, ∀ B' ∈ starBudgets,
    (∀ a ∈ starAlternatives, a ∈ B ↔ a ∈ B') → B = B' := fun B hB B' hB' h =>
  Set.Subset.antisymm (starBudgets_mono B hB B' hB' fun a ha => (h a ha).1)
    (starBudgets_mono B' hB' B hB fun a ha => (h a ha).2)

/-- No binary relation strongly rationalizes `c'` (p. 196): it would rank `2` above `1` and
above `ω`. -/
theorem starSeen_not_rationalizable : ¬ starSeen.StronglyRationalizable := by
  rintro ⟨R, hR⟩
  obtain ⟨h1, h2, h3⟩ := claim_13_3_star_choice
  have hch := fun B (hB : B ∈ starBudgets) a =>
    subChoice_choice starChoice starBudgets_sub starBudgets_choice starBudgets_inj hB a
  have m1 : ({some 1, some 2} : Set (Option ℕ)) ∈ starBudgets := Or.inl rfl
  have m2 : ({some 2, none} : Set (Option ℕ)) ∈ starBudgets := Or.inr (Or.inl rfl)
  have m3 : (Set.univ : Set (Option ℕ)) ∈ starBudgets := Or.inr (Or.inr rfl)
  let two : starAlternatives := ⟨some 2, Or.inr (Or.inl rfl)⟩
  have c1 : two ∈ starSeen.choice {a | a.1 ∈ ({some 1, some 2} : Set (Option ℕ))} :=
    (hch _ m1 two).2 (by rw [h3 1 2 (by lia)]; rfl)
  have c2 : two ∈ starSeen.choice {a | a.1 ∈ ({some 2, none} : Set (Option ℕ))} :=
    (hch _ m2 two).2 (by rw [h2 2]; exact Or.inl rfl)
  rw [hR _ ⟨_, m1, rfl⟩] at c1
  rw [hR _ ⟨_, m2, rfl⟩] at c2
  have c3 : two ∈ starSeen.choice {a | a.1 ∈ (Set.univ : Set (Option ℕ))} := by
    rw [hR _ ⟨_, m3, rfl⟩]
    refine ⟨trivial, ?_⟩
    rintro ⟨a, rfl | rfl | rfl⟩ -
    · exact c1.2 _ (Or.inl rfl)
    · exact c1.2 _ (Or.inr rfl)
    · exact c2.2 _ (Or.inr rfl)
  have := (hch _ m3 two).1 c3
  rw [h1] at this
  cases this

/-- **Proposition 13.7** (Chambers-Echenique, p. 196), with `T_R` on the right-hand side: if
`≽*` belongs to the class `𝓡`, then `T_R` makes non-falsifiable claims even in the language that
can express set containment. -/
theorem proposition_13_7 {𝓡 : ∀ X : Type, (X → X → Prop) → Prop} (h : 𝓡 _ starRel) :
    (ec (relTheorySub 𝓡)).inter allChoiceSub ≠ relTheorySub 𝓡 := by
  intro he
  have : Nonempty starAlternatives := ⟨⟨none, Or.inr (Or.inr rfl)⟩⟩
  have hmem : (relTheorySub 𝓡).mem (choiceStrSub starSeen) := by
    rw [← he]
    refine ⟨mem_ec_of_embeds ((subChoice_embeds starChoice starBudgets_sub starBudgets_choice
      starBudgets_inj).2 starBudgets_mono) ?_, choiceStrSub_mem_all _⟩
    exact ⟨_, inferInstance, starChoice, ⟨_, h, bestChoice_rationalizes _ _ _⟩, Isomorphic.refl _⟩
  obtain ⟨Y, hY, c', ⟨R, -, hc'⟩, hi⟩ := hmem
  obtain ⟨e, he'⟩ := stronglyRationalizes_of_iso (choice_iso_of_sub hi).symm
  exact starSeen_not_rationalizable ⟨_, he' R hc'⟩

/-- Proposition 13.7 as printed (p. 196), with `ec(T_R)` on the right-hand side, is true for a
reason unrelated to the theory: the empirical content contains structures, such as a budget with
no recorded choice, that are not choice functions. -/
theorem proposition_13_7_as_printed {𝓡 : ∀ X : Type, (X → X → Prop) → Prop} (h : 𝓡 _ starRel) :
    (ec (relTheorySub 𝓡)).inter allChoiceSub ≠ ec (relTheorySub 𝓡) := by
  intro he
  let M : RelStructure.{0} choiceLangSub := binStr Bool fun R a b => R = 0 ∧ a = true ∧ b = false
  have hM : (ec (relTheorySub 𝓡)).mem M := by
    refine mem_ec_of_embeds (N := choiceStrSub starChoice) (bin_embeds_iff.2
      ⟨fun b : Bool => if b = true then .inl none else .inr ⟨Set.univ, Or.inr rfl⟩, ?_, ?_⟩)
      ⟨_, inferInstance, starChoice, ⟨_, h, bestChoice_rationalizes _ _ _⟩, Isomorphic.refl _⟩
    · rintro (_ | _) (_ | _) hab
      · rfl
      · simp at hab
      · simp at hab
      · rfl
    · rintro R a b ⟨rfl, rfl, rfl⟩
      exact Set.mem_univ (none : Option ℕ)
  rw [← he] at hM
  obtain ⟨-, X, hX, c, -, hi⟩ := hM
  obtain ⟨η, hη⟩ : ∃ η : X ⊕ c.budgets ≃ Bool, ∀ R a b,
      choiceRelSub c R a b ↔ (R = 0 ∧ η a = true ∧ η b = false) := bin_isomorphic_iff.1 hi
  have h1 : choiceRelSub c 0 (η.symm true) (η.symm false) := (hη 0 _ _).2 (by simp)
  have h2 : ∃ B : Set X, B ∈ c.budgets := by
    rcases h3 : η.symm true with a | a <;> rcases h4 : η.symm false with B | B <;>
      rw [h3, h4] at h1
    · exact h1.elim
    · exact ⟨B.1, B.2⟩
    · exact h1.elim
    · exact ⟨B.1, B.2⟩
  obtain ⟨B, hB⟩ := h2
  obtain ⟨a, ha⟩ := c.choice_nonempty B hB
  have := (hη 2 (.inl a) (.inr ⟨B, hB⟩)).1 ha
  exact absurd this.1 (by decide)

/-- The order on `ℤ₊ ∪ {ω}` with `ω` above all integers. -/
def starTop : Option ℕ → Option ℕ → Prop
  | some n, some m => m ≤ n
  | none, _ => True
  | some _, none => False

/-- `≽*` belongs to the three classes of Corollary 13.6: it is the Pareto relation of the usual
order of the integers with `ω` at the bottom and with `ω` at the top. -/
theorem claim_13_3_star_classes :
    completeClass _ starRel ∧ quasiClass _ starRel ∧ paretoClass _ starRel := by
  have h : paretoClass _ starRel := by
    refine ⟨starRel_complete, addWorst (fun n m : ℕ => m ≤ n), starTop, ?_, ?_, ?_⟩
    · exact addWorst_strictPreference ⟨fun a b => le_total b a, fun a b c h1 h2 => h2.trans h1,
        fun a b hne h1 h2 => hne (le_antisymm h2 h1)⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro (_ | a) (_ | b)
        · exact Or.inl trivial
        · exact Or.inl trivial
        · exact Or.inr trivial
        · exact le_total b a
      · rintro (_ | a) (_ | b) (_ | c) h1 h2
        all_goals first
          | exact trivial
          | exact h1.elim
          | exact h2.elim
          | exact le_trans (α := ℕ) h2 h1
      · rintro (_ | a) (_ | b) hne h1 h2
        · exact hne rfl
        · exact h2
        · exact h1
        · exact hne (congrArg some (le_antisymm (α := ℕ) h2 h1))
    · rintro (_ | a) (_ | b) <;> simp [StrictPart, starRel, starTop, addWorst]
  exact ⟨h.1, quasiClass_of_pareto h, h⟩

/-- None of the theories of Corollary 13.6 is equivalent to its empirical content, even when set
containment can be expressed (p. 196). -/
theorem claim_13_3_containment_not_enough :
    (ec (relTheorySub.{0} completeClass)).inter allChoiceSub ≠ relTheorySub completeClass ∧
      (ec (relTheorySub.{0} quasiClass)).inter allChoiceSub ≠ relTheorySub quasiClass ∧
        (ec (relTheorySub.{0} paretoClass)).inter allChoiceSub ≠ relTheorySub paretoClass :=
  ⟨proposition_13_7 claim_13_3_star_classes.1, proposition_13_7 claim_13_3_star_classes.2.1,
    proposition_13_7 claim_13_3_star_classes.2.2⟩

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice with a status quo

Chambers and Echenique, *Revealed Preference Theory*, Section 13.2 (pp. 192-194): the theory of
Masatlioglu and Ok makes no non-falsifiable claims relative to choice with a status quo.

Theorem 13.3 is printed as `ec(T_sq) = T_csq`, which is false (`theorem_13_3_printed_false`);
the proof in the book shows `ec(T_sq) = T_sq` (`theorem_13_3`), by an explicit list of UNCAF
axioms (`claim_13_2_axiomatization`). In that proof the set `Q(d)` must also contain `d`
(`claim_13_2_printed_reference_set`).

The domain of a structure is the disjoint union of the alternatives and of the sets that occur
in some choice problem `(E, b)`. The relation `c(a, b, E)` holds when `(E, b)` is a choice problem
and `a` is chosen, and `c̃(a, b, E)` when `(E, b)` is a choice problem and `a` is not chosen.
-/

namespace CE.EmpiricalContent

open CE.Foundations Relation

universe u

variable {X : Type u}

/-- A choice function with a status quo (p. 193): `(E, b) ∈ Σ` implies `b ∈ E`, and the choice
`c*(E, b)` is a nonempty subset of `E`. -/
structure StatusQuoChoice (X : Type u) where
  /-- the choice problems: pairs of a budget and a status quo -/
  problems : Set (Set X × X)
  /-- the chosen alternatives -/
  choice : Set X → X → Set X
  status_mem : ∀ E b, (E, b) ∈ problems → b ∈ E
  choice_nonempty : ∀ E b, (E, b) ∈ problems → (choice E b).Nonempty
  choice_subset : ∀ E b, (E, b) ∈ problems → choice E b ⊆ E

/-- The sets that occur in a choice problem. -/
abbrev StatusQuoChoice.sets (c : StatusQuoChoice X) : Set (Set X) := {E | ∃ b, (E, b) ∈ c.problems}

/-- The language of choice with a status quo (p. 192): the binary symbol `∈` and the ternary
symbols `c` and `c̃`, numbered `0, 1, 2`. -/
def statusQuoLang : Language :=
  ⟨Fin 3, ![2, 3, 3], inferInstance, by decide⟩

/-- Membership between the objects of a structure. -/
def sqMem (c : StatusQuoChoice X) : X ⊕ c.sets → X ⊕ c.sets → Prop
  | .inl a, .inr E => a ∈ E.1
  | _, _ => False

/-- `c(a, b, E)`: from `E` with status quo `b` the alternative `a` is chosen. -/
def sqChosen (c : StatusQuoChoice X) : X ⊕ c.sets → X ⊕ c.sets → X ⊕ c.sets → Prop
  | .inl a, .inl b, .inr E => (E.1, b) ∈ c.problems ∧ a ∈ c.choice E.1 b
  | _, _, _ => False

/-- `c̃(a, b, E)`: from `E` with status quo `b` the alternative `a` is not chosen. -/
def sqNotChosen (c : StatusQuoChoice X) : X ⊕ c.sets → X ⊕ c.sets → X ⊕ c.sets → Prop
  | .inl a, .inl b, .inr E => (E.1, b) ∈ c.problems ∧ a ∉ c.choice E.1 b
  | _, _, _ => False

/-- The structure of a choice function with a status quo (p. 193). -/
def sqStr [Nonempty X] (c : StatusQuoChoice X) : RelStructure.{u} statusQuoLang where
  carrier := X ⊕ c.sets
  nonempty := inferInstance
  rel := fun R : Fin 3 => match R with
    | 0 => fun v : Fin 2 → X ⊕ c.sets => sqMem c (v 0) (v 1)
    | 1 => fun v : Fin 3 → X ⊕ c.sets => sqChosen c (v 0) (v 1) (v 2)
    | 2 => fun v : Fin 3 → X ⊕ c.sets => sqNotChosen c (v 0) (v 1) (v 2)

/-- `c*` is status quo rationalizable (p. 193): `c*(E, b)` consists of the best elements of
`Q(b) ∩ E` for a preference relation and reference sets with `x ∈ Q(x)`. -/
def StatusQuoRationalizable (c : StatusQuoChoice X) : Prop :=
  ∃ (Q : X → Set X) (R : X → X → Prop), (∀ x, x ∈ Q x) ∧ IsPreference R ∧
    ∀ E b, (E, b) ∈ c.problems → c.choice E b = {x | x ∈ Q b ∩ E ∧ ∀ y ∈ Q b ∩ E, R x y}

/-- The theory of a class of choice functions with a status quo. -/
def sqTheory (P : ∀ X : Type u, StatusQuoChoice X → Prop) : Theory.{u} statusQuoLang where
  mem M := ∃ (X : Type u) (_ : Nonempty X) (c : StatusQuoChoice X), P X c ∧ Isomorphic (sqStr c) M
  iso_closed _ _ h := fun ⟨X, hX, c, hc, hi⟩ => ⟨X, hX, c, hc, hi.trans h⟩

/-- `T_csq`, the theory of choice with a status quo (pp. 192-193). -/
def statusQuoTheory : Theory.{u} statusQuoLang := sqTheory fun _ _ => True

/-- `T_sq`, the theory of status quo rationalizable choice (p. 193). -/
def statusQuoRational : Theory.{u} statusQuoLang := sqTheory fun _ c => StatusQuoRationalizable c

/-- `T_sq ⊆ T_csq`. -/
theorem claim_13_2_subtheory : statusQuoRational.{u}.Sub statusQuoTheory :=
  fun _ ⟨X, hX, c, _, hi⟩ => ⟨X, hX, c, trivial, hi⟩

/-! ### The axioms -/

/-- The atomic formula `x ∈ E`. -/
def memAtom {V : Type} (x E : V) : Atom statusQuoLang V :=
  .inr (.inr ⟨(0 : Fin 3), fun i : Fin 2 => ![x, E] i⟩)

/-- The atomic formula `c(x, d, E)`. -/
def chosenAtom {V : Type} (x d E : V) : Atom statusQuoLang V :=
  .inr (.inr ⟨(1 : Fin 3), fun i : Fin 3 => ![x, d, E] i⟩)

/-- The atomic formula `c̃(x, d, E)`. -/
def notChosenAtom {V : Type} (x d E : V) : Atom statusQuoLang V :=
  .inr (.inr ⟨(2 : Fin 3), fun i : Fin 3 => ![x, d, E] i⟩)

theorem sqAtoms_hold [Nonempty X] (c : StatusQuoChoice X) {V : Type} (v : V → X ⊕ c.sets)
    (x d E : V) : (∀ y : V, atomHolds (sqStr c) v (memAtom y E) ↔ sqMem c (v y) (v E)) ∧
      (atomHolds (sqStr c) v (chosenAtom x d E) ↔ sqChosen c (v x) (v d) (v E)) ∧
        (atomHolds (sqStr c) v (notChosenAtom x d E) ↔ sqNotChosen c (v x) (v d) (v E)) :=
  ⟨fun _ => Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The conjunction of atomic formulas abbreviated `x ≽(E)_d y`, or `x ≻(E)_d y` in the strict
case (p. 193). -/
def sqRevealedAtoms {V : Type} (strict : Bool) (x d y E : V) : List (Atom statusQuoLang V) :=
  memAtom x E :: memAtom y E :: chosenAtom x d E ::
    (if strict = true then [notChosenAtom y d E] else [])

/-- The conjuncts for the link `i` of a cycle (pp. 193-194): `xᵢ Rᵢ(Eᵢ)_{zᵢ} xᵢ₊₁`, and
`xᵢ₊₁ ≽(Fᵢ)_{zᵢ} yᵢ` or `xᵢ₊₁ = zᵢ`. The variables `(i, 0), …, (i, 4)` stand for `xᵢ`, `yᵢ`, `zᵢ`,
`Eᵢ`, `Fᵢ`. -/
def sqLinkAtoms {m : ℕ} (s k : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    List (Atom statusQuoLang (Fin (m + 1) × Fin 5)) :=
  sqRevealedAtoms (s i) (i, 0) (i, 2) (i + 1, 0) (i, 3) ++
    if k i = true then sqRevealedAtoms false (i + 1, 0) (i, 2) (i, 1) (i, 4)
    else [.inl ((i + 1, 0), (i, 2))]

/-- The UNCAF axiom that rules out the cycles of length `m + 1` of a given form (p. 193). -/
noncomputable def sqAxiom {m : ℕ} (s k : Fin (m + 1) → Bool) : UncafAxiom statusQuoLang :=
  mkAxiom ((List.finRange (m + 1)).flatMap (sqLinkAtoms s k))
    (by simp [List.finRange_succ, sqLinkAtoms, sqRevealedAtoms])

/-- The list of axioms in the proof of Theorem 13.3: at least one link is strict. -/
def sqAxioms : Set (UncafAxiom statusQuoLang) :=
  {φ | ∃ (m : ℕ) (s k : Fin (m + 1) → Bool), (∃ i, s i = true) ∧ φ = sqAxiom s k}

/-- The relation `x ≽_d y` (p. 193): `x` is chosen from a budget with status quo `d` that
contains `y`. -/
def StatusQuoChoice.Revealed (c : StatusQuoChoice X) (d x y : X) : Prop :=
  ∃ E, (E, d) ∈ c.problems ∧ x ∈ E ∧ y ∈ E ∧ x ∈ c.choice E d

/-- The relation `x ≻_d y` (p. 193). -/
def StatusQuoChoice.StrictlyRevealed (c : StatusQuoChoice X) (d x y : X) : Prop :=
  ∃ E, (E, d) ∈ c.problems ∧ x ∈ E ∧ y ∈ E ∧ x ∈ c.choice E d ∧ y ∉ c.choice E d

/-- A cycle (p. 193), given by the alternatives `xᵢ`, `yᵢ`, `zᵢ`: `xᵢ ≽_{zᵢ} xᵢ₊₁` with at least
one strict part, and `xᵢ₊₁ ≽_{zᵢ} yᵢ` or `xᵢ₊₁ = zᵢ`. -/
def StatusQuoChoice.IsStatusQuoCycle (c : StatusQuoChoice X) {m : ℕ} (s : Fin (m + 1) → Bool)
    (x y z : Fin (m + 1) → X) : Prop :=
  (∃ i, s i = true) ∧ ∀ i, (if s i = true then c.StrictlyRevealed (z i) (x i) (x (i + 1))
    else c.Revealed (z i) (x i) (x (i + 1))) ∧
      (c.Revealed (z i) (x (i + 1)) (y i) ∨ x (i + 1) = z i)

theorem sqRevealedAtoms_hold [Nonempty X] (c : StatusQuoChoice X) {V : Type}
    (v : V → X ⊕ c.sets) (b : Bool) (x d y E : V) :
    (∀ a ∈ sqRevealedAtoms b x d y E, atomHolds (sqStr c) v a) ↔
      sqMem c (v x) (v E) ∧ sqMem c (v y) (v E) ∧ sqChosen c (v x) (v d) (v E) ∧
        (b = true → sqNotChosen c (v y) (v d) (v E)) := by
  unfold sqRevealedAtoms
  cases b <;> simp [(sqAtoms_hold c v x d E).1, (sqAtoms_hold c v _ _ _).2.1,
    (sqAtoms_hold c v _ _ _).2.2]

theorem sqRevealed_of_atoms {c : StatusQuoChoice X} {x d y E : X ⊕ c.sets} (h1 : sqMem c x E)
    (h2 : sqMem c y E) (h3 : sqChosen c x d E) : ∃ a e b, x = .inl a ∧ d = .inl e ∧ y = .inl b ∧
      c.Revealed e a b ∧ (sqNotChosen c y d E → c.StrictlyRevealed e a b) := by
  rcases E with E | E
  · rcases x with x | x <;> exact h1.elim
  rcases x with a | a
  swap
  · exact h1.elim
  rcases y with b | b
  swap
  · exact h2.elim
  rcases d with e | e
  swap
  · exact h3.elim
  exact ⟨a, e, b, rfl, rfl, rfl, ⟨E.1, h3.1, h1, h2, h3.2⟩, fun h => ⟨E.1, h3.1, h1, h2, h3.2, h.2⟩⟩

/-- The axioms express the absence of cycles (p. 193). -/
theorem claim_13_2_axioms_iff_no_cycle [Nonempty X] (c : StatusQuoChoice X) :
    (theoryOf sqAxioms).mem (sqStr c) ↔
      ¬ ∃ (m : ℕ) (s : Fin (m + 1) → Bool) (x y z : Fin (m + 1) → X),
        c.IsStatusQuoCycle s x y z := by
  classical
  constructor
  · rintro h ⟨m, s, x, y, z, hs, hx⟩
    let k : Fin (m + 1) → Bool := fun i => decide (c.Revealed (z i) (x (i + 1)) (y i))
    have hφ := h _ ⟨m, s, k, hs, rfl⟩
    unfold sqAxiom at hφ
    rw [mkAxiom_trueIn] at hφ
    have hE : ∀ i, ∃ E : c.sets, (E.1, z i) ∈ c.problems ∧ x i ∈ E.1 ∧ x (i + 1) ∈ E.1 ∧
        x i ∈ c.choice E.1 (z i) ∧ (s i = true → x (i + 1) ∉ c.choice E.1 (z i)) := by
      intro i
      have := (hx i).1
      split_ifs at this with hi
      · obtain ⟨E, h1, h2, h3, h4, h5⟩ := this
        exact ⟨⟨E, _, h1⟩, h1, h2, h3, h4, fun _ => h5⟩
      · obtain ⟨E, h1, h2, h3, h4⟩ := this
        exact ⟨⟨E, _, h1⟩, h1, h2, h3, h4, fun h => absurd h hi⟩
    choose E hE using hE
    have hF : ∀ i, ∃ F : c.sets, k i = true → (F.1, z i) ∈ c.problems ∧ x (i + 1) ∈ F.1 ∧
        y i ∈ F.1 ∧ x (i + 1) ∈ c.choice F.1 (z i) := by
      intro i
      by_cases hi : c.Revealed (z i) (x (i + 1)) (y i)
      · obtain ⟨F, h1, h2, h3, h4⟩ := hi
        exact ⟨⟨F, _, h1⟩, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨E i, fun h => absurd (of_decide_eq_true h) hi⟩
    choose F hF using hF
    let v : Fin (m + 1) × Fin 5 → X ⊕ c.sets := fun p =>
      ![.inl (x p.1), .inl (y p.1), .inl (z p.1), .inr (E p.1), .inr (F p.1)] p.2
    refine hφ v fun a ha => ?_
    obtain ⟨i, -, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e1, e2, e3, e4, e5⟩ := hE i
    rcases List.mem_append.1 ha with ha | ha
    · exact (sqRevealedAtoms_hold c v (s i) (i, 0) (i, 2) (i + 1, 0) (i, 3)).2
        ⟨e2, e3, ⟨e1, e4⟩, fun h => ⟨e1, e5 h⟩⟩ a ha
    · split_ifs at ha with hk
      · obtain ⟨f1, f2, f3, f4⟩ := hF i hk
        exact (sqRevealedAtoms_hold c v false (i + 1, 0) (i, 2) (i, 1) (i, 4)).2
          ⟨f2, f3, ⟨f1, f4⟩, fun h => absurd h (by simp)⟩ a ha
      · rw [List.mem_singleton] at ha
        subst ha
        have h1 : x (i + 1) = z i := (hx i).2.resolve_left fun h => hk (decide_eq_true h)
        exact congrArg Sum.inl h1
  · rintro h φ ⟨m, s, k, hs, rfl⟩
    unfold sqAxiom
    rw [mkAxiom_trueIn]
    intro (v : Fin (m + 1) × Fin 5 → X ⊕ c.sets) hv
    have hv1 : ∀ i, ∀ a ∈ sqLinkAtoms s k i, atomHolds (sqStr c) v a := fun i a ha =>
      hv a (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ha⟩)
    have hlink : ∀ i, ∃ a e b, v (i, 0) = .inl a ∧ v (i, 2) = .inl e ∧ v (i + 1, 0) = .inl b ∧
        (if s i = true then c.StrictlyRevealed e a b else c.Revealed e a b) ∧
          ((∃ y, c.Revealed e b y) ∨ b = e) := by
      intro i
      obtain ⟨h1, h2, h3, h4⟩ := (sqRevealedAtoms_hold c v (s i) _ _ _ _).1 fun a ha =>
        hv1 i a (List.mem_append_left _ ha)
      obtain ⟨a, e, b, ha, he, hb, h5, h6⟩ := sqRevealed_of_atoms h1 h2 h3
      refine ⟨a, e, b, ha, he, hb, ?_, ?_⟩
      · split_ifs with hi
        · exact h6 (h4 hi)
        · exact h5
      · have h7 : ∀ a ∈ (if k i = true then
            sqRevealedAtoms false (i + 1, (0 : Fin 5)) (i, 2) (i, 1) (i, 4)
            else [.inl ((i + 1, 0), (i, 2))]), atomHolds (sqStr c) v a :=
          fun a ha => hv1 i a (List.mem_append_right _ ha)
        split_ifs at h7 with hk
        · obtain ⟨g1, g2, g3, -⟩ := (sqRevealedAtoms_hold c v false _ _ _ _).1 h7
          obtain ⟨b', e', y, hb', he', -, h8, -⟩ := sqRevealed_of_atoms g1 g2 g3
          rw [hb] at hb'
          rw [he] at he'
          cases hb'
          cases he'
          exact Or.inl ⟨y, h8⟩
        · have h8 : v (i + 1, 0) = v (i, 2) := h7 _ (List.mem_singleton.2 rfl)
          rw [hb, he] at h8
          exact Or.inr (Sum.inl.inj h8)
    choose x z x' hx hz hx' h1 h2 using hlink
    have hxx : ∀ i, x' i = x (i + 1) := fun i => by
      have := (hx' i).symm.trans (hx (i + 1))
      exact Sum.inl.inj this
    have hy : ∀ i, ∃ y, c.Revealed (z i) (x (i + 1)) y ∨ x (i + 1) = z i := fun i => by
      rw [← hxx]
      rcases h2 i with ⟨y, h⟩ | h
      · exact ⟨y, Or.inl h⟩
      · exact ⟨x i, Or.inr h⟩
    choose y hy using hy
    exact h ⟨m, s, x, y, z, hs, fun i => ⟨by rw [← hxx]; exact h1 i, hy i⟩⟩

/-! ### Rationalizability is the absence of cycles -/

/-- The claim in the proof of Theorem 13.3 (p. 194): `c*` is status quo rationalizable iff it
has no cycles. -/
theorem claim_13_2_rationalizable_iff (c : StatusQuoChoice X) : StatusQuoRationalizable c ↔
    ¬ ∃ (m : ℕ) (s : Fin (m + 1) → Bool) (x y z : Fin (m + 1) → X),
      c.IsStatusQuoCycle s x y z := by
  constructor
  · rintro ⟨Q, R, hQ, hR, hc⟩ ⟨m, s, x, y, z, ⟨j, hj⟩, hx⟩
    have hmem : ∀ i, x (i + 1) ∈ Q (z i) := by
      intro i
      rcases (hx i).2 with ⟨E, h1, -, -, h2⟩ | h
      · rw [hc E _ h1] at h2
        exact h2.1.1
      · rw [h]
        exact hQ _
    have hweak : ∀ i, R (x i) (x (i + 1)) := by
      intro i
      have hE : ∃ E, (E, z i) ∈ c.problems ∧ x (i + 1) ∈ E ∧ x i ∈ c.choice E (z i) := by
        have := (hx i).1
        split_ifs at this
        · obtain ⟨E, h1, -, h3, h4, -⟩ := this
          exact ⟨E, h1, h3, h4⟩
        · obtain ⟨E, h1, -, h3, h4⟩ := this
          exact ⟨E, h1, h3, h4⟩
      obtain ⟨E, h1, h3, h4⟩ := hE
      rw [hc E _ h1] at h4
      exact h4.2 _ ⟨hmem i, h3⟩
    have hall := fin_cycle_all (fun a => (hR.complete a a).elim id id) hR.trans hweak
    have hstrict := (hx j).1
    simp only [hj, ↓reduceIte] at hstrict
    obtain ⟨E, h1, -, h3, h4, h5⟩ := hstrict
    rw [hc E _ h1] at h4 h5
    exact h5 ⟨⟨hmem j, h3⟩, fun w hw => hR.trans _ _ _ (hall (j + 1) j) (h4.2 w hw)⟩
  · intro h
    let Q : X → Set X := fun d => {y | y = d ∨ ∃ E, (E, d) ∈ c.problems ∧ y ∈ c.choice E d}
    let R₀ : X → X → Prop := fun x y => ∃ d, c.Revealed d x y ∧ y ∈ Q d
    let P₀ : X → X → Prop := fun x y => ∃ d, c.StrictlyRevealed d x y ∧ y ∈ Q d
    have hac : AcyclicPair (fun x y => R₀ x y ∨ P₀ x y) P₀ := by
      rw [acyclic_iff_no_mixed_cycle]
      rintro ⟨m, s, x, hs, hx⟩
      have hlink : ∀ i, ∃ d y, (if s i = true then c.StrictlyRevealed d (x i) (x (i + 1))
          else c.Revealed d (x i) (x (i + 1))) ∧ (c.Revealed d (x (i + 1)) y ∨ x (i + 1) = d) := by
        intro i
        have hQ : ∀ d, x (i + 1) ∈ Q d → ∃ y, c.Revealed d (x (i + 1)) y ∨ x (i + 1) = d := by
          rintro d (h | ⟨E, h1, h2⟩)
          · exact ⟨d, Or.inr h⟩
          · exact ⟨d, Or.inl ⟨E, h1, c.choice_subset E d h1 h2, c.status_mem E d h1, h2⟩⟩
        have := hx i
        split_ifs at this ⊢
        · obtain ⟨d, h1, h2⟩ := this
          obtain ⟨y, hy⟩ := hQ d h2
          exact ⟨d, y, h1, hy⟩
        · obtain ⟨d, h1, h2⟩ := this
          obtain ⟨y, hy⟩ := hQ d h2
          exact ⟨d, y, h1, hy⟩
      choose z y hz using hlink
      exact h ⟨m, s, x, y, z, hs, hz⟩
    obtain ⟨R, hR, he⟩ := (theorem_1_5 fun _ _ h => Or.inr h).2 hac
    refine ⟨Q, R, fun x => Or.inl rfl, hR, fun E b hE => ?_⟩
    ext x
    constructor
    · intro hx
      have hxE := c.choice_subset E b hE hx
      exact ⟨⟨Or.inr ⟨E, hE, hx⟩, hxE⟩, fun y hy =>
        he.1 x y (Or.inl ⟨b, ⟨E, hE, hxE, hy.2, hx⟩, hy.1⟩)⟩
    · rintro ⟨⟨hxQ, hxE⟩, hbest⟩
      by_contra hn
      obtain ⟨t, ht⟩ := c.choice_nonempty E b hE
      have htE := c.choice_subset E b hE ht
      exact (he.2 t x ⟨b, ⟨E, hE, htE, hxE, ht, hn⟩, hxQ⟩).2
        (hbest t ⟨Or.inr ⟨E, hE, ht⟩, htE⟩)

/-- The explicit syntactic characterization in the proof of Theorem 13.3 (pp. 193-194): the UNCAF
axioms `sqAxioms` axiomatize `T_sq` relative to `T_csq`. -/
theorem claim_13_2_axiomatization :
    statusQuoRational.{u} = (theoryOf sqAxioms).inter statusQuoTheory := by
  refine theory_ext fun M => ⟨?_, ?_⟩
  · rintro ⟨X, hX, c, hc, hi⟩
    refine ⟨(theoryOf sqAxioms).iso_closed _ _ hi ?_, X, hX, c, trivial, hi⟩
    rw [claim_13_2_axioms_iff_no_cycle, ← claim_13_2_rationalizable_iff]
    exact hc
  · rintro ⟨hM, X, hX, c, -, hi⟩
    refine ⟨X, hX, c, ?_, hi⟩
    change StatusQuoRationalizable c
    rw [claim_13_2_rationalizable_iff, ← claim_13_2_axioms_iff_no_cycle]
    exact (theoryOf sqAxioms).iso_closed _ _ hi.symm hM

/-- **Theorem 13.3** (Chambers-Echenique, p. 193), corrected: the empirical content of status quo
rationalizable choice relative to the theory of choice with a status quo is the theory itself. -/
theorem theorem_13_3 : ecRel statusQuoTheory statusQuoRational.{u} = statusQuoRational :=
  (claim_13_1_relative_iff _ _ claim_13_2_subtheory).2 ⟨_, claim_13_2_axiomatization⟩

/-- A choice function with a status quo that always moves away from the status quo: with the two
alternatives `true` and `false` both feasible, the other one is chosen. -/
def switchChoice : StatusQuoChoice (ULift.{u} Bool) where
  problems := {p | p.1 = Set.univ}
  choice _ b := {a | a.down = !b.down}
  status_mem := by
    rintro E b h
    have hE : E = Set.univ := h
    rw [hE]
    trivial
  choice_nonempty _ b _ := ⟨⟨!b.down⟩, rfl⟩
  choice_subset := by
    rintro E b h a -
    have hE : E = Set.univ := h
    rw [hE]
    trivial

theorem switchChoice_not_rationalizable : ¬ StatusQuoRationalizable switchChoice.{u} := by
  rintro ⟨Q, R, hQ, -, hc⟩
  have h1 := hc Set.univ ⟨true⟩ rfl
  have h2 := hc Set.univ ⟨false⟩ rfl
  have m1 : (⟨false⟩ : ULift.{u} Bool) ∈ switchChoice.choice Set.univ ⟨true⟩ := rfl
  have m2 : (⟨true⟩ : ULift.{u} Bool) ∈ switchChoice.choice Set.univ ⟨false⟩ := rfl
  have n1 : (⟨true⟩ : ULift.{u} Bool) ∉ switchChoice.choice Set.univ ⟨true⟩ :=
    fun h => Bool.noConfusion (h : true = false)
  rw [h1] at m1 n1
  rw [h2] at m2
  refine n1 ⟨⟨hQ _, trivial⟩, ?_⟩
  rintro ⟨b | b⟩ -
  · exact m2.2 _ ⟨hQ _, trivial⟩
  · exact m2.2 _ ⟨m2.1.1, trivial⟩

/-- **Theorem 13.3 as printed is false** (p. 193): the empirical content of `T_sq` relative to
`T_csq` is not all of `T_csq`. -/
theorem theorem_13_3_printed_false :
    ecRel statusQuoTheory statusQuoRational.{u} ≠ statusQuoTheory := by
  rw [theorem_13_3, claim_13_2_axiomatization]
  intro h
  have h1 : statusQuoTheory.mem (sqStr switchChoice.{u}) :=
    ⟨_, inferInstance, switchChoice, trivial, Isomorphic.refl _⟩
  rw [← h] at h1
  have h2 := h1.1
  rw [claim_13_2_axioms_iff_no_cycle, ← claim_13_2_rationalizable_iff] at h2
  exact switchChoice_not_rationalizable h2

/-- In the proof of Theorem 13.3 (p. 194) the reference set is printed as the set of all
alternatives chosen under the status quo `d`. It need not contain `d`, as the definition of `T_sq`
requires, even for rationalizable choice; `d` must be added. -/
theorem claim_13_2_printed_reference_set : ∃ (c : StatusQuoChoice Bool) (d : Bool),
    StatusQuoRationalizable c ∧ (∃ E, (E, d) ∈ c.problems) ∧
      d ∉ {y | ∃ E, (E, d) ∈ c.problems ∧ y ∈ c.choice E d} := by
  refine ⟨⟨{p | p = (Set.univ, false)}, fun _ _ => {true}, ?_, fun _ _ _ => ⟨true, rfl⟩, ?_⟩,
    false, ⟨fun _ => Set.univ, fun a b => b ≤ a, fun _ => trivial,
      ⟨fun a b => le_total b a, fun a b c h1 h2 => h2.trans h1⟩, ?_⟩, ⟨Set.univ, rfl⟩, ?_⟩
  · rintro E b h
    cases h
    trivial
  · rintro E b h
    cases h
    exact fun _ _ => trivial
  · rintro E b h
    cases h
    ext a
    rcases a with _ | _
    · refine ⟨fun h => (by cases h), fun h => ?_⟩
      exact absurd (h.2 true ⟨trivial, trivial⟩) (by decide)
    · exact ⟨fun _ => ⟨⟨trivial, trivial⟩, fun y _ => Bool.le_true y⟩, fun _ => rfl⟩
  · rintro ⟨E, -, h⟩
    cases h

/-- The condition `xᵢ₊₁ ≠ yᵢ` in the definition of a cycle (p. 193) is not needed, and the
displayed axioms do not contain it: an element chosen under the status quo `z` is the status quo
itself or is revealed preferred to an element different from it. -/
theorem claim_13_2_cycle_condition (c : StatusQuoChoice X) {z x y : X} (h : c.Revealed z x y) :
    x = z ∨ ∃ y', x ≠ y' ∧ c.Revealed z x y' := by
  by_cases hx : x = z
  · exact Or.inl hx
  · obtain ⟨E, h1, h2, -, h4⟩ := h
    exact Or.inr ⟨z, hx, E, h1, h2, c.status_mem E z h1, h4⟩

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revealed preference tests from the theorem of the alternative

Chambers and Echenique, *Revealed Preference Theory*, Section 12.1 (pp. 175-180): the restated
Integer-Real Farkas Lemma, the linear system from the first-order conditions of the consumer,
and the derivation of acyclicity, congruence and the weak axiom from integer certificates.

The proofs from certificates follow the book: a certificate is a circulation on the graph of the
revealed preference comparisons, and a circulation yields a cycle through each of its arcs
(`circulation_cycle`).
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation Matrix

/-- **Lemma 1.13 as restated in Section 12.1** (Chambers-Echenique, pp. 175-176): for rational
vectors `Aᵢ`, there is a real `y` with `Aᵢ · y > 0` for all `i` iff `∑ zᵢ Aᵢ ≠ 0` for all vectors
`z ≠ 0` of nonnegative integers. It is the case without weak inequalities of Lemma 1.13. -/
theorem lemma_1_13_restated {M K : ℕ} (A : Fin M → Fin K → ℚ) :
    (∃ y : Fin K → ℝ, ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y) ↔
      ∀ z : Fin M → ℤ, (∀ i, 0 ≤ z i) → z ≠ 0 → (fun k => ∑ i, (z i : ℚ) * A i k) ≠ 0 := by
  have h := lemma_1_13 0 A
  simp only [Nat.not_lt_zero, false_implies, implies_true, true_and, Nat.zero_le, true_implies,
    Finset.filter_true] at h
  have hpos : ∀ z : Fin M → ℤ, (∀ i, 0 ≤ z i) → (0 < ∑ i, z i ↔ z ≠ 0) := by
    intro z hz
    rw [(Finset.sum_nonneg fun i _ => hz i).lt_iff_ne, ne_comm, not_iff_not,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz i]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => congrFun h i⟩
  rw [xor_iff_iff_not] at h
  rw [h]
  constructor
  · exact fun hn z hz hne h0 => hn ⟨z, hz, congrFun h0, (hpos z hz).2 hne⟩
  · rintro hn ⟨z, hz, h0, h1⟩
    exact hn z hz ((hpos z hz).1 h1) (funext h0)

/-- A single vector `z` shows that the system has no solution (p. 176), and no solution of the
existential system can exist together with it. -/
theorem claim_12_1_single_certificate {M K : ℕ} (A : Fin M → Fin K → ℚ) (z : Fin M → ℤ)
    (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) (h0 : (fun k => ∑ i, (z i : ℚ) * A i k) = 0) :
    ¬ ∃ y : Fin K → ℝ, ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y :=
  fun h => (lemma_1_13_restated A).1 h z hz hne h0

/-! ### First-order conditions (p. 177) -/

variable {κ : Type*} [Fintype κ]

/-- The first-order condition (12.1), p. 177: if `x`, with all coordinates positive, maximizes `u`
on the budget `{y ≥ 0 : p · y ≤ p · x}` with `p ≠ 0`, and `u` is differentiable at `x`, then the
gradient of `u` at `x` is `λ p` for some `λ ≥ 0`. -/
theorem claim_12_1_first_order_condition [DecidableEq κ] {u : (κ → ℝ) → ℝ} {x p : κ → ℝ}
    (hx : ∀ i, 0 < x i) (hp : p ≠ 0) (hd : DifferentiableAt ℝ u x)
    (hmax : ∀ y : κ → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (fun i => fderiv ℝ u x (Pi.single i 1)) = lam • p := by
  let B : Set (κ → ℝ) := {y | 0 ≤ y ∧ p ⬝ᵥ y ≤ p ⬝ᵥ x}
  have hB : Convex ℝ B := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ s t hs ht hst
    refine ⟨add_nonneg (smul_nonneg hs ha) (smul_nonneg ht hb), ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc s * (p ⬝ᵥ a) + t * (p ⬝ᵥ b) ≤ s * (p ⬝ᵥ x) + t * (p ⬝ᵥ x) :=
          add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)
      _ = p ⬝ᵥ x := by rw [← add_mul, hst, one_mul]
  have hxB : x ∈ B := ⟨fun i => (hx i).le, le_rfl⟩
  have hloc : IsLocalMaxOn u B x := Filter.eventually_inf_principal.2
    (Filter.Eventually.of_forall fun y hy => hmax y hy.1 hy.2)
  -- directions that do not raise expenditure do not raise utility
  have key : ∀ d : κ → ℝ, p ⬝ᵥ d ≤ 0 → fderiv ℝ u x d ≤ 0 := by
    intro d hpd
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 ≤ x i + ε * d i := by
      rw [Filter.eventually_all]
      intro i
      have hc : Filter.Tendsto (fun ε : ℝ => x i + ε * d i) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (x i + 0 * d i)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds (hx i))).mono fun _ h => h.le
    obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    have h2' : 0 < ε := h2
    have hy : x + ε • d ∈ B := by
      refine ⟨h1, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
    have h3 := hloc.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (hB.segment_subset hxB hy))
    rw [map_smul, smul_eq_mul] at h3
    exact nonpos_of_mul_nonpos_right h3 h2'
  have hpp : 0 < p ⬝ᵥ p := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hp ?_
    exact dotProduct_self_eq_zero.1 h.symm
  refine ⟨fderiv ℝ u x p / (p ⬝ᵥ p), div_nonneg ?_ hpp.le, ?_⟩
  · have := key (-p) (by rw [dotProduct_neg]; linarith)
    rw [map_neg] at this
    linarith
  · funext i
    let d : κ → ℝ := Pi.single i 1 - (p i / (p ⬝ᵥ p)) • p
    have hd0 : p ⬝ᵥ d = 0 := by
      simp only [d]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
        div_mul_cancel₀ _ hpp.ne', sub_self]
    have h1 := key d hd0.le
    have h2 := key (-d) (by rw [dotProduct_neg, hd0, neg_zero])
    rw [map_neg] at h2
    have h3 : fderiv ℝ u x d = 0 := by linarith
    simp only [d] at h3
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
    rw [h3, Pi.smul_apply, smul_eq_mul]
    ring

/-- The equality (12.1) needs a consumption bundle with positive coordinates: `u(x) = x₁` is
smooth and concave, `(1, 0)` maximizes it at prices `(1, 1)`, and the gradient `(1, 0)` is not a
multiple of the price vector. -/
theorem claim_12_1_first_order_corner : ∃ (u : (Fin 2 → ℝ) → ℝ) (x p : Fin 2 → ℝ),
    ConcaveOn ℝ Set.univ u ∧ Differentiable ℝ u ∧ (∀ i, 0 < p i) ∧ 0 ≤ x ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) ∧
        ¬ ∃ lam : ℝ, (fun i => fderiv ℝ u x (Pi.single i 1)) = lam • p := by
  have hf : ∀ x : Fin 2 → ℝ, HasFDerivAt (fun x : Fin 2 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    fun x => hasFDerivAt_apply 0 x
  refine ⟨fun x => x 0, ![1, 0], ![1, 1], ⟨convex_univ, fun a _ b _ s t _ _ _ => le_rfl⟩,
    fun x => (hf x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · intro y hy h
    have h1 : 0 ≤ y 1 := hy 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      mul_zero, add_zero, mul_one] at h
    change y 0 ≤ 1
    linarith
  · rintro ⟨lam, h⟩
    rw [(hf _).fderiv] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    linarith

/-- The linear system of Afriat's Theorem from (12.1) and (12.2), p. 177: if a concave and
differentiable `u` is maximized at each observed `xᵏ ≫ 0` on its budget, then `Uᵏ = u(xᵏ)` and the
multipliers `λᵏ ≥ 0` satisfy `Uˡ - Uᵏ ≤ λᵏ pᵏ · (xˡ - xᵏ)`. -/
theorem claim_12_1_afriat_system {ι : Type*} {u : (κ → ℝ) → ℝ} {x p : ι → κ → ℝ}
    (hu : ConcaveOn ℝ {y : κ → ℝ | 0 ≤ y} u) (hd : ∀ k, DifferentiableAt ℝ u (x k))
    (hx : ∀ k i, 0 < x k i) (hp : ∀ k, p k ≠ 0)
    (hmax : ∀ k, ∀ y : κ → ℝ, 0 ≤ y → p k ⬝ᵥ y ≤ p k ⬝ᵥ x k → u y ≤ u (x k)) :
    ∃ lam : ι → ℝ, (∀ k, 0 ≤ lam k) ∧
      ∀ k l, u (x l) - u (x k) ≤ lam k * (p k ⬝ᵥ (x l - x k)) := by
  classical
  choose lam h0 h1 using fun k => claim_12_1_first_order_condition (hx k) (hp k) (hd k) (hmax k)
  refine ⟨lam, h0, fun k l => ?_⟩
  have hint : x k ∈ interior {y : κ → ℝ | 0 ≤ y} := by
    rw [mem_interior_iff_mem_nhds]
    have : ∀ᶠ y in nhds (x k), ∀ i, 0 < y i := Filter.eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (x k)).eventually (lt_mem_nhds (hx k i))
    exact this.mono fun y hy i => (hy i).le
  have hmem : (fun i => fderiv ℝ u (x k) (Pi.single i 1)) ∈
      superdifferential {y : κ → ℝ | 0 ≤ y} u (x k) := by
    rw [claim_1_4_superdifferential_differentiable hu hint (hd k)]
    rfl
  rw [h1 k] at hmem
  have := hmem (x l) fun i => (hx l i).le
  rw [smul_dotProduct, smul_eq_mul] at this
  linarith

/-- The hypotheses of `claim_12_1_afriat_system` are satisfied by `u(x) = x₁ + x₂`, the prices
`(1, 1)` and the bundles `(1, 2)` and `(2, 1)`. -/
theorem claim_12_1_afriat_instance : ∃ (u : (Fin 2 → ℝ) → ℝ) (x p : Fin 2 → Fin 2 → ℝ),
    ConcaveOn ℝ {y : Fin 2 → ℝ | 0 ≤ y} u ∧ (∀ k, DifferentiableAt ℝ u (x k)) ∧
      (∀ k i, 0 < x k i) ∧ (∀ k, p k ≠ 0) ∧ x 0 ≠ x 1 ∧
        ∀ k, ∀ y : Fin 2 → ℝ, 0 ≤ y → p k ⬝ᵥ y ≤ p k ⬝ᵥ x k → u y ≤ u (x k) := by
  refine ⟨fun y => y 0 + y 1, ![![1, 2], ![2, 1]], fun _ _ => 1, ⟨convex_Ici 0, ?_⟩,
    fun k => by fun_prop, ?_, fun k h => one_ne_zero (congrFun h 0), ?_, ?_⟩
  · intro a _ b _ s t _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro k i
    fin_cases k <;> fin_cases i <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro k y _ h
    simpa [dotProduct, Fin.sum_univ_two] using h

/-! ### Circulations and cycles -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The row `1ₓ - 1_y` of the matrix `B` (p. 178). -/
def rankRow (x y : X) : X → ℚ := Pi.single x 1 - Pi.single y 1

theorem rankRow_dotProduct (x y : X) (u : X → ℚ) : u ⬝ᵥ rankRow x y = u x - u y := by
  unfold rankRow
  rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]

theorem rankRow_dotProduct_real (x y : X) (u : X → ℝ) :
    (fun k => (rankRow x y k : ℝ)) ⬝ᵥ u = u x - u y := by
  have : (fun k => (rankRow x y k : ℝ)) = Pi.single x 1 - Pi.single y 1 := by
    funext k
    simp only [rankRow, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [this, sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]

omit [Fintype X] in
/-- The argument of p. 179: nonnegative weights `w` on the arcs `src i → tgt i` with
`∑ wᵢ (1_{src i} - 1_{tgt i}) = 0` have, for every arc of positive weight, a path of arcs of
positive weight from its end back to its start. -/
theorem circulation_cycle [Finite X] {ι : Type*} [Fintype ι] (src tgt : ι → X) (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ a, ∑ i, w i * rankRow (src i) (tgt i) a = 0) (i₀ : ι)
    (h₀ : 0 < w i₀) :
    ReflTransGen (fun a b => ∃ i, 0 < w i ∧ src i = a ∧ tgt i = b) (tgt i₀) (src i₀) := by
  classical
  have := Fintype.ofFinite X
  let r : X → X → Prop := fun a b => ∃ i, 0 < w i ∧ src i = a ∧ tgt i = b
  let u : X → ℚ := fun a => if ReflTransGen r (tgt i₀) a then 1 else 0
  have h1 : ∑ i, w i * (u (tgt i) - u (src i)) = 0 := by
    have : ∑ a, u a * ∑ i, w i * rankRow (src i) (tgt i) a = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]
    simp_rw [Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := rankRow_dotProduct (src i) (tgt i) u
    unfold dotProduct at h2
    calc -(w i * (u (tgt i) - u (src i))) = w i * (u (src i) - u (tgt i)) := by ring
      _ = w i * ∑ a, u a * rankRow (src i) (tgt i) a := by rw [h2]
      _ = ∑ a, u a * (w i * rankRow (src i) (tgt i) a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ w i * (u (tgt i) - u (src i)) := by
    intro i _
    rcases (hw i).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]
    · refine mul_nonneg (hw i) (sub_nonneg.2 ?_)
      by_cases h3 : ReflTransGen r (tgt i₀) (src i)
      · have h4 : ReflTransGen r (tgt i₀) (tgt i) := h3.tail ⟨i, h2, rfl, rfl⟩
        simp [u, h3, h4]
      · simp only [u, h3, ↓reduceIte]
        split_ifs <;> simp
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h1 i₀ (Finset.mem_univ _)
  have h6 : u (tgt i₀) = 1 := by simp [u, ReflTransGen.refl]
  rcases mul_eq_zero.1 h5 with h7 | h7
  · exact absurd h7 h₀.ne'
  · by_contra h8
    have h9 : u (src i₀) = 0 := by
      have : ¬ ReflTransGen r (tgt i₀) (src i₀) := h8
      simp [u, this]
    rw [h6, h9] at h7
    norm_num at h7

open Classical in
/-- A certificate against a utility function (pp. 178-179): nonnegative integer weights on the
rows of the strict and of the weak comparisons, not all zero on the strict ones, whose weighted
sum of rows vanishes. -/
def RankCertificate (R P : X → X → Prop) : Prop :=
  ∃ (η : {e : X × X // P e.1 e.2} → ℕ) (μ : {e : X × X // R e.1 e.2} → ℕ), (∃ i, 0 < η i) ∧
    ∀ a, ∑ i, (η i : ℚ) * rankRow i.1.1 i.1.2 a + ∑ j, (μ j : ℚ) * rankRow j.1.1 j.1.2 a = 0

/-- The theorem of the alternative for utility functions (pp. 178-179): there is `u` with
`u(x) ≥ u(y)` for weak and `u(x) > u(y)` for strict comparisons iff there is no certificate. -/
theorem claim_12_1_utility_iff_no_certificate (R P : X → X → Prop) :
    (∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x) ↔
      ¬ RankCertificate R P := by
  classical
  have h := integer_alternative ℝ (fun i : {e : X × X // P e.1 e.2} => rankRow i.1.1 i.1.2)
    (fun j : {e : X × X // R e.1 e.2} => rankRow j.1.1 j.1.2) (fun l : Empty => l.elim)
  simp only [rankRow_dotProduct_real, sub_pos, sub_nonneg, IsEmpty.forall_iff, and_true,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  constructor
  · rintro ⟨u, hR, hP⟩ ⟨η, μ, h1, h2⟩
    refine h.1 ⟨u, fun i => hP _ _ i.2, fun j => hR _ _ j.2⟩ ⟨η, μ, fun l => l.elim, h1, ?_⟩
    intro a
    convert h2 a
  · intro hn
    obtain ⟨u, hP, hR⟩ := h.2 (by
      rintro ⟨η, μ, -, h1, h2⟩
      refine hn ⟨η, μ, h1, fun a => ?_⟩
      convert h2 a)
    exact ⟨u, fun x y hxy => hR ⟨(x, y), hxy⟩, fun x y hxy => hP ⟨(x, y), hxy⟩⟩

/-- A certificate is a cycle of revealed preference (p. 179): there is a certificate iff the order
pair is not acyclic. -/
theorem claim_12_1_certificate_iff_cycle {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    RankCertificate R P ↔ ¬ AcyclicPair R P := by
  classical
  constructor
  · rintro ⟨η, μ, ⟨i₀, hi₀⟩, h⟩ hac
    have h1 := circulation_cycle
      (Sum.elim (fun i : {e : X × X // P e.1 e.2} => i.1.1)
        fun j : {e : X × X // R e.1 e.2} => j.1.1)
      (Sum.elim (fun i => i.1.2) fun j => j.1.2)
      (Sum.elim (fun i => (η i : ℚ)) fun j => (μ j : ℚ)) (by
        rintro (i | j)
        · exact Nat.cast_nonneg _
        · exact Nat.cast_nonneg _) (fun a => by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        convert h a) (.inl i₀) (by
        simp only [Sum.elim_inl]
        exact_mod_cast hi₀)
    refine hac _ _ (ReflTransGen.mono ?_ _ _ h1) i₀.2
    rintro a b ⟨i | j, -, rfl, rfl⟩
    · exact hRP _ _ i.2
    · exact j.2
  · intro hac
    by_contra hn
    obtain ⟨u, hR, hP⟩ := (claim_12_1_utility_iff_no_certificate R P).2 hn
    have hmono : ∀ x y, ReflTransGen R x y → u y ≤ u x := by
      intro x y hxy
      induction hxy with
      | refl => exact le_rfl
      | tail _ h ih => exact (hR _ _ h).trans ih
    exact hac fun x y hxy hyx => absurd (hP y x hyx) (hmono x y hxy).not_gt

omit [Fintype X] [DecidableEq X] in
/-- The basic example (pp. 178-179): observed strict comparisons `≻` on a finite set have a
utility function iff `≻` has no cycles. -/
theorem claim_12_1_strict_utility [Finite X] (P : X → X → Prop) :
    (∃ u : X → ℝ, ∀ x y, P x y → u y < u x) ↔ AcyclicRel P := by
  classical
  have := Fintype.ofFinite X
  have h := (claim_12_1_utility_iff_no_certificate P P).trans
    (not_iff_not.2 (claim_12_1_certificate_iff_cycle (R := P) (P := P) fun _ _ h => h))
  rw [not_not] at h
  exact ⟨fun ⟨u, hu⟩ => h.1 ⟨u, fun x y hxy => (hu x y hxy).le, hu⟩,
    fun hP => (h.2 hP).imp fun u hu => hu.2⟩

omit [Fintype X] [DecidableEq X] in
/-- Weak and strict comparisons (p. 179): a utility function exists iff the pair is acyclic. -/
theorem claim_12_1_utility_iff_acyclic [Finite X] {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    (∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x) ↔ AcyclicPair R P := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_utility_iff_no_certificate, claim_12_1_certificate_iff_cycle hRP, not_not]

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.6 from certificates** (p. 179), for a finite set of alternatives: a preference
relation strongly rationalizes `c` iff a utility function respects the revealed preference pair,
iff `c` is congruent. -/
theorem claim_12_1_theorem_2_6 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, IsPreference R ∧ c.StronglyRationalizes R) ↔ ∃ u : X → ℝ,
      (∀ x y, c.Revealed x y → u y ≤ u x) ∧ ∀ x y, c.StrictlyRevealed x y → u y < u x) ∧
      ((∃ u : X → ℝ, (∀ x y, c.Revealed x y → u y ≤ u x) ∧
        ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔ c.Congruent) := by
  classical
  have := Fintype.ofFinite X
  have h := claim_12_1_utility_iff_acyclic c.revealed_isOrderPair
  exact ⟨(theorem_2_6 c).trans h.symm, h⟩

omit [Fintype X] [DecidableEq X] in
/-- The universal form of the test (p. 180): a utility function exists iff for all `x₁, …, x_L` it
is not the case that `xᵢ ≽ᶜ xᵢ₊₁` for `i < L` and `x_L ≻ᶜ x₁`. -/
theorem claim_12_1_universal_form [Finite X] (c : ChoiceFunction X) :
    (∃ u : X → ℝ, (∀ x y, c.Revealed x y → u y ≤ u x) ∧
      ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔
      ∀ (L : ℕ) (x : ℕ → X), 1 ≤ L → ¬ ((∀ i, i + 1 < L → c.Revealed (x i) (x (i + 1))) ∧
        c.StrictlyRevealed (x (L - 1)) (x 0)) := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_utility_iff_acyclic c.revealed_isOrderPair, claim_1_3_acyclic_iff_no_cycle]
  exact ⟨fun h L x hL hx => h ⟨L, x, hL, hx⟩, fun h ⟨L, x, hL, hx⟩ => h L x hL hx⟩

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.16 from certificates** (p. 180): satisficing by a preference relation is the
existence of `u` with `u(x) > u(y)` whenever `x ≻ᶜ y`, that is, the acyclicity of `≻ᶜ`. -/
theorem claim_12_1_theorem_2_16 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, IsPreference R ∧ c.SatisficingRationalizes R) ↔
      ∃ u : X → ℝ, ∀ x y, c.StrictlyRevealed x y → u y < u x) ∧
      ((∃ u : X → ℝ, ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔
        AcyclicRel c.StrictlyRevealed) := by
  classical
  have := Fintype.ofFinite X
  have h := claim_12_1_strict_utility c.StrictlyRevealed
  exact ⟨(theorem_2_16_preference_iff c).trans h.symm, h⟩

/-! ### Skew-symmetric functions on pairs -/

/-- The row `1_{(x, y)}` (p. 179). -/
def pairRow (x y : X) : X × X → ℚ := Pi.single (x, y) 1

theorem pairRow_dotProduct_real (x y : X) (φ : X × X → ℝ) :
    (fun k => (pairRow x y k : ℝ)) ⬝ᵥ φ = φ (x, y) := by
  have : (fun k => (pairRow x y k : ℝ)) = Pi.single (x, y) 1 := by
    funext k
    simp only [pairRow, Pi.single_apply]
    split_ifs <;> simp
  rw [this, single_dotProduct, one_mul]

open Classical in
/-- A certificate against a function `φ` with `φ(x, y) = -φ(y, x)` (p. 179): weights on the rows
`1_{(x,y)}` of the comparisons and on the rows `1_{(x,y)} + 1_{(y,x)}` of the equations. -/
def SkewCertificate (R P : X → X → Prop) : Prop :=
  ∃ (η : {e : X × X // P e.1 e.2} → ℕ) (μ : {e : X × X // R e.1 e.2} → ℕ) (ν : X × X → ℤ),
    (∃ i, 0 < η i) ∧ ∀ a, ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 a +
      ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a +
        ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) a = 0

/-- The theorem of the alternative for the system of p. 179. -/
theorem claim_12_1_skew_iff_no_certificate (R P : X → X → Prop) :
    (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ (∀ x y, R x y → 0 ≤ φ (x, y)) ∧
      ∀ x y, P x y → 0 < φ (x, y)) ↔ ¬ SkewCertificate R P := by
  classical
  have h := integer_alternative ℝ (fun i : {e : X × X // P e.1 e.2} => pairRow i.1.1 i.1.2)
    (fun j : {e : X × X // R e.1 e.2} => pairRow j.1.1 j.1.2)
    (fun l : X × X => pairRow l.1 l.2 + pairRow l.2 l.1)
  have h3 : ∀ (l : X × X) (φ : X × X → ℝ),
      (fun k => (((pairRow l.1 l.2 + pairRow l.2 l.1) k : ℚ) : ℝ)) ⬝ᵥ φ =
        φ (l.1, l.2) + φ (l.2, l.1) := by
    intro l φ
    have : (fun k => (((pairRow l.1 l.2 + pairRow l.2 l.1) k : ℚ) : ℝ)) =
        (fun k => (pairRow l.1 l.2 k : ℝ)) + fun k => (pairRow l.2 l.1 k : ℝ) := by
      funext k
      simp
    rw [this, add_dotProduct, pairRow_dotProduct_real, pairRow_dotProduct_real]
  simp only [pairRow_dotProduct_real, h3] at h
  constructor
  · rintro ⟨φ, hs, hR, hP⟩ ⟨η, μ, ν, h1, h2⟩
    refine h.1 ⟨φ, fun i => hP _ _ i.2, fun j => hR _ _ j.2, fun l => ?_⟩ ⟨η, μ, ν, h1, ?_⟩
    · rw [hs, neg_add_cancel]
    · intro a
      convert h2 a
  · intro hn
    obtain ⟨φ, hP, hR, hs⟩ := h.2 (by
      rintro ⟨η, μ, ν, h1, h2⟩
      refine hn ⟨η, μ, ν, h1, fun a => ?_⟩
      convert h2 a)
    exact ⟨φ, fun x y => eq_neg_of_add_eq_zero_left (hs (x, y)),
      fun x y hxy => hR ⟨(x, y), hxy⟩, fun x y hxy => hP ⟨(x, y), hxy⟩⟩

omit [Fintype X] in
/-- The weights of a family of comparisons add up, at a pair `a`, to a nonnegative number that is
positive only if `a` is one of the comparisons. -/
theorem pairWeight_facts {R : X → X → Prop} [Fintype {e : X × X // R e.1 e.2}]
    (μ : {e : X × X // R e.1 e.2} → ℕ) (a : X × X) :
    0 ≤ ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a ∧
      (0 < ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a → R a.1 a.2) ∧
        ∀ j, j.1 = a → 0 < μ j → 0 < ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a := by
  have hnn : ∀ j ∈ Finset.univ, (0 : ℚ) ≤ (μ j : ℚ) * pairRow j.1.1 j.1.2 a := by
    intro j _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    unfold pairRow
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨Finset.sum_nonneg hnn, fun h => ?_, fun j hj hpos => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have h1 : pairRow j.1.1 j.1.2 a ≠ 0 := right_ne_zero_of_mul hj
    unfold pairRow at h1
    rw [Pi.single_apply] at h1
    have h2 : a = (j.1.1, j.1.2) := by
      by_contra hne
      simp [hne] at h1
    rw [h2]
    exact j.2
  · refine Finset.sum_pos' hnn ⟨j, Finset.mem_univ _, ?_⟩
    have : pairRow j.1.1 j.1.2 a = 1 := by
      unfold pairRow
      rw [← hj, Pi.single_eq_same]
    rw [this, mul_one]
    exact_mod_cast hpos

/-- A certificate is a violation of the weak axiom (p. 179): there is a certificate iff the order
pair is not asymmetric. -/
theorem claim_12_1_skew_certificate_iff {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    SkewCertificate R P ↔ ¬ AsymmetricPair R P := by
  classical
  constructor
  · rintro ⟨η, μ, ν, ⟨i₀, hi₀⟩, h⟩ has
    have hν : ∀ x y : X, ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (x, y) =
        ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (y, x) := by
      intro x y
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [Pi.add_apply, pairRow, Pi.single_apply, Prod.mk.injEq]
      rw [add_comm]
      simp only [and_comm]
    have h1 := h (i₀.1.1, i₀.1.2)
    have h2 := h (i₀.1.2, i₀.1.1)
    have p1 := (pairWeight_facts η (i₀.1.1, i₀.1.2)).2.2 i₀ rfl hi₀
    have p2 := (pairWeight_facts μ (i₀.1.1, i₀.1.2)).1
    have p3 := pairWeight_facts η (i₀.1.2, i₀.1.1)
    have p4 := pairWeight_facts μ (i₀.1.2, i₀.1.1)
    rw [hν] at h1
    refine has _ _ i₀.2 ?_
    by_contra hn
    have q3 := not_lt.1 fun h' => hn (hRP _ _ (p3.2.1 h'))
    have q4 := not_lt.1 fun h' => hn (p4.2.1 h')
    have h1' : ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 (i₀.1.1, i₀.1.2) +
        ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 (i₀.1.1, i₀.1.2) +
          ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (i₀.1.2, i₀.1.1) = 0 := by
      convert h1
    have h2' : ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 (i₀.1.2, i₀.1.1) +
        ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 (i₀.1.2, i₀.1.1) +
          ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (i₀.1.2, i₀.1.1) = 0 := by
      convert h2
    linarith
  · intro has
    by_contra hn
    obtain ⟨φ, hs, hR, hP⟩ := (claim_12_1_skew_iff_no_certificate R P).2 hn
    refine has fun x y hxy hyx => ?_
    have h1 := hP x y hxy
    have h2 := hR y x hyx
    rw [hs] at h1
    linarith

omit [Fintype X] [DecidableEq X] in
/-- The system of p. 179 is solvable iff the pair is asymmetric. -/
theorem claim_12_1_skew_iff_asymmetric [Finite X] {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ (∀ x y, R x y → 0 ≤ φ (x, y)) ∧
      ∀ x y, P x y → 0 < φ (x, y)) ↔ AsymmetricPair R P := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_skew_iff_no_certificate, claim_12_1_skew_certificate_iff hRP, not_not]

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.8 from certificates** (p. 179), for a finite set of alternatives: the system for
`φ` is solvable iff `c` satisfies the weak axiom, iff a complete relation that respects the
strict revealed comparisons strongly rationalizes `c`. -/
theorem claim_12_1_theorem_2_8 [Finite X] (c : ChoiceFunction X) :
    ((∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
      (∀ x y, c.Revealed x y → 0 ≤ φ (x, y)) ∧ ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔
        c.WeakAxiom) ∧
      (c.WeakAxiom ↔ ∃ R : X → X → Prop, CompleteRel R ∧ c.StronglyRationalizes R ∧
        ∀ x y, c.StrictlyRevealed x y → StrictPart R x y) := by
  classical
  have := Fintype.ofFinite X
  refine ⟨(claim_12_1_skew_iff_asymmetric c.revealed_isOrderPair).trans ?_, theorem_2_8 c⟩
  exact ⟨fun h x y hxy hyx => h y x hyx hxy, fun h x y hxy hyx => h y x hyx hxy⟩

omit [Fintype X] [DecidableEq X] in
/-- The interpretation of `φ` (p. 179): the complete binary relations are exactly the relations
`φ(x, y) ≥ 0` for functions with `φ(x, y) = -φ(y, x)`. -/
theorem claim_12_1_skew_represents (R : X → X → Prop) : CompleteRel R ↔
    ∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ ∀ x y, R x y ↔ 0 ≤ φ (x, y) := by
  classical
  constructor
  · intro hR
    refine ⟨fun e => (if R e.1 e.2 then 1 else 0) - if R e.2 e.1 then 1 else 0,
      fun x y => by ring, fun x y => ?_⟩
    have := hR x y
    by_cases h1 : R x y
    · by_cases h2 : R y x <;> simp [h1, h2]
    · have h2 : R y x := this.resolve_left h1
      simp [h1, h2]
  · rintro ⟨φ, hs, hφ⟩ x y
    rw [hφ, hφ, hs y x]
    rcases le_total 0 (φ (x, y)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.17 from certificates** (p. 180): satisficing by a complete relation is the
existence of `φ` with `φ(x, y) > 0` whenever `x ≻ᶜ y`, that is, the weakened weak axiom. -/
theorem claim_12_1_theorem_2_17 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, CompleteRel R ∧ c.SatisficingRationalizes R) ↔
      ∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
        ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ∧
      ((∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
        ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔ c.WeakenedWeakAxiom) := by
  classical
  have := Fintype.ofFinite X
  have h : (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
      ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔ c.WeakenedWeakAxiom := by
    refine Iff.trans ?_ (claim_12_1_skew_iff_asymmetric (R := c.StrictlyRevealed)
      (P := c.StrictlyRevealed) fun _ _ h => h)
    exact exists_congr fun φ => and_congr_right fun _ =>
      ⟨fun h => ⟨fun x y hxy => (h x y hxy).le, h⟩, fun h => h.2⟩
  exact ⟨(theorem_2_17 c).trans h.symm, h⟩

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A revealed preference test for the Cournot model

Chambers and Echenique, *Revealed Preference Theory*, Section 12.1.1 (pp. 177-178). Quantities
`qᵢᵏ` and prices `pᵏ` are observed. The book claims that the data are Cournot rationalizable iff
there are numbers `δᵢᵏ` with `(δⱼᵏ - pᵏ) / qⱼᵏ = (δᵢᵏ - pᵏ) / qᵢᵏ < 0` (display (12.3)) and a
monotonicity condition in the quantities.

* The book defines rationalizability with one inverse demand function for all observations. Then
  the test is necessary (`claim_12_1_cournot_necessary`) but not sufficient
  (`claim_12_1_cournot_printed_false`). Demand must be allowed to vary with the observation.
* The printed monotonicity condition "`qᵢᵏ < qᵢˡ` implies `δᵢᵏ < δⱼᵏ`" has a wrong index and is
  not necessary (`claim_12_1_cournot_index_printed_false`); it must compare `δᵢᵏ` with `δᵢˡ`. For
  the existence of the numbers it does not matter whether that comparison is weak or strict
  (`claim_12_1_cournot_strict_iff_weak`).
* With demand varying, prices that are nonnegative functions of output, and nondecreasing costs,
  the test with `δᵢᵏ ≥ 0` is exact (`claim_12_1_cournot`). If the inverse demand functions may
  take negative values, the test without a sign condition is exact for convex costs
  (`claim_12_1_cournot_real_prices`). For nonnegative prices and convex costs that may decrease,
  the test without a sign condition is not sufficient (`claim_12_1_cournot_sign_needed`).

Observed quantities are assumed to be positive, as (12.3) divides by them, and inverse demand has
a negative derivative, as the book uses in (12.3).
-/

namespace CE.EmpiricalContent

open CE.Foundations

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- An inverse demand function on `ℝ₊` (p. 177): smooth and decreasing, with a negative
derivative. -/
structure IsInverseDemand (P : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ici 0)
  anti : StrictAntiOn P (Set.Ici 0)
  deriv_neg : ∀ Q, 0 < Q → deriv P Q < 0

/-- A cost function on `ℝ₊` (p. 177): convex, with `c(0) = 0`. -/
structure IsConvexCost (c : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Ici 0) c
  zero : c 0 = 0

/-- `q i` maximizes the profit of firm `i` over all quantities `y ≥ 0`, given the quantities of
the other firms (p. 177). -/
def MaximizesProfit (c : ℝ → ℝ) (P : ℝ → ℝ) (q : ι → ℝ) (i : ι) : Prop :=
  ∀ y, 0 ≤ y → y * P (∑ j, Function.update q i y j) - c y ≤ q i * P (∑ j, q j) - c (q i)

/-- The data are **Cournot rationalizable** as defined on p. 177: convex cost functions and one
inverse demand function with nonnegative prices. -/
def CournotRationalizable (q : K → ι → ℝ) (p : K → ℝ) : Prop :=
  ∃ (c : ι → ℝ → ℝ) (P : ℝ → ℝ), (∀ i, IsConvexCost (c i)) ∧ IsInverseDemand P ∧
    (∀ Q, 0 ≤ Q → 0 ≤ P Q) ∧ ∀ k, P (∑ j, q k j) = p k ∧ ∀ i, MaximizesProfit (c i) P (q k) i

/-- The same with an inverse demand function for every observation. The conditions `CostOK` on
costs and `PriceOK` on inverse demand functions are added to those of p. 177. -/
def CournotVarying (CostOK PriceOK : (ℝ → ℝ) → Prop) (q : K → ι → ℝ) (p : K → ℝ) : Prop :=
  ∃ (c : ι → ℝ → ℝ) (P : K → ℝ → ℝ), (∀ i, IsConvexCost (c i) ∧ CostOK (c i)) ∧
    (∀ k, IsInverseDemand (P k) ∧ PriceOK (P k)) ∧
      ∀ k, P k (∑ j, q k j) = p k ∧ ∀ i, MaximizesProfit (c i) (P k) (q k) i

/-- Prices are nonnegative. -/
def NonnegPrice (P : ℝ → ℝ) : Prop := ∀ Q, 0 ≤ Q → 0 ≤ P Q

/-- Costs do not decrease with output. -/
def MonotoneCost (c : ℝ → ℝ) : Prop := MonotoneOn c (Set.Ici 0)

/-- Display (12.3), p. 178. -/
def MarginalCostEquations (q : K → ι → ℝ) (p : K → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ k i j, (δ k j - p k) / q k j = (δ k i - p k) / q k i ∧ (δ k i - p k) / q k i < 0

/-- Marginal costs are weakly increasing in the quantities of the firm. -/
def MarginalCostMonotone (q : K → ι → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ i k l, q k i < q l i → δ k i ≤ δ l i

/-- Marginal costs are strictly increasing in the quantities of the firm. -/
def MarginalCostStrict (q : K → ι → ℝ) (δ : K → ι → ℝ) : Prop :=
  ∀ i k l, q k i < q l i → δ k i < δ l i

omit [Fintype ι] [DecidableEq ι] in
/-- The solutions of (12.3) are `δᵢᵏ = pᵏ - sᵏ qᵢᵏ` with `sᵏ > 0`, the slopes of demand. -/
theorem marginalCost_slopes {q : K → ι → ℝ} {p : K → ℝ} {δ : K → ι → ℝ}
    (hq : ∀ k i, 0 < q k i) (h : MarginalCostEquations q p δ) :
    ∃ s : K → ℝ, (∀ k, 0 < s k) ∧ ∀ k i, δ k i = p k - s k * q k i := by
  have : ∀ k, ∃ s : ℝ, 0 < s ∧ ∀ i, δ k i = p k - s * q k i := by
    intro k
    rcases isEmpty_or_nonempty ι with he | ⟨⟨i₀⟩⟩
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · refine ⟨-((δ k i₀ - p k) / q k i₀), neg_pos.2 (h k i₀ i₀).2, fun i => ?_⟩
      have h1 := (h k i₀ i).1
      rw [← h1]
      have := (hq k i).ne'
      field_simp
      ring
  choose s h1 h2 using this
  exact ⟨s, h1, h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem marginalCost_of_slopes {q : K → ι → ℝ} {p : K → ℝ} (hq : ∀ k i, 0 < q k i) {s : K → ℝ}
    (hs : ∀ k, 0 < s k) : MarginalCostEquations q p fun k i => p k - s k * q k i := by
  have : ∀ k i, (p k - s k * q k i - p k) / q k i = -s k := by
    intro k i
    have := (hq k i).ne'
    field_simp
    ring
  exact fun k i j => ⟨by rw [this, this], by rw [this]; exact neg_neg_of_pos (hs k)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- For the existence of the numbers `δᵢᵏ` it does not matter whether marginal costs are required
to be weakly or strictly increasing: all slopes of demand can be lowered a little. -/
theorem claim_12_1_cournot_strict_iff_weak [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) :
    (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ) ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostStrict q δ := by
  constructor
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ k, ε < s k := by
      rcases isEmpty_or_nonempty K with he | hne
      · exact ⟨1, one_pos, fun k => he.elim k⟩
      · obtain ⟨k₀, hk₀⟩ := Finite.exists_min s
        exact ⟨s k₀ / 2, half_pos (hs k₀), fun k => (half_lt_self (hs k₀)).trans_le (hk₀ k)⟩
    refine ⟨_, marginalCost_of_slopes hq (s := fun k => s k - ε) fun k => sub_pos.2 (hεs k),
      fun i k l hkl => ?_⟩
    have h3 := h2 i k l hkl
    rw [hδ, hδ] at h3
    nlinarith
  · rintro ⟨δ, h1, h2⟩
    exact ⟨δ, h1, fun i k l h => (h2 i k l h).le⟩

omit [DecidableEq ι] in
theorem update_total [DecidableEq ι] (q : ι → ℝ) (i : ι) (y : ℝ) :
    ∑ j, Function.update q i y j = ∑ j, q j + (y - q i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ q (Finset.mem_univ i)]
  ring

/-! ### Necessity -/

/-- The first-order condition (p. 178): at a profit-maximizing quantity `q i > 0`, the number
`δ = qᵢ P'(Q) + P(Q)` is a subgradient of the convex cost function at `q i`. -/
theorem cournot_subgradient {c P : ℝ → ℝ} {q : ι → ℝ} {i : ι} (hc : IsConvexCost c)
    (hq : ∀ j, 0 < q j) (hP : IsInverseDemand P) (h : MaximizesProfit c P q i) {y : ℝ}
    (hy : 0 ≤ y) :
    c (q i) + (q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i) ≤ c y := by
  have hQ : 0 < ∑ j, q j := Finset.sum_pos (fun j _ => hq j) ⟨i, Finset.mem_univ i⟩
  have hdP : HasDerivAt P (deriv P (∑ j, q j)) (∑ j, q j) :=
    ((hP.smooth.contDiffAt (Ici_mem_nhds hQ)).differentiableAt (by simp)).hasDerivAt
  -- revenue along the segment from `q i` to `y`
  let R : ℝ → ℝ := fun θ => (q i + θ * (y - q i)) * P (∑ j, q j + θ * (y - q i))
  have hR : HasDerivAt R ((q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => q i + θ * (y - q i)) (y - q i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - q i)).const_add (q i)
    have h2 : HasDerivAt (fun θ : ℝ => ∑ j, q j + θ * (y - q i)) (y - q i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - q i)).const_add (∑ j, q j)
    have h3 : HasDerivAt (fun θ : ℝ => P (∑ j, q j + θ * (y - q i)))
        (deriv P (∑ j, q j) * (y - q i)) 0 := by
      have hdP' : HasDerivAt P (deriv P (∑ j, q j)) (∑ j, q j + 0 * (y - q i)) := by
        simpa using hdP
      exact hdP'.comp (0 : ℝ) h2
    have h4 := h1.mul h3
    convert h4 using 1
    simp only [zero_mul, add_zero]
    ring
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hR).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun θ (hθ : θ ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hθ : θ ≠ 0)))
  have hle : (q i * deriv P (∑ j, q j) + P (∑ j, q j)) * (y - q i) ≤ c y - c (q i) := by
    refine le_of_tendsto hslope ?_
    have hev : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT one_pos
    refine Filter.mem_of_superset hev fun θ hθ => ?_
    have hθ0 : 0 < θ := hθ.1
    have hpt : 0 ≤ q i + θ * (y - q i) := by
      have : q i + θ * (y - q i) = (1 - θ) * q i + θ * y := by ring
      rw [this]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) (hq i).le) (mul_nonneg hθ0.le hy)
    have h1 := h _ hpt
    rw [update_total] at h1
    have h2 : c (q i + θ * (y - q i)) ≤ (1 - θ) * c (q i) + θ * c y := by
      have := hc.convex.2 (Set.mem_Ici.2 (hq i).le) (Set.mem_Ici.2 hy) (sub_nonneg.2 hθ.2)
        hθ0.le (by ring)
      simp only [smul_eq_mul] at this
      have h5 : (1 - θ) * q i + θ * y = q i + θ * (y - q i) := by ring
      rwa [h5] at this
    change slope R 0 θ ≤ _
    rw [slope_def_field, sub_zero, div_le_iff₀ hθ0]
    have e1 : R 0 = q i * P (∑ j, q j) := by simp [R]
    have e2 : R θ = (q i + θ * (y - q i)) * P (∑ j, q j + θ * (y - q i)) := rfl
    rw [e1, e2]
    have e3 : ∑ j, q j + (q i + θ * (y - q i) - q i) = ∑ j, q j + θ * (y - q i) := by ring
    rw [e3] at h1
    linarith
  linarith

/-- The necessity of the test with weakly increasing marginal costs (p. 178), for demand that may
vary with the observation. If costs do not decrease the numbers are nonnegative. -/
theorem cournot_necessity {CostOK PriceOK : (ℝ → ℝ) → Prop} {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) (h : CournotVarying CostOK PriceOK q p) :
    ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ ∧
      ((∀ c, CostOK c → MonotoneCost c) → ∀ k i, 0 ≤ δ k i) := by
  obtain ⟨c, P, hc, hP, h⟩ := h
  let s : K → ℝ := fun k => -deriv (P k) (∑ j, q k j)
  have hδ : ∀ k i y, 0 ≤ y → c i (q k i) + (p k - s k * q k i) * (y - q k i) ≤ c i y := by
    intro k i y hy
    have := cournot_subgradient (hc i).1 (hq k) (hP k).1 ((h k).2 i) hy
    rw [(h k).1] at this
    calc _ = c i (q k i) + (q k i * deriv (P k) (∑ j, q k j) + p k) * (y - q k i) := by
          simp only [s]
          ring
      _ ≤ _ := this
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨fun _ _ => 0, fun _ i => he.elim i, fun i => he.elim i, fun _ _ i => he.elim i⟩
  have hs : ∀ k, 0 < s k := fun k =>
    neg_pos.2 ((hP k).1.deriv_neg _ (Finset.sum_pos (fun j _ => hq k j) Finset.univ_nonempty))
  refine ⟨_, marginalCost_of_slopes hq hs, fun i k l hkl => ?_, fun hm k i => ?_⟩
  · have h1 := hδ k i (q l i) (hq l i).le
    have h2 := hδ l i (q k i) (hq k i).le
    nlinarith
  · have h1 := hδ k i 0 le_rfl
    have h2 := hm _ (hc i).2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hq k i).le) (hq k i).le
    by_contra hn
    nlinarith [hq k i, not_le.1 hn]

/-- With one inverse demand function, as in the definition on p. 177, the test is necessary. -/
theorem claim_12_1_cournot_necessary {q : K → ι → ℝ} {p : K → ℝ} (hq : ∀ k i, 0 < q k i)
    (h : CournotRationalizable q p) :
    ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ := by
  obtain ⟨c, P, hc, hP, h0, h⟩ := h
  obtain ⟨δ, h1, h2, -⟩ := cournot_necessity (CostOK := fun _ => True) (PriceOK := NonnegPrice) hq
    ⟨c, fun _ => P, fun i => ⟨hc i, trivial⟩, fun _ => ⟨hP, h0⟩, h⟩
  exact ⟨δ, h1, h2⟩

/-! ### Cost functions from marginal costs -/

/-- Finitely many weakly increasing marginal costs are subgradients of a convex function. -/
theorem exists_cost_values [Finite K] (q δ : K → ℝ) (h : ∀ k l, q k < q l → δ k ≤ δ l) :
    ∃ U : K → ℝ, ∀ k l, U k + δ k * (q l - q k) ≤ U l := by
  rcases isEmpty_or_nonempty K with he | hne
  · exact ⟨fun _ => 0, fun k => he.elim k⟩
  let ρ : (Unit → ℝ) → Set (Unit → ℝ) := fun x => {z | ∃ k, x = (fun _ => q k) ∧ z = fun _ => -δ k}
  have hcm : CyclicallyMonotone Set.univ ρ := by
    rw [claim_1_4_one_dimension]
    rintro _ - _ - _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
    simp only [dotProduct, Finset.univ_unique, Pi.sub_apply, Finset.sum_singleton]
    rcases lt_trichotomy (q k) (q l) with h1 | h1 | h1
    · nlinarith [h k l h1]
    · rw [h1]
      simp
    · nlinarith [h l k h1]
  have hfin : {x ∈ (Set.univ : Set (Unit → ℝ)) | (ρ x).Nonempty}.Finite := by
    refine (Set.finite_range fun k => (fun _ => q k : Unit → ℝ)).subset ?_
    rintro x ⟨-, z, k, rfl, -⟩
    exact ⟨k, rfl⟩
  have hfin2 : (⋃ x ∈ (Set.univ : Set (Unit → ℝ)), ρ x).Finite := by
    refine (Set.finite_range fun k => (fun _ => -δ k : Unit → ℝ)).subset ?_
    intro z hz
    simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hz
    obtain ⟨x, k, -, rfl⟩ := hz
    exact ⟨k, rfl⟩
  have hne2 : (⋃ x ∈ (Set.univ : Set (Unit → ℝ)), ρ x).Nonempty := by
    obtain ⟨k⟩ := hne
    refine ⟨fun _ => -δ k, ?_⟩
    simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun _ => q k, k, rfl, rfl⟩
  obtain ⟨u, hu⟩ := ((theorem_1_9 Set.univ_nonempty (Or.inr ⟨hfin, hne2, hfin2⟩)).out 1 2).1 hcm
  refine ⟨fun k => -u fun _ => q k, fun k l => ?_⟩
  have := hu (fun _ => q k) trivial (fun _ => q l) trivial (fun _ => -δ k) ⟨k, rfl, rfl⟩
  simp only [dotProduct, Finset.univ_unique, Pi.sub_apply, Finset.sum_singleton] at this
  linarith

/-- A convex cost function with prescribed subgradients at the observed quantities. It is
nondecreasing if they are nonnegative. -/
theorem exists_cost_function [Finite K] (q δ : K → ℝ) (h : ∀ k l, q k < q l → δ k ≤ δ l) :
    ∃ c : ℝ → ℝ, IsConvexCost c ∧ (∀ k y, c (q k) + δ k * (y - q k) ≤ c y) ∧
      ((∀ k, 0 ≤ δ k) → MonotoneCost c) := by
  rcases isEmpty_or_nonempty K with he | hne
  · exact ⟨fun _ => 0, ⟨convexOn_const 0 (convex_Ici 0), rfl⟩, fun k => he.elim k,
      fun _ => monotoneOn_const⟩
  have := Fintype.ofFinite K
  obtain ⟨U, hU⟩ := exists_cost_values q δ h
  have hK : (Finset.univ : Finset K).Nonempty := Finset.univ_nonempty
  let g : ℝ → ℝ := fun y => Finset.univ.sup' hK fun k => U k + δ k * (y - q k)
  have hle : ∀ k y, U k + δ k * (y - q k) ≤ g y := fun k y =>
    Finset.le_sup' (fun k => U k + δ k * (y - q k)) (Finset.mem_univ k)
  have hg : ∀ k, g (q k) = U k := fun k => le_antisymm
    (Finset.sup'_le hK _ fun l _ => hU l k) (by simpa using hle k (q k))
  refine ⟨fun y => g y - g 0, ⟨⟨convex_Ici 0, ?_⟩, sub_self _⟩, fun k y => ?_, fun hδ => ?_⟩
  · intro a _ b _ s t hs ht hst
    have : g (s • a + t • b) ≤ s * g a + t * g b := by
      refine Finset.sup'_le hK _ fun k _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hle k a) hs
      have h2 := mul_le_mul_of_nonneg_left (hle k b) ht
      have h3 : U k + δ k * (s • a + t • b - q k) =
          s * (U k + δ k * (a - q k)) + t * (U k + δ k * (b - q k)) := by
        have : t = 1 - s := by linarith
        subst this
        simp only [smul_eq_mul]
        ring
      rw [h3]
      exact add_le_add h1 h2
    simp only [smul_eq_mul] at this ⊢
    have h4 : s * (g a - g 0) + t * (g b - g 0) = s * g a + t * g b - (s + t) * g 0 := by ring
    rw [h4, hst, one_mul]
    linarith
  · have h1 := hle k y
    have h2 := hg k
    change g (q k) - g 0 + δ k * (y - q k) ≤ g y - g 0
    linarith
  · intro a _ b _ hab
    refine sub_le_sub_right (Finset.sup'_le hK _ fun k _ => ?_) _
    refine le_trans ?_ (hle k b)
    have := mul_le_mul_of_nonneg_left hab (hδ k)
    linarith

/-! ### Inverse demand functions -/

/-- Linear inverse demand through an observation makes the observed quantity optimal. -/
theorem linear_demand {p s Q : ℝ} (hs : 0 < s) :
    IsInverseDemand (fun Z => p - s * (Z - Q)) ∧ ∀ y z : ℝ,
      y * (p - s * (y - z)) ≤ z * p + (p - s * z) * (y - z) := by
  refine ⟨⟨by fun_prop, fun a _ b _ hab => ?_, fun Z _ => ?_⟩, fun y z => ?_⟩
  · change p - s * (b - Q) < p - s * (a - Q)
    nlinarith
  · have : HasDerivAt (fun Z => p - s * (Z - Q)) (-s) Z := by
      simpa using (((hasDerivAt_id Z).sub_const Q).const_mul s).const_sub p
    rw [this.deriv]
    linarith
  · nlinarith [mul_nonneg hs.le (sq_nonneg (y - z))]

/-- Exponential inverse demand through an observation is positive everywhere, and makes the
observed quantity `z` optimal if the marginal revenue `p - s z` is nonnegative. -/
theorem exponential_demand {p s Q : ℝ} (hs : 0 < s) (hp : 0 < p) :
    IsInverseDemand (fun Z => p * Real.exp (-(s / p * (Z - Q)))) ∧
      (∀ Z, 0 < p * Real.exp (-(s / p * (Z - Q)))) ∧
        ∀ y z : ℝ, 0 ≤ y → 0 < z → 0 ≤ p - s * z →
          y * (p * Real.exp (-(s / p * (y - z)))) ≤ z * p + (p - s * z) * (y - z) := by
  have hsp : 0 < s / p := div_pos hs hp
  refine ⟨⟨by fun_prop, fun a _ b _ hab => ?_, fun Z _ => ?_⟩, fun Z => by positivity,
    fun y z hy hz hz' => ?_⟩
  · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg ?_)) hp
    exact mul_lt_mul_of_pos_left (by linarith) hsp
  · have h1 : HasDerivAt (fun Z => -(s / p * (Z - Q))) (-(s / p)) Z := by
      have h2 := (((hasDerivAt_id Z).sub_const Q).const_mul (s / p)).neg
      rw [mul_one] at h2
      exact h2
    rw [(h1.exp.const_mul p).deriv]
    have := mul_pos hp (mul_pos (Real.exp_pos (-(s / p * (Z - Q)))) hsp)
    linarith
  · rcases hy.eq_or_lt with rfl | hy
    · rw [zero_mul]
      nlinarith [mul_pos hs (mul_pos hz hz)]
    · -- `1 + t ≤ exp t` for `t = (s / p) (y - z) > -1`
      have hsz : s * z ≤ p := by linarith
      have h1 : 0 < p + s * (y - z) := by nlinarith [mul_pos hs hy]
      have h2 := Real.add_one_le_exp (s / p * (y - z))
      have h3 : p + s * (y - z) ≤ p * Real.exp (s / p * (y - z)) := by
        calc p + s * (y - z) = p * (s / p * (y - z) + 1) := by
              field_simp
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hp.le
      rw [Real.exp_neg, ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _)]
      have h4 : z * p + (p - s * z) * (y - z) = y * p - s * z * (y - z) := by ring
      rw [h4]
      -- it suffices to compare with the lower bound of the exponential
      have h5 : 0 ≤ y * p - s * z * (y - z) := by nlinarith [mul_pos hs (mul_pos hz hz)]
      have h6 : y * p * p ≤ (y * p - s * z * (y - z)) * (p + s * (y - z)) := by
        have : (y * p - s * z * (y - z)) * (p + s * (y - z)) - y * p * p =
            s * (y - z) ^ 2 * (p - s * z) := by ring
        have h7 : 0 ≤ s * (y - z) ^ 2 * (p - s * z) :=
          mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) hz'
        linarith
      have h8 := mul_le_mul_of_nonneg_left h3 h5
      have h9 : y * p * p ≤ (y * p - s * z * (y - z)) * Real.exp (s / p * (y - z)) * p := by
        linarith
      exact le_of_mul_le_mul_right h9 hp

/-! ### The corrected test -/

/-- **The Cournot test** (pp. 177-178), corrected: data with positive quantities are
rationalizable by convex nondecreasing cost functions with `cᵢ(0) = 0` and smooth, decreasing,
nonnegative inverse demand functions that may differ across observations iff there are numbers
`δᵢᵏ ≥ 0` that satisfy (12.3) and `δᵢᵏ ≤ δᵢˡ` whenever `qᵢᵏ < qᵢˡ`. -/
theorem claim_12_1_cournot [Nonempty ι] [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) : CournotVarying MonotoneCost NonnegPrice q p ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ ∧ ∀ k i, 0 ≤ δ k i := by
  constructor
  · intro h
    obtain ⟨δ, h1, h2, h3⟩ := cournot_necessity hq h
    exact ⟨δ, h1, h2, h3 fun _ h => h⟩
  · rintro ⟨δ, h1, h2, h3⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    choose c hc hsub hmono using fun i => exists_cost_function (fun k => q k i) (fun k => δ k i)
      fun k l => h2 i k l
    have hp : ∀ k, 0 < p k := by
      intro k
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := h3 k i
      rw [hδ] at this
      nlinarith [mul_pos (hs k) (hq k i)]
    refine ⟨c, fun k Z => p k * Real.exp (-(s k / p k * (Z - ∑ j, q k j))),
      fun i => ⟨hc i, hmono i fun k => h3 k i⟩, fun k => ⟨(exponential_demand (hs k) (hp k)).1,
        fun Z _ => ((exponential_demand (hs k) (hp k)).2.1 Z).le⟩, fun k => ⟨by simp, ?_⟩⟩
    intro i y hy
    rw [update_total]
    have e : ∑ j, q k j + (y - q k i) - ∑ j, q k j = y - q k i := by ring
    have h4 := (exponential_demand (Q := 0) (hs k) (hp k)).2.2 y (q k i) hy (hq k i)
      (by rw [← hδ]; exact h3 k i)
    have h5 := hsub i k y
    rw [hδ] at h5
    simp only [e, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith

/-- The test without a sign condition on the numbers `δᵢᵏ`, as the book states it, is exact for
convex costs when the inverse demand functions, which may differ across observations, may take
negative values. -/
theorem claim_12_1_cournot_real_prices [Finite K] {q : K → ι → ℝ} {p : K → ℝ}
    (hq : ∀ k i, 0 < q k i) :
    CournotVarying (fun _ => True) (fun _ => True) q p ↔
      ∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ := by
  constructor
  · intro h
    obtain ⟨δ, h1, h2, -⟩ := cournot_necessity hq h
    exact ⟨δ, h1, h2⟩
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨s, hs, hδ⟩ := marginalCost_slopes hq h1
    choose c hc hsub _ using fun i => exists_cost_function (fun k => q k i) (fun k => δ k i)
      fun k l => h2 i k l
    refine ⟨c, fun k Z => p k - s k * (Z - ∑ j, q k j), fun i => ⟨hc i, trivial⟩,
      fun k => ⟨(linear_demand (hs k)).1, trivial⟩, fun k => ⟨by simp, ?_⟩⟩
    intro i y hy
    rw [update_total]
    have e : ∑ j, q k j + (y - q k i) - ∑ j, q k j = y - q k i := by ring
    have h4 := (linear_demand (p := p k) (Q := 0) (hs k)).2 y (q k i)
    have h5 := hsub i k y
    rw [hδ] at h5
    simp only [e, sub_self, mul_zero, sub_zero]
    linarith

/-! ### Counterexamples to the printed claim -/

/-- **The Cournot claim is false as printed** (p. 178): one firm that sells one unit at the prices
`1` and `2` satisfies (12.3) and every version of the monotonicity condition, but one inverse
demand function cannot give two prices for the same quantity. -/
theorem claim_12_1_cournot_printed_false :
    ∃ (q : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ), (∀ k i, 0 < q k i) ∧
      (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostStrict q δ ∧ (∀ k i, 0 ≤ δ k i) ∧
        ∀ i j k l, q k i < q l i → δ k i < δ k j) ∧ ¬ CournotRationalizable q p := by
  refine ⟨fun _ _ => 1, ![1, 2], fun _ _ => one_pos, ⟨fun _ _ => 0, ?_, ?_, fun _ _ => le_rfl,
    fun _ _ _ _ h => absurd h (lt_irrefl _)⟩, ?_⟩
  · intro k i j
    fin_cases k <;> norm_num
  · exact fun _ _ _ h => absurd h (lt_irrefl _)
  · rintro ⟨c, P, -, -, -, h⟩
    have h0 := (h 0).1
    have h1 := (h 1).1
    rw [h0] at h1
    norm_num at h1

/-- The printed monotonicity condition (p. 178), "`qᵢᵏ < qᵢˡ` implies `δᵢᵏ < δⱼᵏ`", is not
necessary, even if it is only required for some firm `j`: two equal firms that produce `1` and
later `2` units each at the price `1` are rationalizable, and (12.3) makes `δ₁ᵏ = δ₂ᵏ`. -/
theorem claim_12_1_cournot_index_printed_false :
    ∃ (q : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ), (∀ k i, 0 < q k i) ∧
      CournotVarying MonotoneCost NonnegPrice q p ∧
        ¬ ∃ δ, MarginalCostEquations q p δ ∧
          ∀ i k l, q k i < q l i → ∃ j, δ k i < δ k j := by
  have hq : ∀ k i : Fin 2, 0 < (fun k _ => ![1, 2] k : Fin 2 → Fin 2 → ℝ) k i := by
    intro k i
    fin_cases k <;> norm_num
  refine ⟨fun k _ => ![1, 2] k, fun _ => 1, hq, (claim_12_1_cournot hq).2 ?_, ?_⟩
  · refine ⟨fun _ _ => 1 / 2, fun k i j => ⟨rfl, ?_⟩, fun _ _ _ _ => le_rfl,
      fun _ _ => by norm_num⟩
    fin_cases k <;> norm_num
  · rintro ⟨δ, h1, h2⟩
    obtain ⟨j, hj⟩ := h2 0 0 1 (by norm_num)
    have h3 := (h1 0 0 j).1
    norm_num at h3
    linarith

/-- For nonnegative inverse demand and convex costs that may decrease, the test without the
condition `δᵢᵏ ≥ 0` is not sufficient, even when demand varies: two firms and three observations
with quantities `(1/2, 10)`, `(1, 11)`, `(2, 12)` and prices `1, 3, 1`. -/
theorem claim_12_1_cournot_sign_needed :
    ∃ (q : Fin 3 → Fin 2 → ℝ) (p : Fin 3 → ℝ), (∀ k i, 0 < q k i) ∧
      (∃ δ, MarginalCostEquations q p δ ∧ MarginalCostMonotone q δ) ∧
        ¬ CournotVarying (fun _ => True) NonnegPrice q p := by
  let q : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 10], ![1, 11], ![2, 12]]
  let p : Fin 3 → ℝ := ![1, 3, 1]
  have hq : ∀ k i, 0 < q k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num [q]
  refine ⟨q, p, hq, ⟨_, marginalCost_of_slopes hq (s := ![4, 3, 1 / 12]) ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i k l h
    revert h
    fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num [q, p]
  · rintro ⟨c, P, hc, hP, h⟩
    -- marginal revenues are subgradients
    have key : ∀ k i y, 0 ≤ y → c i (q k i) +
        (q k i * deriv (P k) (∑ j, q k j) + p k) * (y - q k i) ≤ c i y := by
      intro k i y hy
      have := cournot_subgradient (hc i).1 (hq k) (hP k).1 ((h k).2 i) hy
      rwa [(h k).1] at this
    have hQ : ∀ k, 0 < ∑ j, q k j := fun k =>
      Finset.sum_pos (fun j _ => hq k j) Finset.univ_nonempty
    have d1 := (hP 2).1.deriv_neg _ (hQ 2)
    have h1 := key 1 0 2 (by norm_num)
    have h2 := key 2 0 1 (by norm_num)
    have h3 := key 1 1 10 (by norm_num)
    have h4 := (h 0).2 1 11 (by norm_num)
    rw [(h 0).1, update_total] at h4
    have h5 := (hP 0).2 (∑ j, q 0 j + (11 - q 0 1)) (by
      have := hQ 0
      norm_num [q] at this ⊢)
    generalize deriv (P 1) (∑ j, q 1 j) = s1 at h1 h3
    generalize deriv (P 2) (∑ j, q 2 j) = s2 at h2 d1
    generalize P 0 (∑ j, q 0 j + (11 - q 0 1)) = r at h4 h5
    norm_num [q, p] at h1 h2 h3 h4
    linarith

end CE.EmpiricalContent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Certificates for systems of polynomial inequalities

Chambers and Echenique, *Revealed Preference Theory*, Section 12.2 (pp. 180-181): the ideal, the
cone and the multiplicative monoid generated by finitely many polynomials, and the statement of
the Positivstellensatz (Theorem 12.1).

The theorem is printed with the condition `f + g + h = 0`. With this condition it is false
(`theorem_12_1_printed_false`); the condition must be `f + g + h² = 0`. For the corrected
condition the sufficiency of a certificate is proved (`theorem_12_1_sufficiency`), and the full
equivalence for homogeneous systems of strict linear inequalities (`theorem_12_1_linear`), where
it is the theorem of the alternative. The necessity for general systems, a theorem of real
algebra, is not formalised here.
-/

namespace CE.EmpiricalContent

open MvPolynomial

variable {n m k q : ℕ}

/-- The ideal of `f₁, …, fₘ` (p. 180): all polynomials `∑ gᵢ fᵢ`. -/
def polyIdeal (f : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | ∃ g : Fin m → MvPolynomial (Fin n) ℝ, p = ∑ i, g i * f i}

variable {f : Fin m → MvPolynomial (Fin n) ℝ} {g : Fin k → MvPolynomial (Fin n) ℝ}
variable {h : Fin q → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ}

/-- A set of polynomials contains all sums of squares and `g₁, …, gₖ`, and is closed under
addition and multiplication (conditions (1), (2), (3) on p. 180). -/
structure IsPolyCone (g : Fin k → _) (S : Set (MvPolynomial (Fin n) ℝ)) : Prop where
  sumSq : ∀ p, IsSumSq p → p ∈ S
  gen : ∀ i, g i ∈ S
  add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S
  mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

/-- The cone generated by `g₁, …, gₖ` (p. 180): the smallest set with `IsPolyCone`. -/
def polyCone (g : Fin k → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | ∀ S, IsPolyCone g S → p ∈ S}

/-- The multiplicative monoid generated by `h₁, …, h_q` (p. 181): all products `∏ hᵢ ^ aᵢ`. -/
def polyMonoid (h : Fin q → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | ∃ a : Fin q → ℕ, p = ∏ i, h i ^ a i}

/-- The ideal of the book is Mathlib's ideal generated by the polynomials. -/
theorem claim_12_2_ideal (f : Fin m → MvPolynomial (Fin n) ℝ) :
    polyIdeal f = (Ideal.span (Set.range f) : Set (MvPolynomial (Fin n) ℝ)) := by
  ext p
  rw [SetLike.mem_coe, Ideal.mem_span_range_iff_exists_fun]
  exact exists_congr fun g => eq_comm

/-- The generated cone has the three properties, so it is the smallest set that has them. -/
theorem claim_12_2_cone_least (g : Fin k → MvPolynomial (Fin n) ℝ) :
    IsLeast {S | IsPolyCone g S} (polyCone g) :=
  ⟨⟨fun p hp _ hS => hS.sumSq p hp, fun i _ hS => hS.gen i,
    fun a ha b hb S hS => hS.add a (ha S hS) b (hb S hS),
    fun a ha b hb S hS => hS.mul a (ha S hS) b (hb S hS)⟩, fun S hS _ hp => hp S hS⟩

/-- The normal form of the elements of a cone (p. 180): `∑_S g_S ∏_{i ∈ S} gᵢ` with sums of
squares `g_S`. -/
theorem claim_12_2_cone_form (g : Fin k → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    p ∈ polyCone g ↔ ∃ s : Finset (Fin k) → MvPolynomial (Fin n) ℝ, (∀ T, IsSumSq (s T)) ∧
      p = ∑ T, s T * ∏ i ∈ T, g i := by
  classical
  have hcone := (claim_12_2_cone_least g).1
  constructor
  · let C : Set (MvPolynomial (Fin n) ℝ) :=
      {p | ∃ s : Finset (Fin k) → MvPolynomial (Fin n) ℝ, (∀ T, IsSumSq (s T)) ∧
        p = ∑ T, s T * ∏ i ∈ T, g i}
    have hadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      refine ⟨fun T => s T + t T, fun T => (hs T).add (ht T), ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    have hone : ∀ (T : Finset (Fin k)) (r), IsSumSq r → r * ∏ i ∈ T, g i ∈ C := by
      intro T r hr
      refine ⟨fun T' => if T' = T then r else 0, fun T' => ?_, ?_⟩
      · beta_reduce
        split_ifs
        · exact hr
        · exact IsSumSq.zero
      · simp [ite_mul]
    have hsum : ∀ (ι : Type) (F : Finset ι) (a : ι → MvPolynomial (Fin n) ℝ),
        (∀ i ∈ F, a i ∈ C) → ∑ i ∈ F, a i ∈ C := by
      intro ι F a ha
      have h0 : (0 : MvPolynomial (Fin n) ℝ) ∈ C := ⟨fun _ => 0, fun _ => IsSumSq.zero, by simp⟩
      exact Finset.sum_induction a (· ∈ C) (fun a b ha hb => hadd a ha b hb) h0 ha
    intro hp
    refine hp C ⟨fun r hr => ?_, fun i => ?_, hadd, ?_⟩
    · simpa using hone ∅ r hr
    · simpa using hone {i} 1 (by simp)
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [Finset.sum_mul_sum]
      refine hsum _ _ _ fun S _ => hsum _ _ _ fun T _ => ?_
      have h1 : (∏ i ∈ S, g i) * ∏ i ∈ T, g i =
          ((∏ i ∈ S ∩ T, g i) * ∏ i ∈ S ∩ T, g i) * ∏ i ∈ (S ∪ T) \ (S ∩ T), g i := by
        rw [← Finset.prod_union_inter, ← Finset.prod_sdiff
          (Finset.inter_subset_left.trans Finset.subset_union_left : S ∩ T ⊆ S ∪ T)]
        ring
      have h2 : s S * (∏ i ∈ S, g i) * (t T * ∏ i ∈ T, g i) =
          (s S * t T * ((∏ i ∈ S ∩ T, g i) * ∏ i ∈ S ∩ T, g i)) *
            ∏ i ∈ (S ∪ T) \ (S ∩ T), g i := by
        rw [mul_mul_mul_comm, h1]
        ring
      rw [h2]
      exact hone _ _ (((hs S).mul (ht T)).mul (IsSumSq.mul_self _))
  · rintro ⟨s, hs, rfl⟩
    have h0 : (0 : MvPolynomial (Fin n) ℝ) ∈ polyCone g := hcone.sumSq _ IsSumSq.zero
    have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ polyCone g :=
      hcone.sumSq _ (by simp)
    refine Finset.sum_induction _ (· ∈ polyCone g) (fun a b ha hb => hcone.add a ha b hb) h0
      fun T _ => hcone.mul _ (hcone.sumSq _ (hs T)) _ ?_
    exact Finset.prod_induction _ (· ∈ polyCone g) (fun a b ha hb => hcone.mul a ha b hb) h1
      fun i _ => hcone.gen i

/-- The multiplicative monoid of the book is Mathlib's submonoid generated by the
polynomials. -/
theorem claim_12_2_monoid (h : Fin q → MvPolynomial (Fin n) ℝ) :
    polyMonoid h = (Submonoid.closure (Set.range h) : Set (MvPolynomial (Fin n) ℝ)) := by
  classical
  ext p
  rw [SetLike.mem_coe]
  constructor
  · rintro ⟨a, rfl⟩
    exact Submonoid.prod_mem _ fun i _ =>
      Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self i)) _
  · intro hp
    induction hp using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by simp [pow_add, Finset.prod_mul_distrib]⟩

/-- The point `x` solves the system `fᵢ(x) = 0`, `gⱼ(x) ≥ 0`, `hₗ(x) ≠ 0` (p. 181). -/
structure PolySolution (f : Fin m → _) (g : Fin k → _) (h : Fin q → _) (x : Fin n → ℝ) : Prop where
  eq : ∀ i, eval x (f i) = 0
  nonneg : ∀ j, 0 ≤ eval x (g j)
  ne : ∀ l, eval x (h l) ≠ 0

/-- A certificate of infeasibility (corrected): `f + g + h² = 0` with `f` in the ideal, `g` in
the cone and `h` in the multiplicative monoid. -/
def PolyCertificate (f : Fin m → MvPolynomial (Fin n) ℝ) (g : Fin k → MvPolynomial (Fin n) ℝ)
    (h : Fin q → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ a ∈ polyIdeal f, ∃ b ∈ polyCone g, ∃ c ∈ polyMonoid h, a + b + c ^ 2 = 0

/-- The condition printed in Theorem 12.1 (p. 181): `f + g + h = 0`. -/
def PrintedPolyCertificate (f : Fin m → MvPolynomial (Fin n) ℝ)
    (g : Fin k → MvPolynomial (Fin n) ℝ) (h : Fin q → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ a ∈ polyIdeal f, ∃ b ∈ polyCone g, ∃ c ∈ polyMonoid h, a + b + c = 0

/-- Elements of the ideal vanish, elements of the cone are nonnegative and elements of the
monoid do not vanish at a solution. -/
theorem polySolution_values {f : Fin m → MvPolynomial (Fin n) ℝ}
    {g : Fin k → MvPolynomial (Fin n) ℝ} {h : Fin q → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : PolySolution f g h x) : (∀ a ∈ polyIdeal f, eval x a = 0) ∧
      (∀ b ∈ polyCone g, 0 ≤ eval x b) ∧ ∀ c ∈ polyMonoid h, eval x c ≠ 0 := by
  refine ⟨?_, fun b hb => ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    simp [hx.eq]
  · refine hb {p | 0 ≤ eval x p} ⟨fun p hp => ?_, hx.nonneg, fun a ha b hb => ?_,
      fun a ha b hb => ?_⟩
    · change 0 ≤ eval x p
      induction hp with
      | zero => simp
      | sq_add a _ ih =>
        rw [map_add, map_mul]
        exact add_nonneg (mul_self_nonneg _) ih
    · change 0 ≤ eval x (a + b)
      rw [map_add]
      exact add_nonneg ha hb
    · change 0 ≤ eval x (a * b)
      rw [map_mul]
      exact mul_nonneg ha hb
  · rintro _ ⟨u, rfl⟩
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]
      exact pow_ne_zero _ (hx.ne i)

/-- **Theorem 12.1** (Chambers-Echenique, p. 181), corrected condition, sufficiency: a system of
polynomial equations, inequalities and inequations that has a certificate `f + g + h² = 0` has no
solution. A single certificate therefore falsifies the theory that the system describes. -/
theorem theorem_12_1_sufficiency {f : Fin m → MvPolynomial (Fin n) ℝ}
    {g : Fin k → MvPolynomial (Fin n) ℝ} {h : Fin q → MvPolynomial (Fin n) ℝ}
    (hc : PolyCertificate f g h) : ¬ ∃ x, PolySolution f g h x := by
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, b, hb, c, hc, h0⟩ := hc
  obtain ⟨h1, h2, h3⟩ := polySolution_values hx
  have := congrArg (eval x) h0
  rw [map_add, map_add, map_pow, map_zero, h1 a ha] at this
  have h4 := h2 b hb
  have h5 := pow_pos (abs_pos.2 (h3 c hc)) 2
  rw [sq_abs] at h5
  linarith

/-- **Theorem 12.1 is false as printed** (p. 181): the inequation `-x² ≠ 0` has the solution
`x = 1`, but `0 + x² + (-x²) = 0` satisfies the printed condition. -/
theorem theorem_12_1_printed_false : ∃ (f : Fin 0 → MvPolynomial (Fin 1) ℝ)
    (g : Fin 0 → MvPolynomial (Fin 1) ℝ) (h : Fin 1 → MvPolynomial (Fin 1) ℝ),
    PrintedPolyCertificate f g h ∧ ∃ x, PolySolution f g h x := by
  refine ⟨Fin.elim0, Fin.elim0, fun _ => -(X 0 * X 0), ⟨0, ⟨Fin.elim0, by simp⟩, X 0 * X 0,
    fun S hS => hS.sumSq _ (IsSumSq.mul_self _), -(X 0 * X 0), ⟨fun _ => 1, by simp⟩, by ring⟩,
    fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun _ => by simp⟩

/-- An instance of a certificate: the equation `x² + 1 = 0` has none but complex solutions. -/
theorem claim_12_2_certificate_instance :
    PolyCertificate (fun _ : Fin 1 => (X 0 * X 0 + 1 : MvPolynomial (Fin 1) ℝ))
      (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) ℝ) (Fin.elim0 : Fin 0 → _) :=
  ⟨-(X 0 * X 0 + 1), ⟨fun _ => -1, by simp⟩, X 0 * X 0,
    fun _ hS => hS.sumSq _ (IsSumSq.mul_self _), 1, ⟨0, by simp⟩, by ring⟩

/-- The linear form `A · x` as a polynomial. -/
noncomputable def linearPoly (A : Fin n → ℝ) : MvPolynomial (Fin n) ℝ := ∑ j, C (A j) * X j

theorem eval_linearPoly (A x : Fin n → ℝ) : eval x (linearPoly A) = ∑ j, A j * x j := by
  simp [linearPoly]

/-- **Theorem 12.1 for linear systems** (pp. 180-181): the Positivstellensatz, with the corrected
condition, for a system `Aᵢ · x > 0`, written as `Aᵢ · x ≥ 0` and `Aᵢ · x ≠ 0`. Here it follows
from the theorem of the alternative. -/
theorem theorem_12_1_linear (A : Fin k → Fin n → ℝ) :
    (¬ ∃ x : Fin n → ℝ, ∀ i, 0 < ∑ j, A i j * x j) ↔
      PolyCertificate (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ) (fun i => linearPoly (A i))
        fun i => linearPoly (A i) := by
  classical
  constructor
  · intro hno
    have h1 := (CE.Foundations.motzkin_marked A fun _ => True).not.1 (by
      rintro ⟨x, -, hx⟩
      exact hno ⟨x, fun i => hx i trivial⟩)
    obtain ⟨η, hη, h0, i₀, -, hi₀⟩ := not_not.1 h1
    have hlin : ∑ i, C (η i) * linearPoly (A i) = 0 := by
      unfold linearPoly
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ i, C (η i) * (C (A i j) * X j) =
          C (∑ i, η i * A i j) * (X j : MvPolynomial (Fin n) ℝ) := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [C_mul, mul_assoc]
      rw [this, h0 j, C_0, zero_mul]
    let l := linearPoly (A i₀)
    have hcone := (claim_12_2_cone_least fun i => linearPoly (A i)).1
    refine ⟨0, ⟨Fin.elim0, by simp⟩,
      ∑ i ∈ Finset.univ.erase i₀, C (η i / η i₀) * (linearPoly (A i) * l), ?_, l,
        ⟨Pi.single i₀ 1, ?_⟩, ?_⟩
    · refine Finset.sum_induction _ (· ∈ polyCone fun i => linearPoly (A i))
        (fun a b ha hb => hcone.add a ha b hb) (hcone.sumSq _ IsSumSq.zero) fun i _ =>
          hcone.mul _ (hcone.sumSq _ ?_) _ (hcone.mul _ (hcone.gen i) _ (hcone.gen i₀))
      have h2 : (C (η i / η i₀) : MvPolynomial (Fin n) ℝ) =
          C (Real.sqrt (η i / η i₀)) * C (Real.sqrt (η i / η i₀)) := by
        rw [← C_mul, Real.mul_self_sqrt (div_nonneg (hη i) hi₀.le)]
      rw [h2]
      exact IsSumSq.mul_self _
    · rw [Finset.prod_eq_single i₀]
      · simp [l]
      · intro j _ hj
        simp [hj]
      · simp
    · have h3 : C (η i₀) * (∑ i ∈ Finset.univ.erase i₀, C (η i / η i₀) * (linearPoly (A i) * l) +
          l ^ 2) = 0 := by
        have h4 : (∑ i, C (η i) * linearPoly (A i)) * l = 0 := by rw [hlin, zero_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_mul, Finset.sum_mul] at h4
        rw [mul_add, Finset.mul_sum, ← h4, add_comm]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hi₀.ne', mul_assoc]
      rw [zero_add]
      refine (mul_eq_zero.1 h3).resolve_left fun h => hi₀.ne' ?_
      exact C_injective (Fin n) ℝ (by rw [h, C_0])
  · rintro hc ⟨x, hx⟩
    exact theorem_12_1_sufficiency hc ⟨x, fun i => i.elim0,
      fun i => by rw [eval_linearPoly]; exact (hx i).le,
      fun i => by rw [eval_linearPoly]; exact (hx i).ne'⟩

end CE.EmpiricalContent

set_option linter.style.longLine false
#print axioms CE.EmpiricalContent.Language
#print axioms CE.EmpiricalContent.Language.mk
#print axioms CE.EmpiricalContent.Language.Sym
#print axioms CE.EmpiricalContent.Language.arity
#print axioms CE.EmpiricalContent.Language.finite_sym
#print axioms CE.EmpiricalContent.Language.arity_pos
#print axioms CE.EmpiricalContent.RelStructure
#print axioms CE.EmpiricalContent.RelStructure.mk
#print axioms CE.EmpiricalContent.RelStructure.carrier
#print axioms CE.EmpiricalContent.RelStructure.nonempty
#print axioms CE.EmpiricalContent.RelStructure.rel
#print axioms CE.EmpiricalContent.Dataset
#print axioms CE.EmpiricalContent.Dataset.mk
#print axioms CE.EmpiricalContent.Dataset.obs
#print axioms CE.EmpiricalContent.Dataset.finite
#print axioms CE.EmpiricalContent.Embeds
#print axioms CE.EmpiricalContent.Isomorphic
#print axioms CE.EmpiricalContent.Rationalizes
#print axioms CE.EmpiricalContent.Embeds.refl
#print axioms CE.EmpiricalContent.Embeds.trans
#print axioms CE.EmpiricalContent.Isomorphic.refl
#print axioms CE.EmpiricalContent.Isomorphic.symm
#print axioms CE.EmpiricalContent.Isomorphic.trans
#print axioms CE.EmpiricalContent.Isomorphic.embeds
#print axioms CE.EmpiricalContent.claim_13_1_rationalizes_iff_subset
#print axioms CE.EmpiricalContent.Theory
#print axioms CE.EmpiricalContent.Theory.mk
#print axioms CE.EmpiricalContent.Theory.mem
#print axioms CE.EmpiricalContent.Theory.iso_closed
#print axioms CE.EmpiricalContent.theory_ext
#print axioms CE.EmpiricalContent.Theory.Sub
#print axioms CE.EmpiricalContent.Theory.inter
#print axioms CE.EmpiricalContent.Rationalizable
#print axioms CE.EmpiricalContent.Falsifies
#print axioms CE.EmpiricalContent.ec
#print axioms CE.EmpiricalContent.mem_ec_of_embeds
#print axioms CE.EmpiricalContent.mem_ec_iff_of_finite
#print axioms CE.EmpiricalContent.claim_13_1_subset_ec
#print axioms CE.EmpiricalContent.claim_13_1_ec_same_data
#print axioms CE.EmpiricalContent.claim_13_1_ec_greatest
#print axioms CE.EmpiricalContent.ec_mono
#print axioms CE.EmpiricalContent.ec_ec
#print axioms CE.EmpiricalContent.claim_13_1_same_ec_iff
#print axioms CE.EmpiricalContent.Atom
#print axioms CE.EmpiricalContent.atomHolds
#print axioms CE.EmpiricalContent.UncafAxiom
#print axioms CE.EmpiricalContent.UncafAxiom.mk
#print axioms CE.EmpiricalContent.UncafAxiom.numVars
#print axioms CE.EmpiricalContent.UncafAxiom.atoms
#print axioms CE.EmpiricalContent.UncafAxiom.atoms_ne
#print axioms CE.EmpiricalContent.UncafAxiom.TrueIn
#print axioms CE.EmpiricalContent.atomMap
#print axioms CE.EmpiricalContent.atomHolds_map
#print axioms CE.EmpiricalContent.mkAxiom
#print axioms CE.EmpiricalContent.mkAxiom_trueIn
#print axioms CE.EmpiricalContent.UncafAxiom.TrueIn.of_embeds
#print axioms CE.EmpiricalContent.theoryOf
#print axioms CE.EmpiricalContent.uncaf
#print axioms CE.EmpiricalContent.exists_uncaf_of_dataset
#print axioms CE.EmpiricalContent.theorem_13_1
#print axioms CE.EmpiricalContent.claim_13_1_eq_ec_iff
#print axioms CE.EmpiricalContent.ecRel
#print axioms CE.EmpiricalContent.claim_13_1_display_13_2
#print axioms CE.EmpiricalContent.corollary_13_2
#print axioms CE.EmpiricalContent.claim_13_1_relative_iff
#print axioms CE.EmpiricalContent.claim_13_1_relative_axiomatized
#print axioms CE.EmpiricalContent.binLang
#print axioms CE.EmpiricalContent.binStr
#print axioms CE.EmpiricalContent.RelStructure.bin
#print axioms CE.EmpiricalContent.bin_iff_rel
#print axioms CE.EmpiricalContent.binStr_bin
#print axioms CE.EmpiricalContent.bin_embeds_iff
#print axioms CE.EmpiricalContent.bin_isomorphic_iff
#print axioms CE.EmpiricalContent.binAtom
#print axioms CE.EmpiricalContent.binAtom_holds
#print axioms CE.EmpiricalContent.firstOrderLang
#print axioms CE.EmpiricalContent.firstOrderStructure
#print axioms CE.EmpiricalContent.atomFormula
#print axioms CE.EmpiricalContent.atomFormula_realize
#print axioms CE.EmpiricalContent.UncafAxiom.sentence
#print axioms CE.EmpiricalContent.claim_13_1_uncaf_sentence
#print axioms CE.EmpiricalContent.fin_cycle_all
#print axioms CE.EmpiricalContent.acyclic_iff_no_mixed_cycle
#print axioms CE.EmpiricalContent.acyclic_iff_no_closing_cycle
#print axioms CE.EmpiricalContent.swanLang
#print axioms CE.EmpiricalContent.allWhite
#print axioms CE.EmpiricalContent.someBlack
#print axioms CE.EmpiricalContent.claim_13_0_all_white_falsifiable
#print axioms CE.EmpiricalContent.claim_13_0_some_black_not_falsifiable
#print axioms CE.EmpiricalContent.prefLang
#print axioms CE.EmpiricalContent.weakOrderTheory
#print axioms CE.EmpiricalContent.claim_13_0_axiomatization
#print axioms CE.EmpiricalContent.utilityTheory
#print axioms CE.EmpiricalContent.prefStr
#print axioms CE.EmpiricalContent.prefStr_mem
#print axioms CE.EmpiricalContent.claim_13_1_utility_ssubset
#print axioms CE.EmpiricalContent.claim_13_1_utility_same_data
#print axioms CE.EmpiricalContent.claim_13_1_utility_same_content
#print axioms CE.EmpiricalContent.completeTheory
#print axioms CE.EmpiricalContent.claim_13_0_completeness_not_falsifiable
#print axioms CE.EmpiricalContent.claim_13_0_transitivity_falsifiable
#print axioms CE.EmpiricalContent.dataOne
#print axioms CE.EmpiricalContent.dataTwo
#print axioms CE.EmpiricalContent.letterStr
#print axioms CE.EmpiricalContent.claim_13_1_letters
#print axioms CE.EmpiricalContent.claim_13_1_data_one
#print axioms CE.EmpiricalContent.claim_13_1_letters_strict
#print axioms CE.EmpiricalContent.claim_13_1_data_two
#print axioms CE.EmpiricalContent.cycleAxiom
#print axioms CE.EmpiricalContent.cycleAxiom_trueIn
#print axioms CE.EmpiricalContent.garpAxioms
#print axioms CE.EmpiricalContent.printedAxioms
#print axioms CE.EmpiricalContent.garpAxioms_iff
#print axioms CE.EmpiricalContent.claim_13_0_display_13_1
#print axioms CE.EmpiricalContent.claim_13_1_garp
#print axioms CE.EmpiricalContent.claim_13_1_garp_iff
#print axioms CE.EmpiricalContent.claim_13_1_garp_order_pair
#print axioms CE.EmpiricalContent.claim_13_0_display_13_1_printed_false
#print axioms CE.EmpiricalContent.claim_13_0_not_uncaf
#print axioms CE.EmpiricalContent.claim_13_1_warp_axiom
#print axioms CE.EmpiricalContent.claim_13_0_all_white_content
#print axioms CE.EmpiricalContent.choiceLang
#print axioms CE.EmpiricalContent.choiceLangSub
#print axioms CE.EmpiricalContent.choiceRelSub
#print axioms CE.EmpiricalContent.choiceRel
#print axioms CE.EmpiricalContent.choiceStr
#print axioms CE.EmpiricalContent.choiceStrSub
#print axioms CE.EmpiricalContent.choiceTheory
#print axioms CE.EmpiricalContent.choiceTheorySub
#print axioms CE.EmpiricalContent.allChoice
#print axioms CE.EmpiricalContent.allChoiceSub
#print axioms CE.EmpiricalContent.choiceStr_mem_all
#print axioms CE.EmpiricalContent.choiceStrSub_mem_all
#print axioms CE.EmpiricalContent.choice_iso
#print axioms CE.EmpiricalContent.choice_iso_of_sub
#print axioms CE.EmpiricalContent.stronglyRationalizes_of_iso
#print axioms CE.EmpiricalContent.subChoice
#print axioms CE.EmpiricalContent.subChoice_choice
#print axioms CE.EmpiricalContent.subChoice_embeds
#print axioms CE.EmpiricalContent.revealedAtoms
#print axioms CE.EmpiricalContent.congruenceAxiom
#print axioms CE.EmpiricalContent.strRevealed
#print axioms CE.EmpiricalContent.strStrictlyRevealed
#print axioms CE.EmpiricalContent.revealedAtoms_holds
#print axioms CE.EmpiricalContent.congruenceAxiom_trueIn
#print axioms CE.EmpiricalContent.congruenceAxioms
#print axioms CE.EmpiricalContent.choiceStr_member
#print axioms CE.EmpiricalContent.choiceStr_revealed
#print axioms CE.EmpiricalContent.claim_13_1_congruence_uncaf
#print axioms CE.EmpiricalContent.choiceTheory_of_axioms
#print axioms CE.EmpiricalContent.preferenceChoice
#print axioms CE.EmpiricalContent.claim_13_3_congruence
#print axioms CE.EmpiricalContent.warpAxiom
#print axioms CE.EmpiricalContent.warpAxiom_trueIn
#print axioms CE.EmpiricalContent.claim_13_3_warp_uncaf
#print axioms CE.EmpiricalContent.exampleRel
#print axioms CE.EmpiricalContent.exampleData
#print axioms CE.EmpiricalContent.example_13_4
#print axioms CE.EmpiricalContent.extendBudget
#print axioms CE.EmpiricalContent.some_mem_extendBudget
#print axioms CE.EmpiricalContent.none_mem_extendBudget
#print axioms CE.EmpiricalContent.extendBudget_injective
#print axioms CE.EmpiricalContent.addAt
#print axioms CE.EmpiricalContent.addAt_choice
#print axioms CE.EmpiricalContent.Rich
#print axioms CE.EmpiricalContent.PrintedRich
#print axioms CE.EmpiricalContent.SatisfiesAlpha
#print axioms CE.EmpiricalContent.claim_13_3_rich_printed
#print axioms CE.EmpiricalContent.theorem_13_5
#print axioms CE.EmpiricalContent.warpTheory
#print axioms CE.EmpiricalContent.warpTheory_facts
#print axioms CE.EmpiricalContent.warpTheory_rich
#print axioms CE.EmpiricalContent.theorem_13_5_greatest
#print axioms CE.EmpiricalContent.nestedAxiom
#print axioms CE.EmpiricalContent.NestedWeakAxiom
#print axioms CE.EmpiricalContent.nestedAxiom_iff
#print axioms CE.EmpiricalContent.nestedTheory
#print axioms CE.EmpiricalContent.nestedTheory_facts
#print axioms CE.EmpiricalContent.addIsolated
#print axioms CE.EmpiricalContent.nestedTheory_printedRich
#print axioms CE.EmpiricalContent.nestedTheory_alpha
#print axioms CE.EmpiricalContent.bestChoice
#print axioms CE.EmpiricalContent.bestChoice_rationalizes
#print axioms CE.EmpiricalContent.nestedChoice
#print axioms CE.EmpiricalContent.nestedChoice_facts
#print axioms CE.EmpiricalContent.theorem_13_5_printed_false
#print axioms CE.EmpiricalContent.relTheory
#print axioms CE.EmpiricalContent.relTheorySub
#print axioms CE.EmpiricalContent.addWorst
#print axioms CE.EmpiricalContent.addWorst_rationalizes
#print axioms CE.EmpiricalContent.threeRel
#print axioms CE.EmpiricalContent.threeChoice
#print axioms CE.EmpiricalContent.threeChoice_not_warp
#print axioms CE.EmpiricalContent.relTheory_ne
#print axioms CE.EmpiricalContent.completeClass
#print axioms CE.EmpiricalContent.quasiClass
#print axioms CE.EmpiricalContent.paretoClass
#print axioms CE.EmpiricalContent.addWorst_complete
#print axioms CE.EmpiricalContent.addWorst_strict_iff
#print axioms CE.EmpiricalContent.addWorst_strictPreference
#print axioms CE.EmpiricalContent.threeRel_pareto
#print axioms CE.EmpiricalContent.quasiClass_of_pareto
#print axioms CE.EmpiricalContent.corollary_13_6_complete
#print axioms CE.EmpiricalContent.corollary_13_6_quasitransitive
#print axioms CE.EmpiricalContent.corollary_13_6_pareto
#print axioms CE.EmpiricalContent.starRel
#print axioms CE.EmpiricalContent.starRel_complete
#print axioms CE.EmpiricalContent.starChoice
#print axioms CE.EmpiricalContent.claim_13_3_star_choice
#print axioms CE.EmpiricalContent.starAlternatives
#print axioms CE.EmpiricalContent.starBudgets
#print axioms CE.EmpiricalContent.starBudgets_sub
#print axioms CE.EmpiricalContent.starBudgets_choice
#print axioms CE.EmpiricalContent.starSeen
#print axioms CE.EmpiricalContent.starBudgets_mono
#print axioms CE.EmpiricalContent.starBudgets_inj
#print axioms CE.EmpiricalContent.starSeen_not_rationalizable
#print axioms CE.EmpiricalContent.proposition_13_7
#print axioms CE.EmpiricalContent.proposition_13_7_as_printed
#print axioms CE.EmpiricalContent.starTop
#print axioms CE.EmpiricalContent.claim_13_3_star_classes
#print axioms CE.EmpiricalContent.claim_13_3_containment_not_enough
#print axioms CE.EmpiricalContent.StatusQuoChoice
#print axioms CE.EmpiricalContent.StatusQuoChoice.mk
#print axioms CE.EmpiricalContent.StatusQuoChoice.problems
#print axioms CE.EmpiricalContent.StatusQuoChoice.choice
#print axioms CE.EmpiricalContent.StatusQuoChoice.status_mem
#print axioms CE.EmpiricalContent.StatusQuoChoice.choice_nonempty
#print axioms CE.EmpiricalContent.StatusQuoChoice.choice_subset
#print axioms CE.EmpiricalContent.StatusQuoChoice.sets
#print axioms CE.EmpiricalContent.statusQuoLang
#print axioms CE.EmpiricalContent.sqMem
#print axioms CE.EmpiricalContent.sqChosen
#print axioms CE.EmpiricalContent.sqNotChosen
#print axioms CE.EmpiricalContent.sqStr
#print axioms CE.EmpiricalContent.StatusQuoRationalizable
#print axioms CE.EmpiricalContent.sqTheory
#print axioms CE.EmpiricalContent.statusQuoTheory
#print axioms CE.EmpiricalContent.statusQuoRational
#print axioms CE.EmpiricalContent.claim_13_2_subtheory
#print axioms CE.EmpiricalContent.memAtom
#print axioms CE.EmpiricalContent.chosenAtom
#print axioms CE.EmpiricalContent.notChosenAtom
#print axioms CE.EmpiricalContent.sqAtoms_hold
#print axioms CE.EmpiricalContent.sqRevealedAtoms
#print axioms CE.EmpiricalContent.sqLinkAtoms
#print axioms CE.EmpiricalContent.sqAxiom
#print axioms CE.EmpiricalContent.sqAxioms
#print axioms CE.EmpiricalContent.StatusQuoChoice.Revealed
#print axioms CE.EmpiricalContent.StatusQuoChoice.StrictlyRevealed
#print axioms CE.EmpiricalContent.StatusQuoChoice.IsStatusQuoCycle
#print axioms CE.EmpiricalContent.sqRevealedAtoms_hold
#print axioms CE.EmpiricalContent.sqRevealed_of_atoms
#print axioms CE.EmpiricalContent.claim_13_2_axioms_iff_no_cycle
#print axioms CE.EmpiricalContent.claim_13_2_rationalizable_iff
#print axioms CE.EmpiricalContent.claim_13_2_axiomatization
#print axioms CE.EmpiricalContent.theorem_13_3
#print axioms CE.EmpiricalContent.switchChoice
#print axioms CE.EmpiricalContent.switchChoice_not_rationalizable
#print axioms CE.EmpiricalContent.theorem_13_3_printed_false
#print axioms CE.EmpiricalContent.claim_13_2_printed_reference_set
#print axioms CE.EmpiricalContent.claim_13_2_cycle_condition
#print axioms CE.EmpiricalContent.lemma_1_13_restated
#print axioms CE.EmpiricalContent.claim_12_1_single_certificate
#print axioms CE.EmpiricalContent.claim_12_1_first_order_condition
#print axioms CE.EmpiricalContent.claim_12_1_first_order_corner
#print axioms CE.EmpiricalContent.claim_12_1_afriat_system
#print axioms CE.EmpiricalContent.claim_12_1_afriat_instance
#print axioms CE.EmpiricalContent.rankRow
#print axioms CE.EmpiricalContent.rankRow_dotProduct
#print axioms CE.EmpiricalContent.rankRow_dotProduct_real
#print axioms CE.EmpiricalContent.circulation_cycle
#print axioms CE.EmpiricalContent.RankCertificate
#print axioms CE.EmpiricalContent.claim_12_1_utility_iff_no_certificate
#print axioms CE.EmpiricalContent.claim_12_1_certificate_iff_cycle
#print axioms CE.EmpiricalContent.claim_12_1_strict_utility
#print axioms CE.EmpiricalContent.claim_12_1_utility_iff_acyclic
#print axioms CE.EmpiricalContent.claim_12_1_theorem_2_6
#print axioms CE.EmpiricalContent.claim_12_1_universal_form
#print axioms CE.EmpiricalContent.claim_12_1_theorem_2_16
#print axioms CE.EmpiricalContent.pairRow
#print axioms CE.EmpiricalContent.pairRow_dotProduct_real
#print axioms CE.EmpiricalContent.SkewCertificate
#print axioms CE.EmpiricalContent.claim_12_1_skew_iff_no_certificate
#print axioms CE.EmpiricalContent.pairWeight_facts
#print axioms CE.EmpiricalContent.claim_12_1_skew_certificate_iff
#print axioms CE.EmpiricalContent.claim_12_1_skew_iff_asymmetric
#print axioms CE.EmpiricalContent.claim_12_1_theorem_2_8
#print axioms CE.EmpiricalContent.claim_12_1_skew_represents
#print axioms CE.EmpiricalContent.claim_12_1_theorem_2_17
#print axioms CE.EmpiricalContent.IsInverseDemand
#print axioms CE.EmpiricalContent.IsInverseDemand.mk
#print axioms CE.EmpiricalContent.IsInverseDemand.smooth
#print axioms CE.EmpiricalContent.IsInverseDemand.anti
#print axioms CE.EmpiricalContent.IsInverseDemand.deriv_neg
#print axioms CE.EmpiricalContent.IsConvexCost
#print axioms CE.EmpiricalContent.IsConvexCost.mk
#print axioms CE.EmpiricalContent.IsConvexCost.convex
#print axioms CE.EmpiricalContent.IsConvexCost.zero
#print axioms CE.EmpiricalContent.MaximizesProfit
#print axioms CE.EmpiricalContent.CournotRationalizable
#print axioms CE.EmpiricalContent.CournotVarying
#print axioms CE.EmpiricalContent.NonnegPrice
#print axioms CE.EmpiricalContent.MonotoneCost
#print axioms CE.EmpiricalContent.MarginalCostEquations
#print axioms CE.EmpiricalContent.MarginalCostMonotone
#print axioms CE.EmpiricalContent.MarginalCostStrict
#print axioms CE.EmpiricalContent.marginalCost_slopes
#print axioms CE.EmpiricalContent.marginalCost_of_slopes
#print axioms CE.EmpiricalContent.claim_12_1_cournot_strict_iff_weak
#print axioms CE.EmpiricalContent.update_total
#print axioms CE.EmpiricalContent.cournot_subgradient
#print axioms CE.EmpiricalContent.cournot_necessity
#print axioms CE.EmpiricalContent.claim_12_1_cournot_necessary
#print axioms CE.EmpiricalContent.exists_cost_values
#print axioms CE.EmpiricalContent.exists_cost_function
#print axioms CE.EmpiricalContent.linear_demand
#print axioms CE.EmpiricalContent.exponential_demand
#print axioms CE.EmpiricalContent.claim_12_1_cournot
#print axioms CE.EmpiricalContent.claim_12_1_cournot_real_prices
#print axioms CE.EmpiricalContent.claim_12_1_cournot_printed_false
#print axioms CE.EmpiricalContent.claim_12_1_cournot_index_printed_false
#print axioms CE.EmpiricalContent.claim_12_1_cournot_sign_needed
#print axioms CE.EmpiricalContent.polyIdeal
#print axioms CE.EmpiricalContent.IsPolyCone
#print axioms CE.EmpiricalContent.IsPolyCone.mk
#print axioms CE.EmpiricalContent.IsPolyCone.sumSq
#print axioms CE.EmpiricalContent.IsPolyCone.gen
#print axioms CE.EmpiricalContent.IsPolyCone.add
#print axioms CE.EmpiricalContent.IsPolyCone.mul
#print axioms CE.EmpiricalContent.polyCone
#print axioms CE.EmpiricalContent.polyMonoid
#print axioms CE.EmpiricalContent.claim_12_2_ideal
#print axioms CE.EmpiricalContent.claim_12_2_cone_least
#print axioms CE.EmpiricalContent.claim_12_2_cone_form
#print axioms CE.EmpiricalContent.claim_12_2_monoid
#print axioms CE.EmpiricalContent.PolySolution
#print axioms CE.EmpiricalContent.PolySolution.mk
#print axioms CE.EmpiricalContent.PolySolution.eq
#print axioms CE.EmpiricalContent.PolySolution.nonneg
#print axioms CE.EmpiricalContent.PolySolution.ne
#print axioms CE.EmpiricalContent.PolyCertificate
#print axioms CE.EmpiricalContent.PrintedPolyCertificate
#print axioms CE.EmpiricalContent.polySolution_values
#print axioms CE.EmpiricalContent.theorem_12_1_sufficiency
#print axioms CE.EmpiricalContent.theorem_12_1_printed_false
#print axioms CE.EmpiricalContent.claim_12_2_certificate_instance
#print axioms CE.EmpiricalContent.linearPoly
#print axioms CE.EmpiricalContent.eval_linearPoly
#print axioms CE.EmpiricalContent.theorem_12_1_linear
