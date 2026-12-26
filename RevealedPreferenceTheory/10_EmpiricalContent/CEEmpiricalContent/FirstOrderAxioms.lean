/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEEmpiricalContent.RelationalStructures
import Mathlib.ModelTheory.Semantics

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
