/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PFun
import Mathlib.Data.Set.Finite.List

/-!
# Complexity relative to a language

Gilboa, Section 5.2.3 (pp. 36-40). A language interprets programs, which are finite sequences of
bits, as descriptions of theories. The complexity of a theory is the length of its shortest
description, `⊤` if it has none. This module contains what holds for all languages:

* only finitely many theories have complexity below a given bound, and some string of each length
  has no shorter description (a "random" string in the sense of p. 37);
* the compiler argument of p. 40, for a language that can join a program to its input at a cost that
  does not depend on the input;
* if two languages differ by at most `c`, a theory that is simpler by more than `2 c` in one is
  simpler in the other.
-/

namespace Gilboa.StatesEvidence

/-- A language for theories: a program is a finite sequence of bits, and it describes at most one
theory. -/
abbrev DescriptionLanguage (Θ : Type*) := List Bool →. Θ

variable {Θ : Type*}

/-- The Kolmogorov complexity of a theory in a language: the length of a shortest program that
describes it, and `⊤` if no program does (Gilboa, p. 37). -/
noncomputable def complexity (l : DescriptionLanguage Θ) (θ : Θ) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : θ ∈ l p), (p.length : ℕ∞)

theorem complexity_le_length {l : DescriptionLanguage Θ} {θ : Θ} {p : List Bool} (h : θ ∈ l p) :
    complexity l θ ≤ p.length := iInf₂_le p h

theorem le_complexity {l : DescriptionLanguage Θ} {θ : Θ} {a : ℕ∞}
    (h : ∀ p, θ ∈ l p → a ≤ p.length) : a ≤ complexity l θ := le_iInf₂ h

/-- **A smallest machine exists** (Gilboa, p. 37). A theory that has a description has a shortest
one, whose length is the complexity. -/
theorem claim_5_2_3_shortest_program {l : DescriptionLanguage Θ} {θ : Θ} (h : ∃ p, θ ∈ l p) :
    ∃ p, θ ∈ l p ∧ complexity l θ = p.length := by
  classical
  have hex : ∃ n p, θ ∈ l p ∧ p.length = n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, hn⟩ := Nat.find_spec hex
  refine ⟨p, hp, le_antisymm (complexity_le_length hp) (le_complexity fun q hq ↦ ?_)⟩
  rw [hn]
  exact_mod_cast Nat.find_min' hex ⟨q, hq, rfl⟩

theorem complexity_eq_top_iff {l : DescriptionLanguage Θ} {θ : Θ} :
    complexity l θ = ⊤ ↔ ∀ p, θ ∉ l p := by
  constructor
  · intro h p hp
    have := complexity_le_length hp
    rw [h] at this
    exact ENat.natCast_ne_top _ (top_le_iff.1 this)
  · intro h
    exact top_le_iff.1 (le_complexity fun p hp ↦ absurd hp (h p))

theorem exists_program_of_complexity_le {l : DescriptionLanguage Θ} {θ : Θ} {n : ℕ}
    (h : complexity l θ ≤ n) : ∃ p, θ ∈ l p ∧ p.length ≤ n := by
  have hex : ∃ p, θ ∈ l p := by
    by_contra hne
    push Not at hne
    rw [complexity_eq_top_iff.2 hne] at h
    exact ENat.natCast_ne_top _ (top_le_iff.1 h)
  obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
  rw [hl] at h
  exact ⟨p, hp, by exact_mod_cast h⟩

/-- **Few theories are simple** (behind Gilboa, p. 37). In any language only finitely many theories
have complexity at most `n`. -/
theorem claim_5_2_3_finitely_many_simple (l : DescriptionLanguage Θ) (n : ℕ) :
    {θ | complexity l θ ≤ n}.Finite := by
  have hfin : {p : List Bool | p.length ≤ n}.Finite := List.finite_length_le Bool n
  have hsub : {θ | complexity l θ ≤ n} ⊆ ⋃ p ∈ {p : List Bool | p.length ≤ n}, {θ | θ ∈ l p} := by
    intro θ hθ
    obtain ⟨p, hp, hl⟩ := exists_program_of_complexity_le hθ
    exact Set.mem_biUnion hl hp
  refine (hfin.biUnion fun p _ ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun θ hθ η hη ↦ Part.mem_unique hθ hη

/-- Complexity is unbounded along any sequence of different theories. -/
theorem complexity_eventually_gt (l : DescriptionLanguage Θ) {θ : ℕ → Θ}
    (hθ : Function.Injective θ) (n : ℕ) : ∃ N, ∀ m ≥ N, (n : ℕ∞) < complexity l (θ m) := by
  have hfin := (claim_5_2_3_finitely_many_simple l n).preimage hθ.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun m hm ↦ ?_⟩
  by_contra h
  have : m ≤ N := hN (not_lt.1 h)
  omega

/-- A list shorter than `n`, followed by a `true` and then by `false` up to length `n`. -/
def padProgram (n : ℕ) (p : List Bool) : List Bool :=
  p ++ true :: List.replicate (n - 1 - p.length) false

theorem padProgram_injective (n : ℕ) : ∀ p q : List Bool, padProgram n p = padProgram n q → p = q
  | [], [], _ => rfl
  | [], b :: q, h => by
    simp only [padProgram, List.nil_append, List.cons_append, List.cons.injEq] at h
    have : true ∈ List.replicate (n - 1 - ([] : List Bool).length) false := by
      rw [h.2]
      simp
    simp [List.mem_replicate] at this
  | a :: p, [], h => by
    simp only [padProgram, List.nil_append, List.cons_append, List.cons.injEq] at h
    have : true ∈ List.replicate (n - 1 - ([] : List Bool).length) false := by
      rw [← h.2]
      simp
    simp [List.mem_replicate] at this
  | a :: p, b :: q, h => by
    simp only [padProgram, List.cons_append, List.cons.injEq, List.length_cons] at h
    have hrec := padProgram_injective (n - 1) p q (by
      simp only [padProgram]
      rw [show n - 1 - 1 - p.length = n - 1 - (p.length + 1) by omega,
        show n - 1 - 1 - q.length = n - 1 - (q.length + 1) by omega]
      exact h.2)
    rw [h.1, hrec]

/-- **Strings without a pattern** (Gilboa, pp. 37-38). In any language, for every length `n` there
is a string of that length whose shortest description has at least `n` bits. -/
theorem claim_5_2_3_random_strings_exist (l : DescriptionLanguage (List Bool)) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ complexity l x := by
  classical
  by_contra hcon
  push Not at hcon
  have hprog : ∀ x : List.Vector Bool n, ∃ p, x.1 ∈ l p ∧ p.length < n := by
    intro x
    have h := hcon x.1 x.2
    have hex : ∃ p, x.1 ∈ l p := by
      by_contra hne
      push Not at hne
      rw [complexity_eq_top_iff.2 hne] at h
      exact not_top_lt h
    obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    rw [hl] at h
    exact ⟨p, hp, by exact_mod_cast h⟩
  choose q hq hlen using hprog
  let f : List.Vector Bool n → List.Vector Bool n := fun x ↦ ⟨padProgram n (q x), by
    have := hlen x
    simp only [padProgram, List.length_append, List.length_cons, List.length_replicate]
    omega⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : q x = q y := padProgram_injective n _ _ (congrArg Subtype.val hxy)
    refine Subtype.ext (Part.mem_unique (hq x) ?_)
    rw [h1]
    exact hq y
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf
    ⟨List.replicate n false, List.length_replicate⟩
  have h2 : padProgram n (q x) = List.replicate n false := congrArg Subtype.val hx
  have h3 : true ∈ List.replicate n false := by
    rw [← h2]
    simp [padProgram]
  simp [List.mem_replicate] at h3

/-- A programming language in which a program can describe a theory or transform an input, and in
which a program `c` can be joined to an input `p`: whatever theory is described by the output of `c`
on `p` has a description of length at most `|p|` plus a cost that depends on `c` alone. -/
structure ProgrammingLanguage (Θ : Type*) where
  describe : DescriptionLanguage Θ
  run : List Bool → List Bool →. List Bool
  joinCost : List Bool → ℕ
  join : ∀ c p q θ, q ∈ run c p → θ ∈ describe q →
    ∃ r : List Bool, r.length ≤ p.length + joinCost c ∧ θ ∈ describe r

/-- `c` is a compiler from the language `l`, written in the language `l'`: given a program of `l`
that describes a theory, it returns a program of `l'` that describes the same theory. -/
def IsCompiler (l : DescriptionLanguage Θ) (l' : ProgrammingLanguage Θ) (c : List Bool) : Prop :=
  ∀ p θ, θ ∈ l p → ∃ q ∈ l'.run c p, θ ∈ l'.describe q

/-- **The compiler argument** (Gilboa, p. 40), with its implicit hypothesis. If `c` is a compiler
from `l` written in `l'`, the complexity of a theory in `l'` exceeds its complexity in `l` by at
most the cost of joining `c` to a program, whatever the theory. -/
theorem claim_5_2_3_compiler (l : DescriptionLanguage Θ) (l' : ProgrammingLanguage Θ)
    {c : List Bool} (hc : IsCompiler l l' c) (θ : Θ) :
    complexity l'.describe θ ≤ complexity l θ + l'.joinCost c := by
  by_cases hex : ∃ p, θ ∈ l p
  · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    obtain ⟨q, hq, hθ⟩ := hc p θ hp
    obtain ⟨r, hr, hθr⟩ := l'.join c p q θ hq hθ
    rw [hl]
    refine (complexity_le_length hθr).trans ?_
    exact_mod_cast hr
  · push Not at hex
    rw [complexity_eq_top_iff.2 hex, top_add]
    exact le_top

/-- The complexities in the two languages differ by at most `c`, for every theory. -/
def ComplexityWithin (l l' : DescriptionLanguage Θ) (c : ℕ) : Prop :=
  ∀ θ, complexity l θ ≤ complexity l' θ + c ∧ complexity l' θ ≤ complexity l θ + c

/-- **Two languages with compilers both ways** (Gilboa, p. 40). Their complexities differ by at most
the larger of the two costs, uniformly over all theories. -/
theorem claim_5_2_3_two_compilers (l l' : ProgrammingLanguage Θ) {c c' : List Bool}
    (hc : IsCompiler l.describe l' c) (hc' : IsCompiler l'.describe l c') :
    ComplexityWithin l.describe l'.describe (max (l'.joinCost c) (l.joinCost c')) := by
  intro θ
  constructor
  · refine (claim_5_2_3_compiler _ l hc' θ).trans ?_
    gcongr
    exact le_max_right _ _
  · refine (claim_5_2_3_compiler _ l' hc θ).trans ?_
    gcongr
    exact le_max_left _ _

/-- **Sufficiently simpler is simpler in both languages** (Gilboa, p. 40). If the complexities in
the two languages differ by at most `c` and `θ` is simpler than `η` by more than `2 c` in the first,
then `θ` is simpler than `η` in the second. -/
theorem claim_5_2_3_sufficiently_simpler {l l' : DescriptionLanguage Θ} {c : ℕ}
    (h : ComplexityWithin l l' c) {θ η : Θ}
    (hlt : complexity l θ + 2 * c < complexity l η) : complexity l' θ < complexity l' η := by
  have h1 : complexity l θ + c + c < complexity l' η + c := by
    calc complexity l θ + c + c = complexity l θ + 2 * c := by rw [add_assoc, two_mul]
      _ < complexity l η := hlt
      _ ≤ complexity l' η + c := (h η).1
  exact (h θ).2.trans_lt (lt_of_add_lt_add_right h1)

end Gilboa.StatesEvidence
