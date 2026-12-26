/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.ComplexityLanguages
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-!
# A universal language and the dependence of complexity on the language

Gilboa, Section 5.2.3 (pp. 37-40), for languages whose interpreter is an algorithm (a partial
recursive function, equivalently a Turing machine). This module proves

* a concrete universal language, and the invariance theorem: it is at most a constant worse than
  any other algorithmic language, so any two universal languages differ by at most a constant;
* the order of quantifiers of p. 40: for any finite list of theories there is a universal language
  in which the list is ordered by increasing complexity, so any two theories can be ranked either
  way;
* that the compiler argument fails as printed: two algorithmic languages can translate into each
  other by algorithms and still have complexities whose difference is unbounded;
* upper bounds (a string is described by itself; a computable pattern has a short description
  however long it is continued) and, as an addition, that complexity is not computable.
-/

namespace Gilboa.StatesEvidence

open Nat.Partrec (Code)

variable {ι σ Θ : Type*} [Primcodable ι] [Primcodable σ] [Primcodable Θ]

/-- The universal interpreter. A program is a block of `n` ones, a zero, and a text `p`; it applies
the `n`-th partial recursive function to the text `p` and the input `x`. -/
def universalEval (ι σ : Type*) [Primcodable ι] [Primcodable σ] (w : List Bool) (x : ι) : Part σ :=
  (Code.eval (Denumerable.ofNat Code (w.takeWhile id).length)
    (Encodable.encode ((w.dropWhile id).tail, x))).bind
      fun m ↦ (Encodable.decode (α := σ) m : Part σ)

theorem universalEval_partrec : Partrec₂ (universalEval ι σ) := by
  have h1 : Computable fun a : List Bool × ι ↦
      Denumerable.ofNat Code (a.1.takeWhile id).length :=
    (Computable.ofNat Code).comp
      ((Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)).to_comp.comp Computable.fst)
  have h2 : Computable fun a : List Bool × ι ↦
      Encodable.encode ((a.1.dropWhile id).tail, a.2) :=
    Computable.encode.comp
      (((Primrec.list_tail.comp (Primrec.list_dropWhile Primrec.id)).to_comp.comp
        Computable.fst).pair Computable.snd)
  have h3 : Partrec₂ fun (_ : List Bool × ι) (m : ℕ) ↦
      (Encodable.decode (α := σ) m : Part σ) :=
    (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  exact (Code.eval_part.comp h1 h2).bind h3

/-- The prefix that makes the universal interpreter run the function with code number `n`. -/
def codePrefix (n : ℕ) (p : List Bool) : List Bool := List.replicate n true ++ false :: p

theorem codePrefix_length (n : ℕ) (p : List Bool) :
    (codePrefix n p).length = p.length + (n + 1) := by
  simp [codePrefix]
  omega

theorem codePrefix_takeWhile (n : ℕ) (p : List Bool) :
    ((codePrefix n p).takeWhile id).length = n := by
  induction n with
  | zero => simp [codePrefix]
  | succ n ih =>
    simp [codePrefix, List.replicate_succ]

theorem codePrefix_dropWhile (n : ℕ) (p : List Bool) :
    ((codePrefix n p).dropWhile id).tail = p := by
  induction n with
  | zero => simp [codePrefix]
  | succ n ih =>
    simp [codePrefix, List.replicate_succ]

/-- **Every algorithm has a number** (behind Gilboa, p. 40): the universal interpreter reproduces
any algorithmic interpreter `g`, at the cost of a fixed prefix. -/
theorem universalEval_simulates {g : List Bool → ι →. σ} (hg : Partrec₂ g) :
    ∃ n, ∀ p x, universalEval ι σ (codePrefix n p) x = g p x := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hg
  refine ⟨Encodable.encode c, fun p x ↦ ?_⟩
  rw [universalEval, codePrefix_takeWhile, codePrefix_dropWhile, Denumerable.ofNat_encode, hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.bind_map]
  simp

/-- The universal language for theories that can be coded by numbers. -/
def universalLanguage (Θ : Type*) [Primcodable Θ] : DescriptionLanguage Θ :=
  fun w ↦ universalEval Unit Θ w ()

theorem universalLanguage_partrec : Partrec (universalLanguage Θ) :=
  universalEval_partrec.comp Computable.id (Computable.const ())

/-- A language is universal if its interpreter is an algorithm and every other algorithmic language
is at most a constant better. -/
def IsUniversalLanguage (l : DescriptionLanguage Θ) : Prop :=
  Partrec l ∧ ∀ f : DescriptionLanguage Θ, Partrec f →
    ∃ c : ℕ, ∀ θ, complexity l θ ≤ complexity f θ + c

omit [Primcodable Θ] in
theorem complexity_le_add_of_translate {l l' : DescriptionLanguage Θ} {c : ℕ}
    (t : List Bool → List Bool) (hlen : ∀ p, (t p).length ≤ p.length + c)
    (h : ∀ p θ, θ ∈ l p → θ ∈ l' (t p)) (θ : Θ) :
    complexity l' θ ≤ complexity l θ + c := by
  by_cases hex : ∃ p, θ ∈ l p
  · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    rw [hl]
    refine (complexity_le_length (h p θ hp)).trans ?_
    exact_mod_cast hlen p
  · push Not at hex
    rw [complexity_eq_top_iff.2 hex, top_add]
    exact le_top

/-- **The invariance theorem** (Gilboa, p. 40, in the form that holds for algorithmic languages).
For every algorithmic language there is a constant `c` such that no theory is more than `c` more
complex in the universal language. -/
theorem claim_5_2_3_invariance : IsUniversalLanguage (universalLanguage Θ) := by
  refine ⟨universalLanguage_partrec, fun f hf ↦ ?_⟩
  obtain ⟨n, hn⟩ := universalEval_simulates (ι := Unit) (g := fun p _ ↦ f p)
    (hf.comp Computable.fst).to₂
  refine ⟨n + 1, complexity_le_add_of_translate (codePrefix n)
    (fun p ↦ (codePrefix_length n p).le) fun p θ hθ ↦ ?_⟩
  rw [universalLanguage, hn]
  exact hθ

/-- **Two universal languages differ by a constant** (Gilboa, p. 40): there is one `c` for all
theories. -/
theorem claim_5_2_3_universal_languages_agree {l l' : DescriptionLanguage Θ}
    (hl : IsUniversalLanguage l) (hl' : IsUniversalLanguage l') :
    ∃ c, ComplexityWithin l l' c := by
  obtain ⟨c, hc⟩ := hl.2 l' hl'.1
  obtain ⟨c', hc'⟩ := hl'.2 l hl.1
  refine ⟨max c c', fun θ ↦ ⟨(hc θ).trans ?_, (hc' θ).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- The language `l` with a table of short names added: a program of length `j` smaller than the
length of the table names its `j`-th entry; longer programs are read by `l` after a prefix. -/
def tableLanguage (L : List Θ) (l : DescriptionLanguage Θ) : DescriptionLanguage Θ :=
  fun w ↦ (L[w.length]?).elim (l (w.drop L.length)) Part.some

theorem tableLanguage_partrec (L : List Θ) {l : DescriptionLanguage Θ} (hl : Partrec l) :
    Partrec (tableLanguage L l) := by
  have h1 : Computable fun w : List Bool ↦ L[w.length]? :=
    ((Primrec.list_getElem?₁ L).comp Primrec.list_length).to_comp
  have h2 : Partrec fun w : List Bool ↦ l (w.drop L.length) :=
    hl.comp ((Primrec.list_drop.comp (Primrec.const L.length) Primrec.id).to_comp)
  have h3 := Partrec.sumCasesOn_left (f := fun w : List Bool ↦
      (L[w.length]?).elim (Sum.inl ()) (Sum.inr : Θ → Unit ⊕ Θ))
    (g := fun w _ ↦ l (w.drop L.length)) (h := fun _ θ ↦ θ) ?_ (h2.comp Computable.fst).to₂
    Computable.snd.to₂
  · refine h3.of_eq fun w ↦ ?_
    simp only [tableLanguage]
    cases L[w.length]? <;> rfl
  · refine (Computable.option_casesOn h1 (Computable.const (Sum.inl ()))
      (Computable.sumInr.comp Computable.snd).to₂).of_eq fun w ↦ ?_
    cases L[w.length]? <;> rfl

theorem tableLanguage_universal (L : List Θ) {l : DescriptionLanguage Θ}
    (hl : IsUniversalLanguage l) : IsUniversalLanguage (tableLanguage L l) := by
  refine ⟨tableLanguage_partrec L hl.1, fun f hf ↦ ?_⟩
  obtain ⟨c, hc⟩ := hl.2 f hf
  refine ⟨c + L.length, fun θ ↦ ?_⟩
  have h := complexity_le_add_of_translate (l := l) (l' := tableLanguage L l) (c := L.length)
    (fun p ↦ List.replicate L.length false ++ p) (fun p ↦ by simp [add_comm])
    (fun p θ hθ ↦ by simpa [tableLanguage] using hθ) θ
  refine h.trans ?_
  push_cast
  rw [← add_assoc]
  gcongr
  exact hc θ

omit [Primcodable Θ] in
theorem tableLanguage_complexity {L : List Θ} (hL : L.Nodup) (l : DescriptionLanguage Θ) (j : ℕ)
    (hj : j < L.length) : complexity (tableLanguage L l) L[j] = j := by
  refine le_antisymm ?_ (le_complexity fun w hw ↦ ?_)
  · have h : L[j] ∈ tableLanguage L l (List.replicate j false) := by
      simp [tableLanguage, hj]
    simpa using complexity_le_length h
  · by_cases hlt : w.length < L.length
    · simp only [tableLanguage, List.getElem?_eq_getElem hlt, Option.elim_some,
        Part.mem_some_iff] at hw
      have := (hL.getElem_inj_iff).1 hw
      exact_mod_cast this.le
    · exact_mod_cast hj.le.trans (not_lt.1 hlt)

/-- **Any finite ranking can be produced by the choice of language** (Gilboa, p. 40, for any finite
number of theories). For a list of different theories there is a universal language in which their
complexities increase strictly along the list. -/
theorem claim_5_2_3_any_order (L : List Θ) (hL : L.Nodup) :
    ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
        complexity l L[i] < complexity l L[j] := by
  refine ⟨tableLanguage L (universalLanguage Θ),
    tableLanguage_universal L claim_5_2_3_invariance, fun i j hi hj hij ↦ ?_⟩
  rw [tableLanguage_complexity hL _ i hi, tableLanguage_complexity hL _ j hj]
  exact_mod_cast hij

/-- **The order of quantifiers** (Gilboa, p. 40). Given two different theories there is a universal
language in which the first is simpler, and another in which the second is simpler. -/
theorem claim_5_2_3_either_simpler {θ η : Θ} (h : θ ≠ η) :
    (∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l θ < complexity l η) ∧
      ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l η < complexity l θ := by
  have key : ∀ θ η : Θ, θ ≠ η →
      ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l θ < complexity l η := by
    intro θ η h
    obtain ⟨l, hl, ho⟩ := claim_5_2_3_any_order [θ, η] (by simpa using h)
    exact ⟨l, hl, ho 0 1 (by simp) (by simp) (by simp)⟩
  exact ⟨key θ η h, key η θ h.symm⟩

/-- The universal language as a programming language in the sense of the compiler argument
(Gilboa, p. 40): a program can be run on an input, and joined to it at a cost that depends on the
program only. -/
theorem claim_5_2_3_universal_programming_language (Θ : Type*) [Primcodable Θ] :
    ∃ l : ProgrammingLanguage Θ, l.describe = universalLanguage Θ ∧
      l.run = universalEval (List Bool) (List Bool) := by
  have h : ∀ c : List Bool, ∃ k : ℕ, ∀ p q θ, q ∈ universalEval (List Bool) (List Bool) c p →
      θ ∈ universalLanguage Θ q →
        ∃ r : List Bool, r.length ≤ p.length + k ∧ θ ∈ universalLanguage Θ r := by
    intro c
    have hf : Partrec fun p : List Bool ↦
        (universalEval (List Bool) (List Bool) c p).bind (universalLanguage Θ) :=
      (universalEval_partrec.comp (Computable.const c) Computable.id).bind
        (universalLanguage_partrec.comp Computable.snd).to₂
    obtain ⟨n, hn⟩ := universalEval_simulates (ι := Unit) (hf.comp Computable.fst).to₂
    refine ⟨n + 1, fun p q θ hq hθ ↦ ⟨codePrefix n p, (codePrefix_length n p).le, ?_⟩⟩
    rw [universalLanguage, hn]
    exact Part.mem_bind hq hθ
  choose k hk using h
  exact ⟨⟨universalLanguage Θ, universalEval (List Bool) (List Bool), k, hk⟩, rfl, rfl⟩

/-- A language with long-winded programs: it ignores the first half of the program. -/
def longWinded (l : DescriptionLanguage Θ) : DescriptionLanguage Θ :=
  fun w ↦ l (w.drop (w.length / 2))

omit [Primcodable Θ] in
theorem longWinded_complexity {l : DescriptionLanguage Θ} {θ : Θ} {n : ℕ}
    (h : (n : ℕ∞) < complexity l θ) : ((2 * n : ℕ) : ℕ∞) < complexity (longWinded l) θ := by
  have hle : ((2 * n + 1 : ℕ) : ℕ∞) ≤ complexity (longWinded l) θ := by
    refine le_complexity fun w hw ↦ ?_
    have h1 := h.trans_le (complexity_le_length hw)
    have h2 : n < (w.drop (w.length / 2)).length := by exact_mod_cast h1
    rw [List.length_drop] at h2
    exact_mod_cast (by omega : 2 * n + 1 ≤ w.length)
  refine lt_of_lt_of_le ?_ hle
  exact_mod_cast Nat.lt_succ_self _

/-- **The compiler argument fails as printed** (Gilboa, p. 40). There are two algorithmic languages
for strings, each with a computable translation of its programs into equivalent programs of the
other, for which no constant bounds the difference of the complexities. What is missing is that
a program can be joined to a compiler at a cost that does not depend on the program. -/
theorem claim_5_2_3_compiler_printed_false :
    ∃ l l' : DescriptionLanguage (List Bool), Partrec l ∧ Partrec l' ∧
      (∃ t : List Bool → List Bool, Computable t ∧ ∀ p, l' (t p) = l p) ∧
      (∃ t : List Bool → List Bool, Computable t ∧ ∀ p, l (t p) = l' p) ∧
      ¬ ∃ c : ℕ, ∀ θ, complexity l' θ ≤ complexity l θ + c := by
  have hhalf : Computable fun w : List Bool ↦ w.drop (w.length / 2) :=
    (Primrec.list_drop.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp
  refine ⟨Part.some, longWinded Part.some, Partrec.some, Partrec.some.comp hhalf,
    ⟨fun p ↦ p ++ p, Computable.list_append.comp Computable.id Computable.id, fun p ↦ ?_⟩,
    ⟨_, hhalf, fun p ↦ rfl⟩, ?_⟩
  · have h : (p ++ p).length / 2 = p.length := by
      rw [List.length_append]
      omega
    change Part.some ((p ++ p).drop ((p ++ p).length / 2)) = Part.some p
    rw [h, List.drop_left]
  · rintro ⟨c, hc⟩
    have hid : ∀ x : List Bool, complexity Part.some x = x.length := by
      intro x
      refine le_antisymm (complexity_le_length (Part.mem_some x)) (le_complexity fun w hw ↦ ?_)
      rw [Part.mem_some_iff.1 hw]
    have h1 := hc (List.replicate (c + 2) false)
    have h2 := longWinded_complexity (l := Part.some) (θ := List.replicate (c + 2) false)
      (n := c + 1) (by rw [hid, List.length_replicate]; exact_mod_cast Nat.lt_succ_self _)
    rw [hid, List.length_replicate] at h1
    have h3 : 2 * (c + 1) < c + 2 + c := by exact_mod_cast h2.trans_le h1
    omega

/-- **The silly machine** (Gilboa, p. 37). A string can always be described by writing it out: its
complexity in a universal language is at most its length plus a constant. -/
theorem claim_5_2_3_write_it_out {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) : ∃ c : ℕ, ∀ x, complexity l x ≤ x.length + c := by
  obtain ⟨c, hc⟩ := hl.2 Part.some Partrec.some
  refine ⟨c, fun x ↦ (hc x).trans ?_⟩
  gcongr
  exact complexity_le_length (Part.mem_some x)

/-- The number written in binary, last digit first, by a string. -/
def binaryNumber (w : List Bool) : ℕ := w.foldr (fun b a ↦ 2 * a + cond b 1 0) 0

theorem binaryNumber_primrec : Primrec binaryNumber :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))).to₂

theorem binaryNumber_surjective (n : ℕ) :
    ∃ w, binaryNumber w = n ∧ w.length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · exact ⟨[], rfl, by simp⟩
      · exact ⟨[true], rfl, by simp⟩
    · obtain ⟨w, hw, hl⟩ := ih (n / 2) (by omega)
      refine ⟨decide (n % 2 = 1) :: w, ?_, ?_⟩
      · have : binaryNumber (decide (n % 2 = 1) :: w) =
            2 * binaryNumber w + cond (decide (n % 2 = 1)) 1 0 := rfl
        rw [this, hw]
        rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
      · rw [Nat.log_of_one_lt_of_le (by norm_num) h, List.length_cons]
        omega

/-- The first `n` terms of a sequence of bits, as a string. -/
def sequencePrefix (s : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map s

theorem sequencePrefix_computable {s : ℕ → Bool} (hs : Computable s) :
    Computable (sequencePrefix s) := by
  have h : Computable fun n : ℕ ↦
      (Nat.rec [] (fun k r ↦ r ++ [s k]) n : List Bool) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hs.comp (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [sequencePrefix, List.range_succ, List.map_append] at ih ⊢; rw [ih]; rfl

/-- A computable family of strings indexed by numbers has logarithmic complexity. -/
theorem complexity_computable_family {l : DescriptionLanguage Θ} (hl : IsUniversalLanguage l)
    {f : ℕ →. Θ} (hf : Partrec f) :
    ∃ c : ℕ, ∀ n, ∀ θ ∈ f n, complexity l θ ≤ (Nat.log 2 n + c : ℕ) := by
  obtain ⟨c, hc⟩ := hl.2 (fun w ↦ f (binaryNumber w)) (hf.comp binaryNumber_primrec.to_comp)
  refine ⟨1 + c, fun n θ hθ ↦ (hc θ).trans ?_⟩
  obtain ⟨w, rfl, hw⟩ := binaryNumber_surjective n
  calc _ ≤ (w.length : ℕ∞) + c := by
        gcongr
        exact complexity_le_length (l := fun w ↦ f (binaryNumber w)) hθ
    _ ≤ _ := by exact_mod_cast (by omega : w.length + c ≤ Nat.log 2 (binaryNumber w) + (1 + c))

/-- **Any algorithmic pattern has a short description** (Gilboa, p. 38). For a computable sequence
of bits, the string of its first `n` terms has complexity at most `log₂ n` plus a constant, however
far the sequence is continued. -/
theorem claim_5_2_3_patterns_are_simple {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) {s : ℕ → Bool} (hs : Computable s) :
    ∃ c : ℕ, ∀ n, complexity l (sequencePrefix s n) ≤ (Nat.log 2 n + c : ℕ) := by
  obtain ⟨c, hc⟩ := complexity_computable_family hl
    (f := fun n ↦ Part.some (sequencePrefix s n)) (sequencePrefix_computable hs).partrec
  exact ⟨c, fun n ↦ hc n _ (Part.mem_some _)⟩

/-- The language for infinite sequences given by an interpreter: a program describes the sequence
`f` if it computes `f n` from every `n`. -/
def sequenceLanguage (g : List Bool → ℕ →. Bool) : DescriptionLanguage (ℕ → Bool) :=
  fun w ↦ ⟨∀ n, (g w n).Dom, fun h n ↦ (g w n).get (h n)⟩

theorem mem_sequenceLanguage {g : List Bool → ℕ →. Bool} {w : List Bool} {f : ℕ → Bool} :
    f ∈ sequenceLanguage g w ↔ ∀ n, f n ∈ g w n := by
  constructor
  · rintro ⟨h, rfl⟩ n
    exact Part.get_mem (h n)
  · intro h
    exact ⟨fun n ↦ Part.dom_iff_mem.2 ⟨_, h n⟩, funext fun n ↦ Part.get_eq_of_mem (h n) _⟩

/-- **Theories about an infinite sequence** (Gilboa, pp. 38, 40). Every computable infinite sequence
has a finite program in the universal language for sequences, and no algorithmic language is more
than a constant better. -/
theorem claim_5_2_3_infinite_sequences :
    (∀ f : ℕ → Bool, Computable f → complexity (sequenceLanguage (universalEval ℕ Bool)) f ≠ ⊤) ∧
      ∀ g : List Bool → ℕ →. Bool, Partrec₂ g → ∃ c : ℕ, ∀ f,
        complexity (sequenceLanguage (universalEval ℕ Bool)) f ≤
          complexity (sequenceLanguage g) f + c := by
  have h2 : ∀ g : List Bool → ℕ →. Bool, Partrec₂ g → ∃ c : ℕ, ∀ f,
      complexity (sequenceLanguage (universalEval ℕ Bool)) f ≤
        complexity (sequenceLanguage g) f + c := by
    intro g hg
    obtain ⟨n, hn⟩ := universalEval_simulates hg
    refine ⟨n + 1, fun f ↦ ?_⟩
    by_cases hex : ∃ p, f ∈ sequenceLanguage g p
    · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
      rw [hl]
      have h : f ∈ sequenceLanguage (universalEval ℕ Bool) (codePrefix n p) := by
        refine mem_sequenceLanguage.2 fun k ↦ ?_
        rw [hn]
        exact mem_sequenceLanguage.1 hp k
      refine (complexity_le_length h).trans ?_
      rw [codePrefix_length]
      exact_mod_cast le_rfl
    · push Not at hex
      rw [complexity_eq_top_iff.2 hex, top_add]
      exact le_top
  refine ⟨fun f hf htop ↦ ?_, h2⟩
  obtain ⟨c, hc⟩ := h2 (fun _ n ↦ Part.some (f n)) (hf.comp Computable.snd).partrec.to₂
  have h3 : complexity (sequenceLanguage fun _ n ↦ Part.some (f n)) f ≤ 0 := by
    have : f ∈ sequenceLanguage (fun _ n ↦ Part.some (f n)) [] :=
      mem_sequenceLanguage.2 fun n ↦ Part.mem_some _
    simpa using complexity_le_length this
  have h4 := (hc f).trans (add_le_add_left h3 (c : ℕ∞))
  rw [htop, zero_add] at h4
  exact ENat.natCast_ne_top _ (top_le_iff.1 h4)

/-- **Complexity is not computable** (an addition to Gilboa, pp. 37-40). For no universal language
is there an algorithm that returns the complexity of every string. -/
theorem claim_5_2_3_not_computable {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) :
    ¬ ∃ k : List Bool → ℕ, Computable k ∧ ∀ x, complexity l x = k x := by
  rintro ⟨k, hk, hkl⟩
  let test : ℕ → ℕ → Bool := fun m i ↦
    ((Encodable.decode (α := List Bool) i).map fun x ↦ decide (m ≤ k x)).getD false
  have htest : Computable₂ test := by
    refine Computable.option_getD ?_ (Computable.const false)
    refine Computable.option_map (Computable.decode.comp Computable.snd) ?_
    exact (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp Computable.fst)
      (hk.comp Computable.snd)).to₂
  let f : ℕ →. List Bool := fun m ↦
    (Nat.rfind fun i ↦ Part.some (test m i)).bind fun i ↦
      (Encodable.decode (α := List Bool) i : Part (List Bool))
  have hf : Partrec f := by
    refine Partrec.bind (Partrec.rfind htest.partrec₂) ?_
    exact (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  have hfm : ∀ m, ∃ x ∈ f m, m ≤ k x := by
    intro m
    obtain ⟨x, -, hx⟩ := claim_5_2_3_random_strings_exist l m
    rw [hkl] at hx
    have hx' : m ≤ k x := by exact_mod_cast hx
    have htx : test m (Encodable.encode x) = true := by simp [test, hx']
    obtain ⟨i, hi, -⟩ := Nat.rfind_min' (p := test m) htx
    have hti : test m i = true := by simpa using Nat.rfind_spec hi
    cases hd : Encodable.decode (α := List Bool) i with
    | none => simp [test, hd] at hti
    | some y =>
      refine ⟨y, Part.mem_bind hi (by simp [hd]), ?_⟩
      simpa [test, hd] using hti
  obtain ⟨c, hc⟩ := complexity_computable_family hl hf
  obtain ⟨x, hx, hle⟩ := hfm (2 ^ (c + 1))
  have h1 := hc _ x hx
  rw [hkl, Nat.log_pow (by norm_num)] at h1
  have h2 : k x ≤ c + 1 + c := by exact_mod_cast h1
  have h3 : c < 2 ^ c := Nat.lt_two_pow_self
  rw [pow_succ] at hle
  omega

end Gilboa.StatesEvidence
