/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.UniversalLanguage
import Mathlib.Analysis.Real.Cardinality

/-!
# Grue and bleen

Gilboa, Sections 5.2.2 and 5.2.4 (pp. 34-36, 40-47). A theory is a function from periods to
`{0, 1}`. Green is constantly one and blue constantly zero; grue is green up to `T` and blue
afterwards, and bleen the reverse. This module proves

* that data up to `T` fit a continuum of theories, some of which disagree with a given one in every
  later period;
* formulas (5) and (6), and the symmetry that makes them equally complex when only functions have
  names;
* that names for the two values, even as variables, break the symmetry;
* that in every fixed language grue is more complex than green once `T` is large (footnote 19),
  while for each `T` there is a universal language in which grue is the simpler of the two.
-/

namespace Gilboa.StatesEvidence

/-- The theory "green whenever tested" (Gilboa, (1)). -/
def green : ℕ → Bool := fun _ ↦ true

/-- The theory "blue whenever tested" (Gilboa, (3)). -/
def blue : ℕ → Bool := fun _ ↦ false

/-- The theory "grue whenever tested" (Gilboa, (2)). -/
def grue (T : ℕ) : ℕ → Bool := fun i ↦ if i ≤ T then true else false

/-- The theory "bleen whenever tested" (Gilboa, (4)). -/
def bleen (T : ℕ) : ℕ → Bool := fun i ↦ if i ≤ T then false else true

/-- The theory that follows `f` up to period `T` and `g` afterwards. -/
def spliceAt {α : Type*} (T : ℕ) (f g : ℕ → α) : ℕ → α := fun i ↦ if i ≤ T then f i else g i

/-- Goodman's change of vocabulary: exchange the two colours after period `T`. -/
def recolour (T : ℕ) (f : ℕ → Bool) : ℕ → Bool := fun i ↦ if i ≤ T then f i else !f i

/-- **No logical justification of induction** (Gilboa, pp. 33, 41, problem (i)). Whatever has been
observed up to `T`, and whatever theory `f` fits it, there is a course of events with the same past
in which `f` is wrong in every later period. -/
theorem claim_5_2_4_no_justification (T : ℕ) (x f : ℕ → Bool) (hf : ∀ i ≤ T, f i = x i) :
    ∃ y : ℕ → Bool, (∀ i ≤ T, y i = x i) ∧ ∀ i, T < i → y i ≠ f i := by
  refine ⟨recolour T f, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [recolour, hi, hf i hi]
  · simp [recolour, not_le.2 hi]

/-- **Many ways to generalize** (Gilboa, p. 41, problem (ii)): the theories that fit the
observations up to `T` form a continuum. -/
theorem claim_5_2_4_continuum_of_theories (T : ℕ) (x : ℕ → Bool) :
    Cardinal.mk {f : ℕ → Bool | ∀ i ≤ T, f i = x i} = Cardinal.continuum := by
  have h : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq h) ?_
  rw [← h]
  refine Cardinal.mk_le_of_injective (f := fun g : ℕ → Bool ↦
    (⟨fun i ↦ if i ≤ T then x i else g (i - (T + 1)), fun i hi ↦ by simp [hi]⟩ :
      {f : ℕ → Bool | ∀ i ≤ T, f i = x i})) fun g g' hg ↦ funext fun n ↦ ?_
  have h1 := congrFun (congrArg Subtype.val hg) (n + (T + 1))
  have h2 : ¬ n + (T + 1) ≤ T := by omega
  simpa [h2] using h1

/-- **Green and grue fit the same data** (Gilboa, p. 35): they agree up to `T` and disagree in every
later period. -/
theorem claim_5_2_2_same_data (T i : ℕ) :
    (i ≤ T → grue T i = green i ∧ bleen T i = blue i) ∧
      (T < i → grue T i ≠ green i ∧ bleen T i ≠ blue i) := by
  constructor
  · intro h
    simp [grue, green, bleen, blue, h]
  · intro h
    simp [grue, green, bleen, blue, not_le.2 h]

/-- **Formula (5)** (Gilboa, p. 44): grue and bleen in terms of green and blue. -/
theorem formula_5 (T : ℕ) :
    grue T = spliceAt T green blue ∧ bleen T = spliceAt T blue green := ⟨rfl, rfl⟩

/-- **Formula (6)** (Gilboa, p. 44): green and blue in terms of grue and bleen. -/
theorem formula_6 (T : ℕ) :
    green = spliceAt T (grue T) (bleen T) ∧ blue = spliceAt T (bleen T) (grue T) := by
  constructor <;> funext i <;> by_cases h : i ≤ T <;> simp [green, blue, grue, bleen, spliceAt, h]

/-- **The change of vocabulary** (Gilboa, p. 44). Exchanging the colours after `T` is its own
inverse, takes green to grue and blue to bleen, and respects definitions by cases at `T`. So it
turns formula (5) into formula (6). -/
theorem claim_5_2_4_symmetry (T : ℕ) :
    (∀ f, recolour T (recolour T f) = f) ∧ recolour T green = grue T ∧
      recolour T blue = bleen T ∧
      ∀ f g, recolour T (spliceAt T f g) = spliceAt T (recolour T f) (recolour T g) := by
  refine ⟨fun f ↦ ?_, ?_, ?_, fun f g ↦ ?_⟩ <;> funext i <;> by_cases h : i ≤ T <;>
    simp [recolour, green, grue, blue, bleen, spliceAt, h]

/-- **Formulas (5) and (6) are equally complex** (Gilboa, p. 44). Take a language whose programs may
use two names for functions, and whose interpretation commutes with the change of vocabulary. Then
grue is as complex in terms of green and blue as green is in terms of grue and bleen, and green in
terms of green and blue is as complex as grue in terms of grue and bleen. -/
theorem claim_5_2_4_equally_complex (T : ℕ)
    (l : (Bool → ℕ → Bool) → DescriptionLanguage (ℕ → Bool))
    (hl : ∀ names p f, f ∈ l names p → recolour T f ∈ l (fun b ↦ recolour T (names b)) p) :
    complexity (l fun b ↦ cond b green blue) (grue T) =
        complexity (l fun b ↦ cond b (grue T) (bleen T)) green ∧
      complexity (l fun b ↦ cond b green blue) green =
        complexity (l fun b ↦ cond b (grue T) (bleen T)) (grue T) := by
  obtain ⟨hinv, hg, hb, -⟩ := claim_5_2_4_symmetry T
  have hg' : recolour T (grue T) = green := by rw [← hg, hinv]
  have hb' : recolour T (bleen T) = blue := by rw [← hb, hinv]
  have h1 : (fun b ↦ recolour T (cond b green blue)) = fun b ↦ cond b (grue T) (bleen T) := by
    funext b
    cases b <;> simp [hg, hb]
  have h2 : (fun b ↦ recolour T (cond b (grue T) (bleen T))) = fun b ↦ cond b green blue := by
    funext b
    cases b <;> simp [hg', hb']
  have key : ∀ f, complexity (l fun b ↦ cond b green blue) f =
      complexity (l fun b ↦ cond b (grue T) (bleen T)) (recolour T f) := by
    intro f
    refine le_antisymm (le_complexity fun p hp ↦ ?_) (le_complexity fun p hp ↦ ?_)
    · have := hl _ _ _ hp
      rw [h2, hinv] at this
      exact complexity_le_length this
    · have := hl _ _ _ hp
      rw [h1] at this
      exact complexity_le_length this
  constructor
  · rw [key, hg']
  · rw [key, hg]

/-- A small language with names for two functions only: the program `[b]` is the function named `b`,
and `[b, c]` is "`b` up to `T` and `c` afterwards". -/
def twoNameLanguage (T : ℕ) (names : Bool → ℕ → Bool) : DescriptionLanguage (ℕ → Bool)
  | [b] => Part.some (names b)
  | [b, c] => Part.some (spliceAt T (names b) (names c))
  | _ => Part.none

/-- The small language satisfies the hypothesis of `claim_5_2_4_equally_complex`. -/
theorem twoNameLanguage_equivariant (T : ℕ) (names : Bool → ℕ → Bool) (p : List Bool)
    (f : ℕ → Bool) (hf : f ∈ twoNameLanguage T names p) :
    recolour T f ∈ twoNameLanguage T (fun b ↦ recolour T (names b)) p := by
  match p, hf with
  | [b], hf =>
    rw [Part.mem_some_iff.1 hf]
    exact Part.mem_some _
  | [b, c], hf =>
    rw [Part.mem_some_iff.1 hf, (claim_5_2_4_symmetry T).2.2.2]
    exact Part.mem_some _

theorem twoNameLanguage_complexity (T : ℕ) {f g : ℕ → Bool} (hne : spliceAt T f g ≠ f)
    (hne' : spliceAt T f g ≠ g) :
    complexity (twoNameLanguage T fun b ↦ cond b f g) f = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b f g) (spliceAt T f g) = 2 := by
  constructor
  · refine le_antisymm (complexity_le_length (p := [true]) (Part.mem_some _)) ?_
    refine le_complexity fun p hp ↦ ?_
    match p, hp with
    | b :: p, _ => simp
  · refine le_antisymm (complexity_le_length (p := [true, false]) (Part.mem_some _)) ?_
    refine le_complexity fun p hp ↦ ?_
    match p, hp with
    | [true], hp => exact absurd (Part.mem_some_iff.1 hp) hne
    | [false], hp => exact absurd (Part.mem_some_iff.1 hp) hne'
    | b :: c :: p, _ =>
      simp only [List.length_cons]
      exact_mod_cast (by omega : 2 ≤ p.length + 1 + 1)

/-- **The choice of primitives decides** (Gilboa, pp. 35, 43-44). In the small language with names
for green and blue, green is simpler than grue; with names for grue and bleen, grue is simpler than
green, by the same numbers. -/
theorem claim_5_2_2_primitives (T : ℕ) :
    (complexity (twoNameLanguage T fun b ↦ cond b green blue) green = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b green blue) (grue T) = 2) ∧
      complexity (twoNameLanguage T fun b ↦ cond b (grue T) (bleen T)) (grue T) = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b (grue T) (bleen T)) green = 2 := by
  have h := twoNameLanguage_complexity T (f := green) (g := blue)
    (fun h ↦ by simpa [spliceAt, green, blue] using congrFun h (T + 1))
    (fun h ↦ by simpa [spliceAt, green, blue] using congrFun h 0)
  have h' := claim_5_2_4_equally_complex T (twoNameLanguage T) (twoNameLanguage_equivariant T)
  exact ⟨h, by rw [← h'.2]; exact h.1, by rw [← h'.1]; exact h.2⟩

/-- **Values defined by variables** (Gilboa, p. 45). If a language contains grue and may refer to
its first value, it has names for both values: with `x = f(1)` and `y = 1 - f(1)`, green is
constantly `x`, and grue is `x` up to `T` and `y` afterwards. The same holds if it contains green
instead. -/
theorem claim_5_2_4_values_by_variables {T : ℕ} (hT : 1 ≤ T) :
    ((grue T 1 = true ∧ (!grue T 1) = false) ∧ (green = fun _ ↦ grue T 1) ∧
      grue T = spliceAt T (fun _ ↦ grue T 1) fun _ ↦ !grue T 1) ∧
      ((green = fun _ ↦ green 1) ∧ grue T = spliceAt T (fun _ ↦ green 1) fun _ ↦ !green 1) := by
  have h : grue T 1 = true := by simp [grue, hT]
  refine ⟨⟨by simp [h], ?_, ?_⟩, rfl, rfl⟩
  · rw [h]
    rfl
  · rw [h]
    rfl

theorem grue_injective : Function.Injective grue := by
  intro S T h
  by_contra hne
  wlog hlt : S < T generalizing S T
  · exact this h.symm (Ne.symm hne) (by omega)
  have := congrFun h T
  simp [grue, not_le.2 hlt] at this

/-- **Grue is more complex than green for large `T`** (Gilboa, footnote 19, p. 43). In every
language that can describe green at all there is a `T₀` such that grue is more complex than green
for every `T ≥ T₀`. The language is fixed before `T`. -/
theorem claim_5_2_4_grue_more_complex (l : DescriptionLanguage (ℕ → Bool))
    (hgreen : complexity l green ≠ ⊤) :
    ∃ T₀, ∀ T ≥ T₀, complexity l green < complexity l (grue T) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hgreen
  obtain ⟨N, hN⟩ := complexity_eventually_gt l grue_injective n
  refine ⟨N, fun T hT ↦ ?_⟩
  rw [← hn]
  exact hN T hT

/-- Footnote 19 (Gilboa, p. 43) for the universal language for sequences, in which green has a
finite description. -/
theorem claim_5_2_4_grue_more_complex_universal :
    ∃ T₀, ∀ T ≥ T₀, complexity (sequenceLanguage (universalEval ℕ Bool)) green <
      complexity (sequenceLanguage (universalEval ℕ Bool)) (grue T) :=
  claim_5_2_4_grue_more_complex _
    (claim_5_2_3_infinite_sequences.1 _ (Computable.const true))

/-- **For a given `T` a language can favour grue** (Gilboa, pp. 35, 40, 45). For every `T` there is
an algorithmic language for sequences that is at most a constant worse than any other, and in
which grue is simpler than green. -/
theorem claim_5_2_4_language_favouring_grue (T : ℕ) :
    ∃ g : List Bool → ℕ →. Bool, Partrec₂ g ∧
      (∀ g' : List Bool → ℕ →. Bool, Partrec₂ g' → ∃ c : ℕ, ∀ f,
        complexity (sequenceLanguage g) f ≤ complexity (sequenceLanguage g') f + c) ∧
      complexity (sequenceLanguage g) (grue T) < complexity (sequenceLanguage g) green := by
  let g : List Bool → ℕ →. Bool := fun w n ↦
    Nat.casesOn w.length (Part.some (decide (n ≤ T))) fun _ ↦ universalEval ℕ Bool w.tail n
  have hg : Partrec₂ g := by
    have h1 : Computable fun a : List Bool × ℕ ↦ a.1.length :=
      (Primrec.list_length.comp Primrec.fst).to_comp
    have h2 : Computable fun a : List Bool × ℕ ↦ decide (a.2 ≤ T) :=
      (Primrec.nat_le.decide.comp Primrec.snd (Primrec.const T)).to_comp
    have h3 : Partrec₂ fun (a : List Bool × ℕ) (_ : ℕ) ↦ universalEval ℕ Bool a.1.tail a.2 :=
      (universalEval_partrec.comp ((Primrec.list_tail.comp Primrec.fst).to_comp.comp
        Computable.fst) (Computable.snd.comp Computable.fst)).to₂
    exact Partrec.nat_casesOn_right h1 h2 h3
  have hgrue : grue T ∈ sequenceLanguage g [] := by
    refine mem_sequenceLanguage.2 fun n ↦ ?_
    simp only [g, List.length_nil, grue]
    by_cases h : n ≤ T <;> simp [h]
  refine ⟨g, hg, fun g' hg' ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := claim_5_2_3_infinite_sequences.2 g' hg'
    refine ⟨c + 1, fun f ↦ ?_⟩
    have h := complexity_le_add_of_translate (l := sequenceLanguage (universalEval ℕ Bool))
      (l' := sequenceLanguage g) (c := 1) (fun p ↦ false :: p) (fun p ↦ by simp)
      (fun p f hf ↦ mem_sequenceLanguage.2 fun n ↦ by
        simpa [g] using mem_sequenceLanguage.1 hf n) f
    refine h.trans ?_
    push_cast
    rw [← add_assoc]
    gcongr
    exact hc f
  · have h0 : complexity (sequenceLanguage g) (grue T) ≤ 0 := by
      simpa using complexity_le_length hgrue
    refine lt_of_le_of_lt h0 ?_
    have h1 : (1 : ℕ∞) ≤ complexity (sequenceLanguage g) green := by
      refine le_complexity fun p hp ↦ ?_
      match p, hp with
      | [], hp =>
        have := Part.mem_unique hp hgrue
        have h2 := congrFun this (T + 1)
        simp [green, grue] at h2
      | b :: p, _ => simp
    exact lt_of_lt_of_le zero_lt_one h1

end Gilboa.StatesEvidence
