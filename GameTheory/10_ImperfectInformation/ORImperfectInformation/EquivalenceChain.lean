/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.EquivalenceExamples

/-!
# The chain of transformations of Figures 210.1 and 211.1 (O&R §11.2, pp. 209-211)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, claim 11.2 (p): starting
with the game at the top of Figure 210.1, a series of transformations, each an instance of one of
the four principles, leads to the game with simultaneous moves at the bottom of Figure 211.1.

## The games

Actions are `0` (left) and `1` (right); player 1 is `0`, player 2 is `1`; the letters
`o¹, …, o⁵` are `0, …, 4`. `f210G1` is the top game of Figure 210.1, `f210G2`, `f210G3`,
`f210G4` the next three games of Figure 210.1, `f210G5` the top game of Figure 211.1,
`f210G6` the middle one, and `f210G9` the bottom one. `f210G5a`, `f210G5b` are the games after
removing one and two of the "three superfluous moves" (at `(r, r)`, then at `(ℓ, ℓ)`; the third
is at `(ℓ, r)`), and `f210G7`, `f210G8` the games after the first and second coalescing
(player 1's two moves; then player 2's moves after `ℓ`, then after `r`). Coalescing names the
new actions `Sum.inr b`, so the action types of `f210G7`, `f210G8`, `f210G9` are
`Fin 2 ⊕ Fin 2` and its iterates.

## Main result

* `f210_step1`-`f210_step8c`: each of the ten transformations is an instance of a principle:
  superfluous moves (`f210_step1`, `f210_step3`, `f210_step4a`, `f210_step4b`, `f210_step4c`),
  interchange (`f210_step2`), inflation-deflation (`f210_step5`), coalescing (`f210_step6`,
  `f210_step7`, `f210_step8`).
* `claim_11_2_p`: the top game of Figure 210.1 and the bottom game of Figure 211.1 are
  equivalent according to the principles and have the same reduced strategic form; in the
  latter player 2 moves once, not informed of player 1's move.

## Departures

The book counts thirteen transformations ("coalescing moves (six times)"). Coalescing as the
book defines it (p. 208) acts on a whole information set: player 1's two moves are coalesced in
one step and player 2's two moves in two steps (one for each of her first actions), so three
coalescings suffice and the chain has ten steps.
-/

namespace OR.ImperfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {A : Type*}

/-! ### Building blocks -/

/-- The information sets given by a list: the member containing `h` (empty if none). -/
def setsInfo [DecidableEq A] (sets : List (List (List A))) (h : List A) : List (List A) :=
  (sets.find? fun S => S.any fun x => decide (x = h)).getD []

/-- The player function of the first two games: player 2 after `ℓ` and after `r`. -/
def f210PA : List (Fin 2) → Fin 2
  | [0] => 1
  | [1] => 1
  | _ => 0

/-- The player function of the third game: player 2 after `ℓ` and after `(r, ·)`. -/
def f210PB : List (Fin 2) → Fin 2
  | [0] => 1
  | [1, 0] => 1
  | [1, 1] => 1
  | _ => 0

/-- The player function of the fourth to sixth games: player 1 at `∅` and after `r`. -/
def f210PC : List (Fin 2) → Fin 2
  | [] => 0
  | [1] => 0
  | _ => 1

/-- The player function of the coalesced games: player 1 at `∅`, player 2 elsewhere. -/
def f210PR : List A → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The actions after the first coalescing. -/
abbrev f210T1 : Type := Fin 2 ⊕ Fin 2

/-- The actions after the second coalescing. -/
abbrev f210T2 : Type := f210T1 ⊕ f210T1

/-- The actions after the third coalescing. -/
abbrev f210T3 : Type := f210T2 ⊕ f210T2

/-! ### Coalescing at an information set given by a list: decidable descriptions -/

/-- Decoding a history of `Γ` into the game coalesced at the information set listed by `L` with
the move `a` (`p` is the part already read; `pend` says that it ends with `a` at a member of
`L`, so the next action `b` is the new action `ab`). -/
def coalDecodeAux [DecidableEq A] (L : List (List A)) (a : A) :
    Bool → List A → List A → List (A ⊕ A)
  | pend, _, [] => if pend then [Sum.inl a] else []
  | pend, p, c :: r =>
    if pend then Sum.inr c :: coalDecodeAux L a false (p ++ [c]) r
    else if p ∈ L ∧ c = a then coalDecodeAux L a true (p ++ [c]) r
    else Sum.inl c :: coalDecodeAux L a false (p ++ [c]) r

/-- Well-formedness of a history of the coalesced game, computably (`p` the part read). -/
def coalWFb [DecidableEq A] (L : List (List A)) (a : A) : List A → List (A ⊕ A) → Bool
  | _, [] => true
  | p, Sum.inl c :: g => !(decide (p ∈ L) && decide (c = a)) && coalWFb L a (p ++ [c]) g
  | p, Sum.inr b :: g => decide (p ∈ L) && coalWFb L a (p ++ [a, b]) g

theorem coalExp_cons (a : A) (x : A ⊕ A) (g : List (A ⊕ A)) :
    coalExp a (x :: g) = coalDec a x ++ coalExp a g := by
  simp [coalExp]

theorem coalDecodeAux_coalExp [DecidableEq A] {L : List (List A)} {a : A} :
    ∀ (g g0 : List (A ⊕ A)), CoalWF {x | x ∈ L} a (g0 ++ g) →
      coalDecodeAux L a false (coalExp a g0) (coalExp a g) = g
  | [], _, _ => by simp [coalDecodeAux]
  | Sum.inl c :: g, g0, hw => by
    have h1 := (hw g0 (Sum.inl c) (by simp)).1
    have hne : ¬ (coalExp a g0 ∈ L ∧ c = a) := fun ⟨hL, e⟩ => h1 hL (by rw [e])
    have ih := coalDecodeAux_coalExp g (g0 ++ [Sum.inl c]) (by simpa using hw)
    rw [coalExp_concat, coalDec_inl] at ih
    simp only [coalExp_cons, coalDec_inl, List.singleton_append, coalDecodeAux,
      Bool.false_eq_true, ↓reduceIte, hne, ih]
  | Sum.inr b :: g, g0, hw => by
    have h2 : coalExp a g0 ∈ L := (hw g0 (Sum.inr b) (by simp)).2 b rfl
    have ih := coalDecodeAux_coalExp g (g0 ++ [Sum.inr b]) (by simpa using hw)
    rw [coalExp_concat, coalDec_inr] at ih
    have e : coalExp a (Sum.inr b :: g) = a :: b :: coalExp a g := by
      simp [coalExp_cons]
    rw [e]
    simp only [coalDecodeAux, Bool.false_eq_true, ↓reduceIte, h2, and_self, List.append_assoc,
      List.singleton_append, ih]

theorem coalWFb_inl [DecidableEq A] (L : List (List A)) (a : A) (p : List A) (c : A)
    (g : List (A ⊕ A)) : coalWFb L a p (Sum.inl c :: g) = true ↔
      ¬ (p ∈ L ∧ c = a) ∧ coalWFb L a (p ++ [c]) g = true := by
  simp only [coalWFb, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_and_or]

theorem coalWFb_inr [DecidableEq A] (L : List (List A)) (a : A) (p : List A) (b : A)
    (g : List (A ⊕ A)) : coalWFb L a p (Sum.inr b :: g) = true ↔
      p ∈ L ∧ coalWFb L a (p ++ [a, b]) g = true := by
  simp [coalWFb]

theorem coalWF_append_iff [DecidableEq A] {L : List (List A)} {a : A} :
    ∀ (g g0 : List (A ⊕ A)), CoalWF {x | x ∈ L} a (g0 ++ g) ↔
      CoalWF {x | x ∈ L} a g0 ∧ coalWFb L a (coalExp a g0) g = true
  | [], g0 => by simp [coalWFb]
  | x :: g, g0 => by
    have e : g0 ++ x :: g = (g0 ++ [x]) ++ g := by simp
    rw [e, coalWF_append_iff g (g0 ++ [x]), coalWF_concat, coalExp_concat]
    rcases x with c | b
    · rw [coalWFb_inl, coalDec_inl]
      constructor
      · rintro ⟨⟨hw, h1, -⟩, h3⟩
        exact ⟨hw, fun ⟨hL, e⟩ => h1 hL (by rw [e]), h3⟩
      · rintro ⟨hw, h1, h3⟩
        exact ⟨⟨hw, fun hL e => h1 ⟨hL, Sum.inl_injective e⟩, fun _ e => by simp at e⟩, h3⟩
    · rw [coalWFb_inr, coalDec_inr]
      constructor
      · rintro ⟨⟨hw, -, h2⟩, h3⟩
        exact ⟨hw, h2 b rfl, h3⟩
      · rintro ⟨hw, h1, h3⟩
        exact ⟨⟨hw, fun _ e => by simp at e, fun _ _ => h1⟩, h3⟩

theorem coalWF_iff_coalWFb [DecidableEq A] {L : List (List A)} {a : A} (g : List (A ⊕ A)) :
    CoalWF {x | x ∈ L} a g ↔ coalWFb L a [] g = true := by
  have h := coalWF_append_iff (L := L) (a := a) g []
  simp only [List.nil_append, coalExp_nil] at h
  rw [h]
  have h0 : CoalWF {x | x ∈ L} a [] := fun p x hp => by simp at hp
  simp [h0]

/-- The histories of a game coalesced at the information set listed by `L`, from finite
lists. -/
theorem mem_iff_coalDecode [DecidableEq A] {a : A} {L : List (List A)} {HL : List (List A)}
    {HL' : List (List (A ⊕ A))}
    (h1 : ∀ y ∈ HL', coalExp a y ∈ HL ∧ coalWFb L a [] y = true)
    (h2 : ∀ y ∈ HL, coalWFb L a [] (coalDecodeAux L a false [] y) = true →
      coalExp a (coalDecodeAux L a false [] y) = y → coalDecodeAux L a false [] y ∈ HL')
    (g : List (A ⊕ A)) :
    g ∈ HL' ↔ coalExp a g ∈ HL ∧ CoalWF {x | x ∈ L} a g := by
  rw [coalWF_iff_coalWFb]
  constructor
  · exact h1 g
  · rintro ⟨hL, hw⟩
    have e : coalDecodeAux L a false [] (coalExp a g) = g :=
      coalDecodeAux_coalExp g [] (by simpa using (coalWF_iff_coalWFb g).mpr hw)
    have := h2 _ hL (by rw [e]; exact hw) (by rw [e])
    rwa [e] at this

/-! ### The games -/

/-- The histories of the game `f210G1` (Figures 210.1/211.1). -/
def f210G1Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G1`. -/
noncomputable abbrev f210G1Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G1Hist (by decide) (by decide) f210PA

/-- An information set of `f210G1`. -/
def f210G1S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G1`. -/
def f210G1S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G1`. -/
def f210G1S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G1`. -/
def f210G1S3 : List (List (Fin 2)) :=
  [[1, 1]]

/-- The information sets of `f210G1`. -/
def f210G1Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G1S0, f210G1S1, f210G1S2, f210G1S3]

/-- The game form `f210G1`. -/
noncomputable abbrev f210G1Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G1Base f210G1Hist (fun h => some (f210PA h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G1Info (by decide)

/-- The letters of `f210G1` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G1Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G1_finite : f210G1Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G1Hist (by decide) (by decide) _)

/-- The labelled game `f210G1`. -/
noncomputable abbrev f210G1L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G1Form, f210G1Lab, f210G1_finite⟩

/-- The histories of the game `f210G2` (Figures 210.1/211.1). -/
def f210G2Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G2`. -/
noncomputable abbrev f210G2Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G2Hist (by decide) (by decide) f210PA

/-- An information set of `f210G2`. -/
def f210G2S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G2`. -/
def f210G2S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G2`. -/
def f210G2S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G2`. -/
def f210G2S3 : List (List (Fin 2)) :=
  [[1, 0], [1, 1]]

/-- The information sets of `f210G2`. -/
def f210G2Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G2S0, f210G2S1, f210G2S2, f210G2S3]

/-- The game form `f210G2`. -/
noncomputable abbrev f210G2Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G2Base f210G2Hist (fun h => some (f210PA h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G2Info (by decide)

/-- The letters of `f210G2` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G2Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0] => 2
  | [1, 0, 1] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G2_finite : f210G2Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G2Hist (by decide) (by decide) _)

/-- The labelled game `f210G2`. -/
noncomputable abbrev f210G2L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G2Form, f210G2Lab, f210G2_finite⟩

/-- The histories of the game `f210G3` (Figures 210.1/211.1). -/
def f210G3Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G3`. -/
noncomputable abbrev f210G3Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G3Hist (by decide) (by decide) f210PB

/-- An information set of `f210G3`. -/
def f210G3S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G3`. -/
def f210G3S1 : List (List (Fin 2)) :=
  [[0]]

/-- An information set of `f210G3`. -/
def f210G3S2 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G3`. -/
def f210G3S3 : List (List (Fin 2)) :=
  [[1, 0], [1, 1]]

/-- The information sets of `f210G3`. -/
def f210G3Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G3S0, f210G3S1, f210G3S2, f210G3S3]

/-- The game form `f210G3`. -/
noncomputable abbrev f210G3Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G3Base f210G3Hist (fun h => some (f210PB h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G3Info (by decide)

/-- The letters of `f210G3` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G3Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0] => 2
  | [1, 0, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G3_finite : f210G3Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G3Hist (by decide) (by decide) _)

/-- The labelled game `f210G3`. -/
noncomputable abbrev f210G3L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G3Form, f210G3Lab, f210G3_finite⟩

/-- The histories of the game `f210G4` (Figures 210.1/211.1). -/
def f210G4Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1],
    [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1]]

/-- The histories and player function of `f210G4`. -/
noncomputable abbrev f210G4Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G4Hist (by decide) (by decide) f210PC

/-- An information set of `f210G4`. -/
def f210G4S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G4`. -/
def f210G4S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G4`. -/
def f210G4S2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G4`. -/
def f210G4S3 : List (List (Fin 2)) :=
  [[1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G4`. -/
def f210G4Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G4S0, f210G4S1, f210G4S2, f210G4S3]

/-- The game form `f210G4`. -/
noncomputable abbrev f210G4Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G4Base f210G4Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G4Info (by decide)

/-- The letters of `f210G4` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G4Lab : List (Fin 2) → Fin 5
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G4_finite : f210G4Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G4Hist (by decide) (by decide) _)

/-- The labelled game `f210G4`. -/
noncomputable abbrev f210G4L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G4Form, f210G4Lab, f210G4_finite⟩

/-- The histories of the game `f210G5` (Figures 210.1/211.1). -/
def f210G5Hist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0],
    [1, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- The histories and player function of `f210G5`. -/
noncomputable abbrev f210G5Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5Hist (by decide) (by decide) f210PC

/-- An information set of `f210G5`. -/
def f210G5S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5`. -/
def f210G5S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5`. -/
def f210G5S2 : List (List (Fin 2)) :=
  [[0], [1, 0], [1, 1]]

/-- An information set of `f210G5`. -/
def f210G5S3 : List (List (Fin 2)) :=
  [[0, 0], [0, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The information sets of `f210G5`. -/
def f210G5Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5S0, f210G5S1, f210G5S2, f210G5S3]

/-- The game form `f210G5`. -/
noncomputable abbrev f210G5Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5Base f210G5Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5Info (by decide)

/-- The letters of `f210G5` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5Lab : List (Fin 2) → Fin 5
  | [0, 0, 0] => 0
  | [0, 0, 1] => 0
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0, 0] => 2
  | [1, 1, 0, 1] => 4
  | [1, 1, 1, 0] => 2
  | [1, 1, 1, 1] => 4
  | _ => 0

theorem f210G5_finite : f210G5Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5Hist (by decide) (by decide) _)

/-- The labelled game `f210G5`. -/
noncomputable abbrev f210G5L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5Form, f210G5Lab, f210G5_finite⟩

/-- The histories of the game `f210G5a` (Figures 210.1/211.1). -/
def f210G5aHist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0],
    [1, 1, 1]]

/-- The histories and player function of `f210G5a`. -/
noncomputable abbrev f210G5aBase : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5aHist (by decide) (by decide) f210PC

/-- An information set of `f210G5a`. -/
def f210G5aS0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5a`. -/
def f210G5aS1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5a`. -/
def f210G5aS2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G5a`. -/
def f210G5aS3 : List (List (Fin 2)) :=
  [[0, 0], [0, 1], [1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G5a`. -/
def f210G5aInfo : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5aS0, f210G5aS1, f210G5aS2, f210G5aS3]

/-- The game form `f210G5a`. -/
noncomputable abbrev f210G5aForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5aBase f210G5aHist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5aInfo (by decide)

/-- The letters of `f210G5a` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5aLab : List (Fin 2) → Fin 5
  | [0, 0, 0] => 0
  | [0, 0, 1] => 0
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | _ => 0

theorem f210G5a_finite : f210G5aBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5aHist (by decide) (by decide) _)

/-- The labelled game `f210G5a`. -/
noncomputable abbrev f210G5aL : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5aForm, f210G5aLab, f210G5a_finite⟩

/-- The histories of the game `f210G5b` (Figures 210.1/211.1). -/
def f210G5bHist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1],
    [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0], [1, 1, 1]]

/-- The histories and player function of `f210G5b`. -/
noncomputable abbrev f210G5bBase : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance f210G5bHist (by decide) (by decide) f210PC

/-- An information set of `f210G5b`. -/
def f210G5bS0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G5b`. -/
def f210G5bS1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G5b`. -/
def f210G5bS2 : List (List (Fin 2)) :=
  [[0], [1, 0]]

/-- An information set of `f210G5b`. -/
def f210G5bS3 : List (List (Fin 2)) :=
  [[0, 1], [1, 0, 0], [1, 0, 1], [1, 1]]

/-- The information sets of `f210G5b`. -/
def f210G5bInfo : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G5bS0, f210G5bS1, f210G5bS2, f210G5bS3]

/-- The game form `f210G5b`. -/
noncomputable abbrev f210G5bForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5bBase f210G5bHist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G5bInfo (by decide)

/-- The letters of `f210G5b` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G5bLab : List (Fin 2) → Fin 5
  | [0, 1, 0] => 1
  | [0, 1, 1] => 1
  | [1, 0, 0, 0] => 2
  | [1, 0, 0, 1] => 3
  | [1, 0, 1, 0] => 2
  | [1, 0, 1, 1] => 3
  | [1, 1, 0] => 2
  | [1, 1, 1] => 4
  | [0, 0] => 0
  | _ => 0

theorem f210G5b_finite : f210G5bBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G5bHist (by decide) (by decide) _)

/-- The labelled game `f210G5b`. -/
noncomputable abbrev f210G5bL : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G5bForm, f210G5bLab, f210G5b_finite⟩

/-- An information set of `f210G6`. -/
def f210G6S0 : List (List (Fin 2)) :=
  [[]]

/-- An information set of `f210G6`. -/
def f210G6S1 : List (List (Fin 2)) :=
  [[1]]

/-- An information set of `f210G6`. -/
def f210G6S2 : List (List (Fin 2)) :=
  [[0], [1, 0], [1, 1]]

/-- An information set of `f210G6`. -/
def f210G6S3 : List (List (Fin 2)) :=
  [[0, 0], [1, 0, 0], [1, 1, 0]]

/-- An information set of `f210G6`. -/
def f210G6S4 : List (List (Fin 2)) :=
  [[0, 1], [1, 0, 1], [1, 1, 1]]

/-- The information sets of `f210G6`. -/
def f210G6Info : List (Fin 2) → List (List (Fin 2)) :=
  setsInfo [f210G6S0, f210G6S1, f210G6S2, f210G6S3, f210G6S4]

/-- The game form `f210G6`. -/
noncomputable abbrev f210G6Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists f210G5Base f210G5Hist (fun h => some (f210PC h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G6Info (by decide)

/-- The labelled game `f210G6`. -/
noncomputable abbrev f210G6L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨Fin 2, f210G6Form, f210G5Lab, f210G5_finite⟩

/-- The histories of the game `f210G7` (Figures 210.1/211.1). -/
def f210G7Hist : List (List (f210T1)) :=
  [[], [(.inl 0)], [(.inr 0)], [(.inr 1)], [(.inl 0), (.inl 0)], [(.inl 0), (.inl 1)],
    [(.inl 0), (.inl 0), (.inl 0)], [(.inl 0), (.inl 0), (.inl 1)], [(.inl 0), (.inl 1), (.inl 0)],
    [(.inl 0), (.inl 1), (.inl 1)], [(.inr 0), (.inl 0)], [(.inr 0), (.inl 1)],
    [(.inr 0), (.inl 0), (.inl 0)], [(.inr 0), (.inl 0), (.inl 1)], [(.inr 0), (.inl 1), (.inl 0)],
    [(.inr 0), (.inl 1), (.inl 1)], [(.inr 1), (.inl 0)], [(.inr 1), (.inl 1)],
    [(.inr 1), (.inl 0), (.inl 0)], [(.inr 1), (.inl 0), (.inl 1)], [(.inr 1), (.inl 1), (.inl 0)],
    [(.inr 1), (.inl 1), (.inl 1)]]

/-- The histories and player function of `f210G7`. -/
noncomputable abbrev f210G7Base : ChanceGameForm (Fin 2) (f210T1) :=
  ofListNoChance f210G7Hist (by decide)
    (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G7`. -/
def f210G7S0 : List (List (f210T1)) :=
  [[]]

/-- An information set of `f210G7`. -/
def f210G7S1 : List (List (f210T1)) :=
  [[(.inl 0)], [(.inr 0)], [(.inr 1)]]

/-- An information set of `f210G7`. -/
def f210G7S2 : List (List (f210T1)) :=
  [[(.inl 0), (.inl 0)], [(.inr 0), (.inl 0)], [(.inr 1), (.inl 0)]]

/-- An information set of `f210G7`. -/
def f210G7S3 : List (List (f210T1)) :=
  [[(.inl 0), (.inl 1)], [(.inr 0), (.inl 1)], [(.inr 1), (.inl 1)]]

/-- The information sets of `f210G7`. -/
def f210G7Info : List (f210T1) → List (List (f210T1)) :=
  setsInfo [f210G7S0, f210G7S1, f210G7S2, f210G7S3]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G7`. -/
noncomputable abbrev f210G7Form : ImperfectGameForm (Fin 2) (f210T1) :=
  ofLists f210G7Base f210G7Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G7Info (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G7` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G7Lab (g : List (f210T1)) : Fin 5 := f210G5Lab (coalExp 1 g)

theorem f210G7_finite : f210G7Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G7Hist (by decide)
      (by let _ : BEq (f210T1) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G7`. -/
noncomputable abbrev f210G7L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T1, f210G7Form, f210G7Lab, f210G7_finite⟩

/-- The histories of the game `f210G8` (Figures 210.1/211.1). -/
def f210G8Hist : List (List (f210T2)) :=
  [[], [(.inl (.inl 0))], [(.inl (.inr 0))], [(.inl (.inr 1))], [(.inl (.inl 0)), (.inl (.inl 1))],
    [(.inl (.inl 0)), (.inr (.inl 0))], [(.inl (.inl 0)), (.inr (.inl 1))],
    [(.inl (.inl 0)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inl 0)), (.inl (.inl 1)), (.inl (.inl 1))], [(.inl (.inr 0)), (.inl (.inl 1))],
    [(.inl (.inr 0)), (.inr (.inl 0))], [(.inl (.inr 0)), (.inr (.inl 1))],
    [(.inl (.inr 0)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inr 0)), (.inl (.inl 1)), (.inl (.inl 1))], [(.inl (.inr 1)), (.inl (.inl 1))],
    [(.inl (.inr 1)), (.inr (.inl 0))], [(.inl (.inr 1)), (.inr (.inl 1))],
    [(.inl (.inr 1)), (.inl (.inl 1)), (.inl (.inl 0))],
    [(.inl (.inr 1)), (.inl (.inl 1)), (.inl (.inl 1))]]

/-- The histories and player function of `f210G8`. -/
noncomputable abbrev f210G8Base : ChanceGameForm (Fin 2) (f210T2) :=
  ofListNoChance f210G8Hist (by decide)
    (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G8`. -/
def f210G8S0 : List (List (f210T2)) :=
  [[]]

/-- An information set of `f210G8`. -/
def f210G8S1 : List (List (f210T2)) :=
  [[(.inl (.inl 0))], [(.inl (.inr 0))], [(.inl (.inr 1))]]

/-- An information set of `f210G8`. -/
def f210G8S2 : List (List (f210T2)) :=
  [[(.inl (.inl 0)), (.inl (.inl 1))], [(.inl (.inr 0)), (.inl (.inl 1))],
    [(.inl (.inr 1)), (.inl (.inl 1))]]

/-- The information sets of `f210G8`. -/
def f210G8Info : List (f210T2) → List (List (f210T2)) :=
  setsInfo [f210G8S0, f210G8S1, f210G8S2]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G8`. -/
noncomputable abbrev f210G8Form : ImperfectGameForm (Fin 2) (f210T2) :=
  ofLists f210G8Base f210G8Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G8Info (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G8` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G8Lab (g : List (f210T2)) : Fin 5 := f210G7Lab (coalExp (.inl 0) g)

theorem f210G8_finite : f210G8Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G8Hist (by decide)
      (by let _ : BEq (f210T2) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G8`. -/
noncomputable abbrev f210G8L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T2, f210G8Form, f210G8Lab, f210G8_finite⟩

/-- The histories of the game `f210G9` (Figures 210.1/211.1). -/
def f210G9Hist : List (List (f210T3)) :=
  [[], [(.inl (.inl (.inl 0)))], [(.inl (.inl (.inr 0)))], [(.inl (.inl (.inr 1)))],
    [(.inl (.inl (.inl 0))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inl 0))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inl 0))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inl 0))), (.inr (.inl (.inl 1)))],
    [(.inl (.inl (.inr 0))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inr 0))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inr 0))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inr 0))), (.inr (.inl (.inl 1)))],
    [(.inl (.inl (.inr 1))), (.inl (.inr (.inl 0)))],
    [(.inl (.inl (.inr 1))), (.inl (.inr (.inl 1)))],
    [(.inl (.inl (.inr 1))), (.inr (.inl (.inl 0)))],
    [(.inl (.inl (.inr 1))), (.inr (.inl (.inl 1)))]]

/-- The histories and player function of `f210G9`. -/
noncomputable abbrev f210G9Base : ChanceGameForm (Fin 2) (f210T3) :=
  ofListNoChance f210G9Hist (by decide)
    (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide) f210PR

/-- An information set of `f210G9`. -/
def f210G9S0 : List (List (f210T3)) :=
  [[]]

/-- An information set of `f210G9`. -/
def f210G9S1 : List (List (f210T3)) :=
  [[(.inl (.inl (.inl 0)))], [(.inl (.inl (.inr 0)))], [(.inl (.inl (.inr 1)))]]

/-- The information sets of `f210G9`. -/
def f210G9Info : List (f210T3) → List (List (f210T3)) :=
  setsInfo [f210G9S0, f210G9S1]

set_option synthInstance.maxSize 2048 in
/-- The game form `f210G9`. -/
noncomputable abbrev f210G9Form : ImperfectGameForm (Fin 2) (f210T3) :=
  ofLists f210G9Base f210G9Hist (fun h => some (f210PR h)) (fun _ => Iff.rfl)
    (fun _ => rfl) f210G9Info (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide)

/-- The letters of `f210G9` (`o¹, …, o⁵` as `0, …, 4`). -/
def f210G9Lab (g : List (f210T3)) : Fin 5 := f210G8Lab (coalExp (.inl (.inl 1)) g)

theorem f210G9_finite : f210G9Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite f210G9Hist (by decide)
      (by let _ : BEq (f210T3) := instBEqOfDecidableEq; decide) _)

/-- The labelled game `f210G9`. -/
noncomputable abbrev f210G9L : LabeledForm.{0} (Fin 2) (Fin 5) :=
  ⟨f210T3, f210G9Form, f210G9Lab, f210G9_finite⟩
/-! ### The ten transformations -/

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, first step: the top game `f210G1` is `f210G2`
with the superfluous move of player 1 after `(r, ℓ)` removed. -/
theorem f210_step1 : IsSuperfluous f210G2Form f210G1Form f210G2Lab f210G1Lab 0 [1, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G2Form.base j g ↔ (∃ y ∈ f210G2Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G2Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G1Form.base j g ↔ (∃ y ∈ f210G1Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G1Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G2Form.base.form.H ↔ g ∈ f210G2Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G1Form.base.form.H ↔ g ∈ f210G1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 0] ++ (0 : Fin 2) :: t = [1, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 0] ++ b :: t = [1, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 0 [1, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist → contsIn [1, 0, 0] f210G2Hist =
        contsIn [1, 0, b] f210G2Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G2Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist →
        f210G2Lab ([1, 0, 0] ++ t) = f210G2Lab ([1, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 0, 0] ++ t ∈ f210G2Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G2Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G2Hist →
        (∃ a, ∃ y ∈ f210G2Hist, [1, 0, 0] ++ t ++ [a] = y) →
          [1, 0, b] ++ t ∈ f210G2Info ([1, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 0] 0) (superDel [1, 0] 0) (superDel_superIns [1, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G1Hist, (∃ a, ∃ z ∈ f210G1Hist, y ++ [a] = z) →
        some (f210PA y) = some (f210PA (superIns [1, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y,
          (∃ z ∈ f210G1Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G1Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y, f210PA g' = f210PA y := by decide
      have k3 : ∀ y ∈ f210G1Hist, ∀ g' ∈ f210G1Info y,
          superIns [1, 0] 0 g' ∈ f210G2Info (superIns [1, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G1Hist, ∀ z ∈ f210G1Hist, (∃ a, ∃ w ∈ f210G1Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G1Hist, z ++ [a] = w) → f210PA z = f210PA y →
          superIns [1, 0] 0 z ∈ f210G2Info (superIns [1, 0] 0 y) → z ∈ f210G1Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G1Hist, (∀ a, ¬ ∃ z ∈ f210G1Hist, y ++ [a] = z) →
        f210G1Lab y = f210G2Lab (superIns [1, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, second step: `f210G3` is obtained from
`f210G2` by interchanging player 2's move after `r` and player 1's following move. -/
theorem f210_step2 :
    IsInterchange f210G2Form f210G3Form f210G2Lab f210G3Lab 1 0 [1] [1, 0] [[1]] := by
  have hmvY : ∀ j g, MovesAt f210G3Form.base j g ↔ (∃ y ∈ f210G3Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G3Hist, g ++ [a] = y) ∧ some (f210PB g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvX : ∀ j g, MovesAt f210G2Form.base j g ↔ (∃ y ∈ f210G2Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G2Hist, g ++ [a] = y) ∧ some (f210PA g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHY : ∀ g, g ∈ f210G3Form.base.form.H ↔ g ∈ f210G3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHX : ∀ g, g ∈ f210G2Form.base.form.H ↔ g ∈ f210G2Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hpf : PrefixFree ([[1]] : List (List (Fin 2))) := by
    unfold PrefixFree
    decide
  refine ⟨by decide, (hmvX 1 [1]).mpr (by decide), (hmvX 0 [1, 0]).mpr (by decide),
    fun h0 hh0 => ?_, fun h0 hh0 c hc => ?_, hpf, fun g => ?_, fun g hn => ?_,
    fun k g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [mem_info_ofLists]
    revert h0
    decide
  · rw [hHX] at hc
    rw [mem_info_ofLists]
    revert hc c
    revert h0
    decide
  · rw [hHY, hHX]
    constructor
    · intro hg
      have key : ∀ y ∈ f210G3Hist, (¬ InterMid [[1]] y ∧ interSw [[1]] y ∈ f210G2Hist) ∨
          ∃ h0 ∈ ([[1]] : List (List (Fin 2))), ∃ b c : Fin 2, y = h0 ++ [b] ∧
            h0 ++ [c, b] ∈ f210G2Form.base.form.H := by
        simp only [hHX]
        decide
      exact key g hg
    · rintro (⟨hm, hg⟩ | ⟨h0, hh0, b, c, rfl, hc⟩)
      · have key : ∀ y ∈ f210G2Hist, ¬ InterMid [[1]] (interSw [[1]] y) →
            interSw [[1]] y ∈ f210G3Hist := by decide
        have := key _ hg (by rw [interSw_interSw hpf]; exact hm)
        rwa [interSw_interSw hpf] at this
      · rw [hHX] at hc
        revert hc c b
        revert h0
        decide
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G3Hist, (∃ a, ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        some (f210PB y) = if y ∈ ([[1]] : List (List (Fin 2)))
        then some 0 else if InterMid [[1]] y then some 1 else
          some (f210PA (interSw [[1]] y)) := by decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY k g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          (∃ z ∈ f210G3Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G3Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y, f210PB g' = f210PB y := by decide
      have k3 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          interRep [[1]] [1] [1, 0] g' ∈ f210G2Info (interRep [[1]] [1] [1, 0] y) := by
        decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G3Hist, ∀ z ∈ f210G3Hist, (∃ a, ∃ w ∈ f210G3Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G3Hist, z ++ [a] = w) → f210PB z = f210PB y →
          interRep [[1]] [1] [1, 0] z ∈ f210G2Info (interRep [[1]] [1] [1, 0] y) →
            z ∈ f210G3Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G3Hist, (∀ a, ¬ ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        f210G3Lab y = f210G2Lab (interSw [[1]] y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 210.1, third step: `f210G3` is `f210G4` with player
2's superfluous move after `(r, ℓ)` removed. -/
theorem f210_step3 : IsSuperfluous f210G4Form f210G3Form f210G4Lab f210G3Lab 1 [1, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G4Form.base j g ↔ (∃ y ∈ f210G4Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G4Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G3Form.base j g ↔ (∃ y ∈ f210G3Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G3Hist, g ++ [a] = y) ∧ some (f210PB g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G4Form.base.form.H ↔ g ∈ f210G4Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G3Form.base.form.H ↔ g ∈ f210G3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 0] ++ (0 : Fin 2) :: t = [1, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 0] ++ b :: t = [1, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [1, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist → contsIn [1, 0, 0] f210G4Hist =
        contsIn [1, 0, b] f210G4Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G4Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist →
        f210G4Lab ([1, 0, 0] ++ t) = f210G4Lab ([1, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 0, 0] ++ t ∈ f210G4Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 0, 0] f210G4Hist, ∀ b : Fin 2, [1, 0] ++ [b] ∈ f210G4Hist →
        (∃ a, ∃ y ∈ f210G4Hist, [1, 0, 0] ++ t ++ [a] = y) →
          [1, 0, b] ++ t ∈ f210G4Info ([1, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 0] 0) (superDel [1, 0] 0) (superDel_superIns [1, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G3Hist, (∃ a, ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        some (f210PB y) = some (f210PC (superIns [1, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          (∃ z ∈ f210G3Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G3Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y, f210PB g' = f210PB y := by decide
      have k3 : ∀ y ∈ f210G3Hist, ∀ g' ∈ f210G3Info y,
          superIns [1, 0] 0 g' ∈ f210G4Info (superIns [1, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G3Hist, ∀ z ∈ f210G3Hist, (∃ a, ∃ w ∈ f210G3Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G3Hist, z ++ [a] = w) → f210PB z = f210PB y →
          superIns [1, 0] 0 z ∈ f210G4Info (superIns [1, 0] 0 y) → z ∈ f210G3Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G3Hist, (∀ a, ¬ ∃ z ∈ f210G3Hist, y ++ [a] = z) →
        f210G3Lab y = f210G4Lab (superIns [1, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, first of the three superfluous moves:
`f210G5a` is `f210G5` with player 2's superfluous move after `(r, r)` removed. -/
theorem f210_step4a : IsSuperfluous f210G5Form f210G5aForm f210G5Lab f210G5aLab 1 [1, 1] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G5aForm.base j g ↔ (∃ y ∈ f210G5aHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5aHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5Form.base.form.H ↔ g ∈ f210G5Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G5aForm.base.form.H ↔ g ∈ f210G5aHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [1, 1] ++ (0 : Fin 2) :: t = [1, 1, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [1, 1] ++ b :: t = [1, 1, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [1, 1]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist → contsIn [1, 1, 0] f210G5Hist =
        contsIn [1, 1, b] f210G5Hist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 1, 0] f210G5Hist, ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist →
        f210G5Lab ([1, 1, 0] ++ t) = f210G5Lab ([1, 1, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [1, 1, 0] ++ t ∈ f210G5Hist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [1, 1, 0] f210G5Hist, ∀ b : Fin 2, [1, 1] ++ [b] ∈ f210G5Hist →
        (∃ a, ∃ y ∈ f210G5Hist, [1, 1, 0] ++ t ++ [a] = y) →
          [1, 1, b] ++ t ∈ f210G5Info ([1, 1, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [1, 1] 0) (superDel [1, 1] 0) (superDel_superIns [1, 1] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G5aHist, (∃ a, ∃ z ∈ f210G5aHist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [1, 1] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y,
          (∃ z ∈ f210G5aHist, g' = z) ∧ (∃ a, ∃ z ∈ f210G5aHist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G5aHist, ∀ g' ∈ f210G5aInfo y,
          superIns [1, 1] 0 g' ∈ f210G5Info (superIns [1, 1] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G5aHist, ∀ z ∈ f210G5aHist, (∃ a, ∃ w ∈ f210G5aHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G5aHist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [1, 1] 0 z ∈ f210G5Info (superIns [1, 1] 0 y) → z ∈ f210G5aInfo y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G5aHist, (∀ a, ¬ ∃ z ∈ f210G5aHist, y ++ [a] = z) →
        f210G5aLab y = f210G5Lab (superIns [1, 1] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, second superfluous move: `f210G5b` is
`f210G5a` with player 2's superfluous move after `(ℓ, ℓ)` removed. -/
theorem f210_step4b : IsSuperfluous f210G5aForm f210G5bForm f210G5aLab f210G5bLab 1 [0, 0] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5aForm.base j g ↔ (∃ y ∈ f210G5aHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5aHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G5bForm.base j g ↔ (∃ y ∈ f210G5bHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5bHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5aForm.base.form.H ↔ g ∈ f210G5aHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G5bForm.base.form.H ↔ g ∈ f210G5bHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0, 0] ++ (0 : Fin 2) :: t = [0, 0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0, 0] ++ b :: t = [0, 0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [0, 0]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist → contsIn [0, 0, 0] f210G5aHist =
        contsIn [0, 0, b] f210G5aHist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0, 0] f210G5aHist, ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist →
        f210G5aLab ([0, 0, 0] ++ t) = f210G5aLab ([0, 0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [0, 0, 0] ++ t ∈ f210G5aHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0, 0] f210G5aHist, ∀ b : Fin 2, [0, 0] ++ [b] ∈ f210G5aHist →
        (∃ a, ∃ y ∈ f210G5aHist, [0, 0, 0] ++ t ++ [a] = y) →
          [0, 0, b] ++ t ∈ f210G5aInfo ([0, 0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [0, 0] 0) (superDel [0, 0] 0) (superDel_superIns [0, 0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G5bHist, (∃ a, ∃ z ∈ f210G5bHist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [0, 0] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y,
          (∃ z ∈ f210G5bHist, g' = z) ∧ (∃ a, ∃ z ∈ f210G5bHist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G5bHist, ∀ g' ∈ f210G5bInfo y,
          superIns [0, 0] 0 g' ∈ f210G5aInfo (superIns [0, 0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G5bHist, ∀ z ∈ f210G5bHist, (∃ a, ∃ w ∈ f210G5bHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G5bHist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [0, 0] 0 z ∈ f210G5aInfo (superIns [0, 0] 0 y) → z ∈ f210G5bInfo y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G5bHist, (∀ a, ¬ ∃ z ∈ f210G5bHist, y ++ [a] = z) →
        f210G5bLab y = f210G5aLab (superIns [0, 0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, third superfluous move: `f210G4` is `f210G5b`
with player 2's superfluous move after `(ℓ, r)` removed. -/
theorem f210_step4c : IsSuperfluous f210G5bForm f210G4Form f210G5bLab f210G4Lab 1 [0, 1] 0 := by
  have hmvX : ∀ j g, MovesAt f210G5bForm.base j g ↔ (∃ y ∈ f210G5bHist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5bHist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g, MovesAt f210G4Form.base j g ↔ (∃ y ∈ f210G4Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G4Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hHX : ∀ g, g ∈ f210G5bForm.base.form.H ↔ g ∈ f210G5bHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHY : ∀ g, g ∈ f210G4Form.base.form.H ↔ g ∈ f210G4Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0, 1] ++ (0 : Fin 2) :: t = [0, 1, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0, 1] ++ b :: t = [0, 1, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvX 1 [0, 1]).mpr (by decide), (hHX _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_,
    fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · rw [hHX, hHX, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHX] at hb
    have key : ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist → contsIn [0, 1, 0] f210G5bHist =
        contsIn [0, 1, b] f210G5bHist := by decide
    rw [key b hb]
  · rw [hHX] at hb
    have hmem := (hHX _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 1, 0] f210G5bHist, ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist →
        f210G5bLab ([0, 1, 0] ++ t) = f210G5bLab ([0, 1, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHX] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvX j _).mp hm
    have hmem : [0, 1, 0] ++ t ∈ f210G5bHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 1, 0] f210G5bHist, ∀ b : Fin 2, [0, 1] ++ [b] ∈ f210G5bHist →
        (∃ a, ∃ y ∈ f210G5bHist, [0, 1, 0] ++ t ++ [a] = y) →
          [0, 1, b] ++ t ∈ f210G5bInfo ([0, 1, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvX j _).mp hm |>.2.1)
  · rw [hHY, hHX]
    exact mem_iff_of_leftInv (superIns [0, 1] 0) (superDel [0, 1] 0) (superDel_superIns [0, 1] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, ha⟩ := hn
    rw [hHY] at hg
    have key : ∀ y ∈ f210G4Hist, (∃ a, ∃ z ∈ f210G4Hist, y ++ [a] = z) →
        some (f210PC y) = some (f210PC (superIns [0, 1] 0 y)) := by
      decide
    exact key g hg ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y,
          (∃ z ∈ f210G4Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G4Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y, f210PC g' = f210PC y := by decide
      have k3 : ∀ y ∈ f210G4Hist, ∀ g' ∈ f210G4Info y,
          superIns [0, 1] 0 g' ∈ f210G5bInfo (superIns [0, 1] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G4Hist, ∀ z ∈ f210G4Hist, (∃ a, ∃ w ∈ f210G4Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G4Hist, z ++ [a] = w) → f210PC z = f210PC y →
          superIns [0, 1] 0 z ∈ f210G5bInfo (superIns [0, 1] 0 y) → z ∈ f210G4Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ f210G4Hist, (∀ a, ¬ ∃ z ∈ f210G4Hist, y ++ [a] = z) →
        f210G4Lab y = f210G5bLab (superIns [0, 1] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, inflation-deflation: player 2's second
information set of `f210G5` is split according to her first action in `f210G6`; histories in
different members are separated by her different actions at her first information set. -/
theorem f210_step5 : IsInflation f210G5Form f210G6Form 1 {x | x ∈ f210G5S3} := by
  have hmv : ∀ j g, MovesAt f210G5Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨rfl, ⟨[0, 0], (hmv 1 [0, 0]).mpr (by decide), ?_⟩, fun j h hm hh => ?_,
    fun h hh => ?_, fun h hh h' hh' hn => ?_⟩
  · ext x
    change x ∈ f210G5Info [0, 0] ↔ x ∈ f210G5S3
    rw [(by decide : f210G5Info [0, 0] = f210G5S3)]
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hm.1
    have key : ∀ y ∈ f210G5Hist, y ∉ f210G5S3 → f210G6Info y = f210G5Info y := by decide
    rw [e] at hh ⊢
    ext x
    change x ∈ f210G6Info y ↔ x ∈ f210G5Info y
    rw [key y hy hh]
  · have key : ∀ y ∈ f210G5S3, ∀ x ∈ f210G6Info y, x ∈ f210G5S3 := by decide
    intro x hx
    exact key h hh x hx
  · have key : ∀ y ∈ f210G5S3, ∀ z ∈ f210G5S3, z ∉ f210G6Info y →
        ∃ p ∈ f210G5S2, ∃ c : Fin 2, ∃ p' ∈ f210G5S2, ∃ c' : Fin 2,
          p ++ [c] <+: y ∧ p' ++ [c'] <+: z ∧ p' ∈ f210G6Info p ∧ c ≠ c' := by decide
    have hm2 : ∀ p ∈ f210G5S2, (∃ y ∈ f210G5Hist, p = y) ∧
        (∃ a, ∃ y ∈ f210G5Hist, p ++ [a] = y) ∧ some (f210PC p) = some 1 := by decide
    obtain ⟨p, hp, c, p', hp', c', h1, h2, h3, h4⟩ := key h hh h' hh' hn
    exact ⟨p, c, p', c', h1, h2, (hmv 1 p).mpr (hm2 p hp), h3, h4⟩

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 1's two moves: `f210G7` is
`f210G6` coalesced at `{∅}` with the move `r`. -/
theorem f210_step6 :
    IsCoalescing f210G6Form f210G7Form f210G5Lab f210G7Lab 0 {x | x ∈ f210G6S0} 1 := by
  let _ : BEq (f210T1) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G6Form.base j g ↔ (∃ y ∈ f210G5Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G5Hist, g ++ [a] = y) ∧ some (f210PC g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G7Form.base j g' ↔ (∃ y ∈ f210G7Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G7Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[], (hmvX 0 []).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[1], (hmvX 0 [1]).mpr (by decide), ?_⟩, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G6Info [] ↔ x ∈ f210G6S0
    rw [(by decide : f210G6Info [] = f210G6S0)]
  · have key : ∀ h ∈ f210G6S0, h ++ [1] ∈ f210G5Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G6Info [1] ↔ x ∈ (fun g => g ++ [1]) '' {x | x ∈ f210G6S0}
    rw [(by decide : f210G6Info [1] = f210G6S1)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G6S1, ∃ y ∈ f210G6S0, y ++ [1] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G6S0, y ++ [1] ∈ f210G6S1 := by decide
      exact key y hy
  · change (∃ y ∈ f210G7Hist, g = y) ↔ (∃ y ∈ f210G5Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G7Hist, (∃ a, ∃ z ∈ f210G7Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PC (coalExp 1 y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y,
          (∃ z ∈ f210G7Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G7Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G7Hist, ∀ g' ∈ f210G7Info y,
          coalExp 1 g' ∈ f210G6Info (coalExp 1 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G7Hist, ∀ z ∈ f210G7Hist, (∃ a, ∃ w ∈ f210G7Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G7Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp 1 z ∈ f210G6Info (coalExp 1 y) → z ∈ f210G7Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 2's moves after her first
action `ℓ`: `f210G8` is `f210G7` coalesced at her information set with the move `ℓ`. -/
theorem f210_step7 :
    IsCoalescing f210G7Form f210G8Form f210G7Lab f210G8Lab 1 {x | x ∈ f210G7S1} (.inl 0) := by
  let _ : BEq (f210T2) := instBEqOfDecidableEq
  let _ : BEq (f210T1) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G7Form.base j g ↔ (∃ y ∈ f210G7Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G7Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G8Form.base j g' ↔ (∃ y ∈ f210G8Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G8Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[.inl 0], (hmvX 1 [.inl 0]).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[.inl 0, .inl 0], (hmvX 1 [.inl 0, .inl 0]).mpr (by decide), ?_⟩, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G7Info [.inl 0] ↔ x ∈ f210G7S1
    rw [(by decide : f210G7Info [.inl 0] = f210G7S1)]
  · have key : ∀ h ∈ f210G7S1, h ++ [(.inl 0)] ∈ f210G7Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G7Info [.inl 0, .inl 0] ↔ x ∈ (fun g => g ++ [(.inl 0)]) '' {x | x ∈ f210G7S1}
    rw [(by decide : f210G7Info [.inl 0, .inl 0] = f210G7S2)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G7S2, ∃ y ∈ f210G7S1, y ++ [(.inl 0)] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G7S1, y ++ [(.inl 0)] ∈ f210G7S2 := by decide
      exact key y hy
  · change (∃ y ∈ f210G8Hist, g = y) ↔ (∃ y ∈ f210G7Hist, coalExp (.inl 0) g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G8Hist, (∃ a, ∃ z ∈ f210G8Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PR (coalExp (.inl 0) y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y,
          (∃ z ∈ f210G8Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G8Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G8Hist, ∀ g' ∈ f210G8Info y,
          coalExp (.inl 0) g' ∈ f210G7Info (coalExp (.inl 0) y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G8Hist, ∀ z ∈ f210G8Hist, (∃ a, ∃ w ∈ f210G8Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G8Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp (.inl 0) z ∈ f210G7Info (coalExp (.inl 0) y) → z ∈ f210G8Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). Figure 211.1, coalescing player 2's moves after her first
action `r`: `f210G9` is `f210G8` coalesced at her information set with the move `r`. -/
theorem f210_step8 :
    IsCoalescing f210G8Form f210G9Form f210G8Lab f210G9Lab 1 {x | x ∈ f210G8S1}
      (.inl (.inl 1)) := by
  let _ : BEq (f210T3) := instBEqOfDecidableEq
  let _ : BEq (f210T2) := instBEqOfDecidableEq
  have hmvX : ∀ j g, MovesAt f210G8Form.base j g ↔ (∃ y ∈ f210G8Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G8Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmvY : ∀ j g', MovesAt f210G9Form.base j g' ↔ (∃ y ∈ f210G9Hist, g' = y) ∧
      (∃ a, ∃ y ∈ f210G9Hist, g' ++ [a] = y) ∧ some (f210PR g') = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨⟨[.inl (.inl 0)], (hmvX 1 [.inl (.inl 0)]).mpr (by decide), ?_⟩, fun h hh => ?_,
    ⟨[.inl (.inl 0), .inl (.inl 1)], (hmvX 1 [.inl (.inl 0), .inl (.inl 1)]).mpr (by decide), ?_⟩,
    fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g _ => rfl⟩
  · ext x
    change x ∈ f210G8Info [.inl (.inl 0)] ↔ x ∈ f210G8S1
    rw [(by decide : f210G8Info [.inl (.inl 0)] = f210G8S1)]
  · have key : ∀ h ∈ f210G8S1, h ++ [(.inl (.inl 1))] ∈ f210G8Hist := by decide
    exact ⟨_, key h hh, rfl⟩
  · ext x
    change x ∈ f210G8Info [.inl (.inl 0), .inl (.inl 1)] ↔
      x ∈ (fun g => g ++ [(.inl (.inl 1))]) '' {x | x ∈ f210G8S1}
    rw [(by decide : f210G8Info [.inl (.inl 0), .inl (.inl 1)] = f210G8S2)]
    constructor
    · intro hx
      have key : ∀ x ∈ f210G8S2, ∃ y ∈ f210G8S1, y ++ [(.inl (.inl 1))] = x := by decide
      exact key x hx
    · rintro ⟨y, hy, rfl⟩
      have key : ∀ y ∈ f210G8S1, y ++ [(.inl (.inl 1))] ∈ f210G8S2 := by decide
      exact key y hy
  · change (∃ y ∈ f210G9Hist, g = y) ↔ (∃ y ∈ f210G8Hist, coalExp (.inl (.inl 1)) g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_coalDecode (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, ha⟩ := hn
    have key : ∀ y ∈ f210G9Hist, (∃ a, ∃ z ∈ f210G9Hist, y ++ [a] = z) →
        some (f210PR y) = some (f210PR (coalExp (.inl (.inl 1)) y)) := by
      decide
    rw [e] at ha ⊢
    exact key y hy ha
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvY j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvY, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y,
          (∃ z ∈ f210G9Hist, g' = z) ∧ (∃ a, ∃ z ∈ f210G9Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y, f210PR g' = f210PR y := by decide
      have k3 : ∀ y ∈ f210G9Hist, ∀ g' ∈ f210G9Info y,
          coalExp (.inl (.inl 1)) g' ∈ f210G8Info (coalExp (.inl (.inl 1)) y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ f210G9Hist, ∀ z ∈ f210G9Hist, (∃ a, ∃ w ∈ f210G9Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ f210G9Hist, z ++ [a] = w) → f210PR z = f210PR y →
          coalExp (.inl (.inl 1)) z ∈ f210G8Info (coalExp (.inl (.inl 1)) y) →
            z ∈ f210G9Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
/-! ### The chain -/

set_option synthInstance.maxSize 2048 in
/-- **Claim** (O&R, §11.2, pp. 209-211). The series of transformations of Figures 210.1 and
211.1 turns the top game of Figure 210.1 (`f210G1`) into the bottom game of Figure 211.1
(`f210G9`): the two games are equivalent according to the principles (each of the ten steps
`f210_step1`-`f210_step8` is an instance of one of them), hence have the same reduced strategic
form; in `f210G9` player 1 moves only at `∅`, and player 2 moves once, at an information set
that contains all her histories (she is not informed of player 1's move: simultaneous moves). -/
theorem claim_11_2_p :
    Equivalent f210G1L f210G9L ∧ SameReducedForm f210G1L f210G9L ∧
      (∀ g, MovesAt f210G9Form.base 0 g → g = []) ∧
      ∀ g g', MovesAt f210G9Form.base 1 g → MovesAt f210G9Form.base 1 g' →
        g' ∈ f210G9Form.info g := by
  have s1 : PrincipleStep f210G2L f210G1L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step1, rfl, rfl⟩)
  have s2 : PrincipleStep f210G2L f210G3L :=
    Or.inr (Or.inr (Or.inr ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, _, _,
      f210_step2, rfl, rfl⟩))
  have s3 : PrincipleStep f210G4L f210G3L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step3, rfl, rfl⟩)
  have s4a : PrincipleStep f210G5L f210G5aL :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4a, rfl, rfl⟩)
  have s4b : PrincipleStep f210G5aL f210G5bL :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4b, rfl, rfl⟩)
  have s4c : PrincipleStep f210G5bL f210G4L :=
    Or.inr (Or.inl ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, f210_step4c, rfl, rfl⟩)
  have s5 : PrincipleStep f210G5L f210G6L :=
    Or.inl ⟨_, _, _, _, _, _, _, _, f210_step5, rfl, rfl⟩
  have s6 : PrincipleStep f210G6L f210G7L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step6, rfl, rfl⟩))
  have s7 : PrincipleStep f210G7L f210G8L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step7, rfl, rfl⟩))
  have s8 : PrincipleStep f210G8L f210G9L :=
    Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, f210_step8, rfl, rfl⟩))
  have R := @Relation.EqvGen.rel
  have S := @Relation.EqvGen.symm
  have T := @Relation.EqvGen.trans
  have e : Equivalent f210G1L f210G9L := by
    refine T _ _ _ (S _ _ (R _ _ s1)) ?_
    refine T _ _ _ (R _ _ s2) ?_
    refine T _ _ _ (S _ _ (R _ _ s3)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4c)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4b)) ?_
    refine T _ _ _ (S _ _ (R _ _ s4a)) ?_
    refine T _ _ _ (R _ _ s5) ?_
    refine T _ _ _ (R _ _ s6) ?_
    exact T _ _ _ (R _ _ s7) (R _ _ s8)
  have hmv : ∀ j g, MovesAt f210G9Form.base j g ↔ (∃ y ∈ f210G9Hist, g = y) ∧
      (∃ a, ∃ y ∈ f210G9Hist, g ++ [a] = y) ∧ some (f210PR g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  refine ⟨e, e.sameReducedForm, fun g hg => ?_, fun g g' hg hg' => ?_⟩
  · obtain ⟨-, -, hp⟩ := (hmv 0 g).mp hg
    cases g with
    | nil => rfl
    | cons x t => exact absurd (Option.some_injective _ hp) (by simp [f210PR])
  · let _ : BEq f210T3 := instBEqOfDecidableEq
    obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv 1 g).mp hg
    obtain ⟨⟨z, hz, e'⟩, ha', hp'⟩ := (hmv 1 g').mp hg'
    subst e e'
    have key : ∀ y ∈ f210G9Hist, ∀ z ∈ f210G9Hist, (∃ a, ∃ w ∈ f210G9Hist, y ++ [a] = w) →
        (∃ a, ∃ w ∈ f210G9Hist, z ++ [a] = w) → f210PR y = 1 → f210PR z = 1 →
          z ∈ f210G9Info y := by
      decide
    exact key _ hy _ hz ha ha' (Option.some_injective _ hp) (Option.some_injective _ hp')

end OR.ImperfectInformation
