/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEEmpiricalContent.RationalChoice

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
