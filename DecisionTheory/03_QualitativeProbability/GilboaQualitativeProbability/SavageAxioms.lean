/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.ActSeparability
import GilboaQualitativeProbability.SavageRepresentation

/-!
# Savage's axioms and the ranking of events by bets

Gilboa, Sections 11.3 and 11.4.3 (statements of P1-P7, pp. 139-155) and Section 11.7, p. 158: for
two outcomes `1 ≻ 0`, acts are events, and P1-P5 say exactly that the relation is a qualitative
probability.

* The axioms are stated for any set of states `S` and any set of outcomes `X`.
* `betRel r x y` compares events by bets that pay `x` on the event and `y` off it. For every `X`,
  P1-P3 with `x ≻ y` make it a qualitative probability, and P6 gives it the event form of P6.
* `claim_11_7_two_outcomes` is the equivalence of p. 158 and `claim_11_7_two_outcomes_P6` adds P6.
  The assumption `1 ≻ 0` of the text is needed: P1-P5 also allow `0 ≻ 1`.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S X : Type*} {r : (S → X) → (S → X) → Prop}

/-! ### Acts and axioms -/

open Classical in
/-- The act `f` with the values of `g` on the event `A`, the book's `f_A^g` (Gilboa, p. 141). -/
noncomputable def splice (f g : S → X) (A : Set S) : S → X := fun s => if s ∈ A then g s else f s

/-- The constant act (Gilboa, p. 138). -/
def constAct (S : Type*) {X : Type*} (x : X) : S → X := fun _ => x

/-- Preference between `f` and `g` given `A` (Gilboa, p. 140): preference between the acts that
equal `f` and `g` on `A` and equal each other off `A`. Under P2 the common part does not matter. -/
def CondPref (r : (S → X) → (S → X) → Prop) (A : Set S) (f g : S → X) : Prop :=
  ∀ h, r (splice h f A) (splice h g A)

/-- A null event (Gilboa, p. 142): all acts are equivalent given the event. -/
def IsNullEvent (r : (S → X) → (S → X) → Prop) (A : Set S) : Prop :=
  ∀ f g, CondPref r A f g ∧ CondPref r A g f

/-- P1 (Gilboa, pp. 139, 154): weak order. -/
def AxiomP1 (r : (S → X) → (S → X) → Prop) : Prop := IsPreference r

/-- P2 (Gilboa, pp. 141, 155): the ranking of two acts that agree off `A` does not depend on their
common values there. -/
def AxiomP2 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f g h h' : S → X) (A : Set S),
    r (splice f h Aᶜ) (splice g h Aᶜ) ↔ r (splice f h' Aᶜ) (splice g h' Aᶜ)

/-- P3 (Gilboa, pp. 144, 155): on an event that is not null, outcomes are ranked as constant
acts. -/
def AxiomP3 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f : S → X) (A : Set S), ¬ IsNullEvent r A → ∀ x y : X,
    r (constAct S x) (constAct S y) ↔ r (splice f (constAct S x) A) (splice f (constAct S y) A)

/-- P4 (Gilboa, pp. 146, 155): the ranking of two events by bets does not depend on the prizes. -/
def AxiomP4 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (A B : Set S) (x y z w : X), StrictPart r (constAct S x) (constAct S y) →
    StrictPart r (constAct S z) (constAct S w) →
    (r (splice (constAct S y) (constAct S x) A) (splice (constAct S y) (constAct S x) B) ↔
      r (splice (constAct S w) (constAct S z) A) (splice (constAct S w) (constAct S z) B))

/-- P5 (Gilboa, pp. 146, 155): some act is strictly better than another. -/
def AxiomP5 (r : (S → X) → (S → X) → Prop) : Prop := ∃ f g, StrictPart r f g

/-- P6 (Gilboa, pp. 148, 155): if `f ≻ g`, then for every `h` the states have a finite partition
such that replacing either act by `h` on any one cell keeps the strict preference. -/
def AxiomP6 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g h, StrictPart r f g → ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, StrictPart r (splice f h (P i)) g ∧ StrictPart r f (splice g h (P i))

/-- P7 (Gilboa, pp. 150, 155): an act that is, given `A`, weakly better (worse) than each outcome of
`g` on `A` is, given `A`, weakly better (worse) than `g`. -/
def AxiomP7 (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ (f g : S → X) (A : Set S),
    ((∀ s ∈ A, CondPref r A f (constAct S (g s))) → CondPref r A f g) ∧
      ((∀ s ∈ A, CondPref r A (constAct S (g s)) f) → CondPref r A g f)

theorem splice_mem (f g : S → X) {A : Set S} {s : S} (hs : s ∈ A) : splice f g A s = g s := by
  simp [splice, hs]

theorem splice_notMem (f g : S → X) {A : Set S} {s : S} (hs : s ∉ A) : splice f g A s = f s := by
  simp [splice, hs]

/-- The book's P2 is the Sure-Thing Principle of the Kreps project. -/
theorem axiomP2_iff_sureThing : AxiomP2 r ↔ Kreps.ChoiceUnderUncertainty.SureThing r := by
  have e : ∀ {f h g : S → X} {A : Set S}, (∀ s ∈ A, g s = f s) → (∀ s ∉ A, g s = h s) →
      splice f h Aᶜ = g := by
    intro f h g A h1 h2
    funext s
    by_cases hs : s ∈ A
    · rw [splice_notMem _ _ (show s ∉ Aᶜ from fun hc => hc hs), h1 s hs]
    · rw [splice_mem _ _ hs, h2 s hs]
  constructor
  · intro h T a a' b b' h1 h2
    have := h a b a a' T
    rwa [e (g := a) (fun _ _ => rfl) (fun _ _ => rfl),
      e (g := b) (fun _ _ => rfl) (fun s hs => (h2 s hs).1.symm),
      e (g := a') (fun s hs => (h1 s hs).1.symm) (fun _ _ => rfl),
      e (g := b') (fun s hs => (h1 s hs).2.symm) (fun s hs => (h2 s hs).2.symm)] at this
  · intro h f g k k' A
    refine h A _ _ _ _ (fun s hs => ?_) fun s hs => ?_
    · have : s ∉ Aᶜ := fun hc => hc hs
      exact ⟨by rw [splice_notMem _ _ this, splice_notMem _ _ this],
        by rw [splice_notMem _ _ this, splice_notMem _ _ this]⟩
    · exact ⟨by rw [splice_mem _ _ hs, splice_mem _ _ hs],
        by rw [splice_mem _ _ hs, splice_mem _ _ hs]⟩

/-! ### Bets -/

/-- The bet that pays `x` on `A` and `y` off `A`, the book's `y_A^x` (Gilboa, p. 146). -/
noncomputable def bet (x y : X) (A : Set S) : S → X := splice (constAct S y) (constAct S x) A

/-- Events ranked by bets with prizes `x` and `y`. -/
def betRel (r : (S → X) → (S → X) → Prop) (x y : X) (A B : Set S) : Prop :=
  r (bet x y A) (bet x y B)

theorem bet_mem {x y : X} {A : Set S} {s : S} (hs : s ∈ A) : bet x y A s = x := splice_mem _ _ hs

theorem bet_notMem {x y : X} {A : Set S} {s : S} (hs : s ∉ A) : bet x y A s = y :=
  splice_notMem _ _ hs

theorem bet_univ (x y : X) : bet x y Set.univ = constAct S x :=
  funext fun _ => bet_mem (Set.mem_univ _)

theorem bet_empty (x y : X) : bet x y ∅ = constAct S y :=
  funext fun _ => bet_notMem (Set.notMem_empty _)

/-- Paying `x` on `C` as well enlarges the event of a bet. -/
theorem splice_bet_good (x y : X) (A C : Set S) :
    splice (bet x y A) (constAct S x) C = bet x y (A ∪ C) := by
  funext s
  by_cases hC : s ∈ C
  · rw [splice_mem _ _ hC, bet_mem (show s ∈ A ∪ C from Or.inr hC)]
    rfl
  · rw [splice_notMem _ _ hC]
    by_cases hA : s ∈ A
    · rw [bet_mem hA, bet_mem (show s ∈ A ∪ C from Or.inl hA)]
    · rw [bet_notMem hA, bet_notMem (show s ∉ A ∪ C from fun h => h.elim hA hC)]

/-- Paying `y` on `C` removes `C` from the event of a bet. -/
theorem splice_bet_bad (x y : X) (A C : Set S) :
    splice (bet x y A) (constAct S y) C = bet x y (A \ C) := by
  funext s
  by_cases hC : s ∈ C
  · rw [splice_mem _ _ hC, bet_notMem (show s ∉ A \ C from fun h => h.2 hC)]
    rfl
  · rw [splice_notMem _ _ hC]
    by_cases hA : s ∈ A
    · rw [bet_mem hA, bet_mem (show s ∈ A \ C from ⟨hA, hC⟩)]
    · rw [bet_notMem hA, bet_notMem (show s ∉ A \ C from fun h => hA h.1)]

/-- P2 for bets is Cancellation (Gilboa, p. 158). -/
theorem betRel_cancel (h2 : AxiomP2 r) (x y : X) {A B C : Set S} (hd : (A ∪ B) ∩ C = ∅) :
    betRel r x y A B ↔ betRel r x y (A ∪ C) (B ∪ C) := by
  have hA : A \ C = A := by
    ext s
    have := Set.eq_empty_iff_forall_notMem.1 hd s
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at this ⊢
    tauto
  have hB : B \ C = B := by
    ext s
    have := Set.eq_empty_iff_forall_notMem.1 hd s
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at this ⊢
    tauto
  have := h2 (bet x y A) (bet x y B) (constAct S y) (constAct S x) Cᶜ
  rwa [compl_compl, splice_bet_bad, splice_bet_bad, splice_bet_good, splice_bet_good, hA, hB]
    at this

/-- **Bets give a qualitative probability**, for every set of outcomes: if `x ≻ y`, then P1, P2 and
P3 make the ranking of events by bets a qualitative probability (Gilboa, p. 158). -/
theorem betRel_isQualitativeProb (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) {x y : X}
    (hxy : StrictPart r (constAct S x) (constAct S y)) :
    IsQualitativeProb Set.univ (betRel r x y) := by
  refine ⟨fun A _ B _ => h1.complete _ _, fun A _ B _ C _ => h1.trans _ _ _,
    fun A _ B _ C _ hd => betRel_cancel h2 x y hd, fun A _ => ?_, ?_⟩
  · unfold betRel
    rw [bet_empty]
    by_cases hA : IsNullEvent r A
    · have := (hA (constAct S x) (constAct S y)).1 (constAct S y)
      have e : splice (constAct S y) (constAct S y) A = constAct S y := by
        funext s
        by_cases hs : s ∈ A
        · rw [splice_mem _ _ hs]
        · rw [splice_notMem _ _ hs]
      rwa [e] at this
    · have := (h3 (constAct S y) A hA x y).1 hxy.1
      have e : splice (constAct S y) (constAct S y) A = constAct S y := by
        funext s
        by_cases hs : s ∈ A
        · rw [splice_mem _ _ hs]
        · rw [splice_notMem _ _ hs]
      rwa [e] at this
  · unfold StrictPart betRel
    rw [bet_univ, bet_empty]
    exact hxy

/-- P6 for bets with prizes `x` and `y` gives Savage's P6' for events. -/
theorem betRel_smallAdditions (h6 : AxiomP6 r) (x y : X) : SmallAdditions (betRel r x y) := by
  intro B C hBC
  obtain ⟨n, P, hP, hi⟩ := h6 (bet x y B) (bet x y C) (constAct S x) hBC
  refine ⟨n, P, hP, fun i => ?_⟩
  have := (hi i).2
  rwa [splice_bet_good] at this

/-- **Subjective probability from bets**, for every set of outcomes: under P1-P3 and P6, if `x ≻ y`,
exactly one finitely additive probability represents the ranking of events by bets, and it is
non-atomic (Gilboa, pp. 158-160). -/
theorem claim_11_7_probability_from_bets (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ μ, (IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ (betRel r x y) μ) ∧
      IsNonAtomic Set.univ μ ∧
      ∀ ν, IsFiniteProb Set.univ ν → AlmostAgrees Set.univ (betRel r x y) ν → ν = μ :=
  claim_11_7_representation (betRel_isQualitativeProb h1 h2 h3 hxy) (betRel_smallAdditions h6 x y)

/-! ### Two outcomes -/

/-- With two outcomes every act is the bet on the event where it pays `1`. -/
theorem eq_bet (f : S → Bool) : f = bet true false {s | f s = true} := by
  funext s
  by_cases hs : f s = true
  · rw [bet_mem (show s ∈ {s | f s = true} from hs), hs]
  · rw [bet_notMem (show s ∉ {s | f s = true} from hs)]
    simpa using hs

theorem event_splice (f g : S → Bool) (A : Set S) : {s | splice f g A s = true} =
    {s | g s = true} ∩ A ∪ {s | f s = true} \ A := by
  ext s
  by_cases hs : s ∈ A
  · simp [splice_mem _ _ hs, hs]
  · simp [splice_notMem _ _ hs, hs]

/-- **P1-P5 for two outcomes** (Gilboa, p. 158): with the outcomes `1 = true` and `0 = false`, the
relation satisfies P1-P5 and `1 ≻ 0` iff the ranking of events `A` by the acts `1_A` is a
qualitative probability. -/
theorem claim_11_7_two_outcomes {r : (S → Bool) → (S → Bool) → Prop} :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      StrictPart r (constAct S true) (constAct S false)) ↔
      IsQualitativeProb Set.univ (betRel r true false) := by
  constructor
  · rintro ⟨h1, h2, h3, -, -, h⟩
    exact betRel_isQualitativeProb h1 h2 h3 h
  · intro q
    have e : ∀ f g, r f g ↔ betRel r true false {s | f s = true} {s | g s = true} := by
      intro f g
      unfold betRel
      rw [← eq_bet, ← eq_bet]
    have h10 : StrictPart r (constAct S true) (constAct S false) := by
      have := q.nontrivial
      unfold StrictPart betRel at this
      rwa [bet_univ, bet_empty] at this
    have h2 : AxiomP2 r := by
      have key : ∀ (f g h : S → Bool) (A : Set S), r (splice f h Aᶜ) (splice g h Aᶜ) ↔
          betRel r true false ({s | f s = true} ∩ A) ({s | g s = true} ∩ A) := by
        intro f g h A
        rw [e, event_splice, event_splice, Set.sdiff_compl, Set.sdiff_compl, Set.union_comm,
          Set.union_comm _ ({s | g s = true} ∩ A)]
        exact (q.can (Set.disjoint_left.2 fun s hs hc => hc.2 hs.2)
          (Set.disjoint_left.2 fun s hs hc => hc.2 hs.2)).symm
      exact fun f g h h' A => by rw [key, key]
    refine ⟨⟨fun f g => ?_, fun f g h => ?_⟩, h2, fun f A hA x y => ?_, ?_, ⟨_, _, h10⟩, h10⟩
    · rw [e, e]
      exact q.tot _ _
    · rw [e, e, e]
      exact q.tr
    · have hc : ∀ x : Bool, {s | constAct S x s = true} = if x then Set.univ else ∅ := by
        intro x
        cases x <;> simp [constAct]
      have hup : r (splice f (constAct S true) A) (splice f (constAct S false) A) := by
        rw [e, event_splice, event_splice, hc, hc]
        refine q.mono ?_
        simp only [ite_true, Bool.false_eq_true, ite_false, Set.univ_inter, Set.empty_inter,
          Set.empty_union]
        exact Set.sdiff_subset.trans (by rw [Set.union_sdiff_self]; exact Set.subset_union_right)
      have hdown : ¬ r (splice f (constAct S false) A) (splice f (constAct S true) A) := by
        rw [e, event_splice, event_splice, hc, hc]
        simp only [ite_true, Bool.false_eq_true, ite_false, Set.univ_inter, Set.empty_inter]
        intro h0
        have h1 := (q.can (Set.empty_disjoint _) Set.disjoint_sdiff_right).2 h0
        refine hA fun g g' => ?_
        have key : ∀ g g' h : S → Bool, r (splice h g A) (splice h g' A) := by
          intro g g' h
          rw [e, event_splice, event_splice]
          refine q.add (q.tr (q.nonneg _ (Set.mem_univ _)) (q.tr h1
            (q.mono Set.inter_subset_right))) (q.refl _) ?_
          exact Set.disjoint_left.2 fun s hs hc => hc.2 hs.2
        exact ⟨key g g', key g' g⟩
      have hr : ∀ f, r f f := fun f => (e f f).2 (q.refl _)
      cases x <;> cases y
      · exact ⟨fun _ => hr _, fun _ => hr _⟩
      · exact ⟨fun h => (h10.2 h).elim, fun h => (hdown h).elim⟩
      · exact ⟨fun _ => hup, fun _ => h10.1⟩
      · exact ⟨fun _ => hr _, fun _ => hr _⟩
    · have key : ∀ x y : Bool, StrictPart r (constAct S x) (constAct S y) →
          x = true ∧ y = false := by
        intro x y hxy
        cases x <;> cases y
        · exact (hxy.2 hxy.1).elim
        · exact (h10.2 hxy.1).elim
        · exact ⟨rfl, rfl⟩
        · exact (hxy.2 hxy.1).elim
      intro A B x y z w hxy hzw
      obtain ⟨rfl, rfl⟩ := key x y hxy
      obtain ⟨rfl, rfl⟩ := key z w hzw
      exact Iff.rfl

/-- Without the convention `1 ≻ 0`, P1, P3 and P5 for two outcomes give only that one of the two
outcomes is better than the other. -/
theorem claim_11_7_two_outcomes_strict {r : (S → Bool) → (S → Bool) → Prop} (h1 : AxiomP1 r)
    (h3 : AxiomP3 r) (h5 : AxiomP5 r) :
    StrictPart r (constAct S true) (constAct S false) ∨
      StrictPart r (constAct S false) (constAct S true) := by
  by_contra hn
  have ht : r (constAct S true) (constAct S false) := by
    by_contra h0
    exact hn (Or.inr ⟨(h1.complete _ _).resolve_left h0, h0⟩)
  have hf : r (constAct S false) (constAct S true) := by
    by_contra h0
    exact hn (Or.inl ⟨ht, h0⟩)
  obtain ⟨f, g, hfg⟩ := h5
  -- every act is equivalent to the constant act `0`
  have key : ∀ A : Set S, r (bet true false A) (constAct S false) ∧
      r (constAct S false) (bet true false A) := by
    intro A
    have e : splice (constAct S false) (constAct S false) A = constAct S false := by
      funext s
      by_cases hs : s ∈ A
      · rw [splice_mem _ _ hs]
      · rw [splice_notMem _ _ hs]
    by_cases hA : IsNullEvent r A
    · have := hA (constAct S true) (constAct S false)
      have h4 := this.1 (constAct S false)
      have h5 := this.2 (constAct S false)
      rw [e] at h4 h5
      exact ⟨h4, h5⟩
    · have h4 := (h3 (constAct S false) A hA true false).1 ht
      have h5 := (h3 (constAct S false) A hA false true).1 hf
      rw [e] at h4 h5
      exact ⟨h4, h5⟩
  apply hfg.2
  rw [eq_bet f, eq_bet g]
  exact h1.trans _ _ _ (key _).1 (key _).2

/-- **P6 for two outcomes** (Gilboa, p. 159): for a qualitative probability, P6 on acts with two
outcomes is the condition `SmallChanges` on events. -/
theorem claim_11_7_two_outcomes_P6 {r : (S → Bool) → (S → Bool) → Prop}
    (q : IsQualitativeProb Set.univ (betRel r true false)) :
    AxiomP6 r ↔ SmallChanges (betRel r true false) := by
  constructor
  · exact fun h6 => (smallChanges_iff_smallAdditions q).2 (betRel_smallAdditions h6 _ _)
  · intro hs f g h hfg
    have e : ∀ f g, StrictPart r f g ↔
        StrictPart (betRel r true false) {s | f s = true} {s | g s = true} := by
      intro f g
      unfold StrictPart betRel
      rw [← eq_bet, ← eq_bet]
    obtain ⟨n, P, hP, hi⟩ := hs _ _ ((e f g).1 hfg)
    refine ⟨n, P, hP, fun i => ⟨?_, ?_⟩⟩
    · rw [e, event_splice, q.strict_iff]
      exact fun h0 => (hi i).2.2 (q.tr h0 (q.mono Set.subset_union_right))
    · rw [e, event_splice, q.strict_iff]
      refine fun h0 => (hi i).1.2 (q.tr (q.mono ?_) h0)
      rintro s (hs | hs)
      · exact Or.inr hs.2
      · exact Or.inl hs.1

/-- **Savage's theorem for two outcomes** (Gilboa, pp. 158-160): the relation on acts with outcomes
`1` and `0` satisfies P1-P6 and `1 ≻ 0` iff there is a non-atomic finitely additive probability `μ`
with `f ≿ g` iff `μ (f = 1) ≥ μ (g = 1)`; and then `μ` is unique. -/
theorem claim_11_7_savage_two_outcomes {r : (S → Bool) → (S → Bool) → Prop} :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧
      StrictPart r (constAct S true) (constAct S false)) ↔
      ∃! μ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        ∀ f g, r f g ↔ μ {s | g s = true} ≤ μ {s | f s = true} := by
  have e : ∀ μ : Set S → ℝ, (∀ f g, r f g ↔ μ {s | g s = true} ≤ μ {s | f s = true}) ↔
      RepresentsEvents Set.univ (betRel r true false) μ := by
    intro μ
    have h0 : ∀ A : Set S, {s | bet true false A s = true} = A := by
      intro A
      ext s
      by_cases hs : s ∈ A
      · simp [bet_mem hs, hs]
      · simp [bet_notMem hs, hs]
    constructor
    · intro h A _ B _
      unfold betRel
      rw [h, h0, h0]
    · intro h f g
      rw [← h _ (Set.mem_univ _) _ (Set.mem_univ _)]
      unfold betRel
      rw [← eq_bet, ← eq_bet]
  simp only [e]
  rw [← claim_11_7_representation_iff, ← claim_11_7_two_outcomes]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h7⟩, (claim_11_7_two_outcomes_P6
      (claim_11_7_two_outcomes.1 ⟨h1, h2, h3, h4, h5, h7⟩)).1 h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h7⟩, hs⟩
    exact ⟨h1, h2, h3, h4, h5, (claim_11_7_two_outcomes_P6
      (claim_11_7_two_outcomes.1 ⟨h1, h2, h3, h4, h5, h7⟩)).2 hs, h7⟩

end Gilboa.QualitativeProbability
