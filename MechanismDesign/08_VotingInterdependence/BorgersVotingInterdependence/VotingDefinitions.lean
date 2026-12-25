/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.RankUtility

/-!
# Direct mechanisms without transfers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.2.1 and the definitions of
Section 8.2.2 (pp. 142-145).

Agents `i : I` have preferences over a set `A` of alternatives which are linear orders. The set of
all linear orders is `LinearPref A`, the type of strict preferences of the project on MWG,
Chapter 23; `r.1 a b` is the book's `a R b` and `StrictlyPrefers r a b` is `a P b`.

* Definitions 8.1-8.6 on the full domain: `DirectMechanism`, `IsDSIC`, `IsDictatorial`,
  `IsMonotone`, `IsSetMonotone`, `RespectsUnanimity`.
* The same notions for a mechanism used on a set `D` of preference profiles only (Section 8.3 and
  Problem 8.6(a)): `IsDSICOn` and so on. The mechanism is still a function on all profiles; its
  values outside `D` play no role.
* `claim_8_2_revelation_principle`: a game with a dominant strategy for every preference of every
  agent induces a dominant strategy incentive-compatible direct mechanism with the same outcomes.
* `tierPref`: the preference that ranks by a priority number first and by a given linear order
  within the same priority. All preference profiles of this chapter are built with it.

**Departures.** The book assumes `A` finite. The definitions and most results do not need this;
where finiteness is used it is a hypothesis.
-/

namespace Borgers.VotingInterdependence

open Kreps.ChoicePreferenceUtility

variable {I A : Type*}

/-- The set of all linear orders over `A` (Börgers, p. 142): complete and transitive preferences
in which only identical alternatives are indifferent. `r.1 a b` means that `a` is weakly preferred
to `b`. -/
abbrev LinearPref (A : Type*) := MWG.MechanismDesign.StrictType A

/-- The strict preference `a P b` derived from a linear order (Börgers, p. 142). -/
def StrictlyPrefers (r : LinearPref A) (a b : A) : Prop := Strict r.1 a b

/-- A list of the agents' preference relations (Börgers, p. 142). -/
abbrev PrefProfile (I A : Type*) := I → LinearPref A

theorem pref_total (r : LinearPref A) (a b : A) : r.1 a b ∨ r.1 b a := r.2.1.1 a b

theorem pref_refl (r : LinearPref A) (a : A) : r.1 a a := (pref_total r a a).elim id id

theorem pref_trans (r : LinearPref A) {a b c : A} (h : r.1 a b) (h' : r.1 b c) : r.1 a c :=
  r.2.1.2 a b c h h'

theorem pref_antisymm (r : LinearPref A) {a b : A} (h : r.1 a b) (h' : r.1 b a) : a = b :=
  r.2.2 a b h h'

theorem strictlyPrefers_iff (r : LinearPref A) {a b : A} :
    StrictlyPrefers r a b ↔ r.1 a b ∧ a ≠ b :=
  ⟨fun h => ⟨h.1, fun e => h.2 (e ▸ h.1)⟩, fun h => ⟨h.1, fun h' => h.2 (pref_antisymm r h.1 h')⟩⟩

theorem strictlyPrefers_iff_not (r : LinearPref A) {a b : A} :
    StrictlyPrefers r a b ↔ ¬ r.1 b a :=
  ⟨fun h => h.2, fun h => ⟨(pref_total r a b).resolve_right h, h⟩⟩

/-- Every set of alternatives has a linear order. -/
theorem exists_linearPref (A : Type*) : Nonempty (LinearPref A) :=
  ⟨⟨_, MWG.SocialChoice.scorePref_mem fun _ => 0⟩⟩

/-- On a finite nonempty set of alternatives every linear order has a top element. -/
theorem exists_top [Finite A] [Nonempty A] (r : LinearPref A) : ∃ a, ∀ b, r.1 a b := by
  have := Fintype.ofFinite A
  exact ⟨MWG.MechanismDesign.topOf r.1, fun b =>
    (MWG.MechanismDesign.rankUtil_le_iff r.2.1 _ _).1 (MWG.MechanismDesign.topOf_spec r.1 b)⟩

/-- The preference that ranks alternatives by the priority `κ` (smaller is better) and, within the
same priority, by the linear order `r`. -/
def tierPref (κ : A → ℕ) (r : LinearPref A) : LinearPref A :=
  ⟨fun a b => κ a < κ b ∨ κ a = κ b ∧ r.1 a b, by
    refine ⟨⟨fun a b => ?_, fun a b c h h' => ?_⟩, fun a b h h' => ?_⟩
    · rcases lt_trichotomy (κ a) (κ b) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact (pref_total r a b).imp (fun h' => Or.inr ⟨h, h'⟩) fun h' => Or.inr ⟨h.symm, h'⟩
      · exact Or.inr (Or.inl h)
    · rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
      · exact Or.inl (h.trans h')
      · exact Or.inl (h' ▸ h)
      · exact Or.inl (h ▸ h')
      · exact Or.inr ⟨h.trans h', pref_trans r h1 h2⟩
    · rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
      · exact absurd h h'.asymm
      · exact absurd h' h.ne'
      · exact absurd h h'.ne'
      · exact pref_antisymm r h1 h2⟩

theorem tierPref_iff (κ : A → ℕ) (r : LinearPref A) (a b : A) :
    (tierPref κ r).1 a b ↔ κ a < κ b ∨ κ a = κ b ∧ r.1 a b := Iff.rfl

/-- **Definition 8.1** (Börgers, p. 142). A direct mechanism picks an alternative for every list
of linear orders. -/
abbrev DirectMechanism (I A : Type*) := PrefProfile I A → A

/-- **Definition 8.2** (Börgers, p. 143). Dominant strategy incentive compatibility. -/
def IsDSIC [DecidableEq I] (f : DirectMechanism I A) : Prop :=
  ∀ (i : I) (R : PrefProfile I A) (r' : LinearPref A), (R i).1 (f R) (f (Function.update R i r'))

/-- **Definition 8.3** (Börgers, p. 143). A mechanism is dictatorial if there is an agent whose
best alternative is always chosen. -/
def IsDictatorial (f : DirectMechanism I A) : Prop :=
  ∃ i : I, ∀ (R : PrefProfile I A) (a : A), (R i).1 (f R) a

/-- **Definition 8.4** (Börgers, p. 144). A mechanism is monotone if the choice `f R` stays the
same whenever no agent moves an alternative that was below it above it. -/
def IsMonotone (f : DirectMechanism I A) : Prop :=
  ∀ (R R' : PrefProfile I A) (a : A), f R = a →
    (∀ i b, (R i).1 a b → (R' i).1 a b) → f R' = a

/-- **Definition 8.5** (Börgers, p. 145). A mechanism is set-monotone if the choice stays in `B`
whenever only the ranking of elements of `B` changes. -/
def IsSetMonotone (f : DirectMechanism I A) : Prop :=
  ∀ (B : Set A) (R R' : PrefProfile I A), f R ∈ B →
    (∀ i a a', a ∉ B ∨ a' ∉ B → ((R' i).1 a a' ↔ (R i).1 a a')) → f R' ∈ B

/-- **Definition 8.6** (Börgers, p. 145). A mechanism respects unanimity. -/
def RespectsUnanimity (f : DirectMechanism I A) : Prop :=
  ∀ (R : PrefProfile I A) (a : A), (∀ i b, (R i).1 a b) → f R = a

/-- Definition 8.2 on a set `D` of preference profiles: no agent gains by a report that keeps the
profile in `D`. -/
def IsDSICOn [DecidableEq I] (D : Set (PrefProfile I A)) (f : DirectMechanism I A) : Prop :=
  ∀ (i : I), ∀ R ∈ D, ∀ r' : LinearPref A, Function.update R i r' ∈ D →
    (R i).1 (f R) (f (Function.update R i r'))

/-- Definition 8.3 on a set `D` of preference profiles. -/
def IsDictatorialOn (D : Set (PrefProfile I A)) (f : DirectMechanism I A) : Prop :=
  ∃ i : I, ∀ R ∈ D, ∀ a : A, (R i).1 (f R) a

/-- Definition 8.4 on a set `D` of preference profiles. -/
def IsMonotoneOn (D : Set (PrefProfile I A)) (f : DirectMechanism I A) : Prop :=
  ∀ R ∈ D, ∀ R' ∈ D, ∀ a : A, f R = a →
    (∀ i b, (R i).1 a b → (R' i).1 a b) → f R' = a

/-- Definition 8.5 on a set `D` of preference profiles. -/
def IsSetMonotoneOn (D : Set (PrefProfile I A)) (f : DirectMechanism I A) : Prop :=
  ∀ B : Set A, ∀ R ∈ D, ∀ R' ∈ D, f R ∈ B →
    (∀ i a a', a ∉ B ∨ a' ∉ B → ((R' i).1 a a' ↔ (R i).1 a a')) → f R' ∈ B

/-- Definition 8.6 on a set `D` of preference profiles. -/
def RespectsUnanimityOn (D : Set (PrefProfile I A)) (f : DirectMechanism I A) : Prop :=
  ∀ R ∈ D, ∀ a : A, (∀ i b, (R i).1 a b) → f R = a

theorem isDSICOn_univ [DecidableEq I] {f : DirectMechanism I A} :
    IsDSICOn Set.univ f ↔ IsDSIC f :=
  ⟨fun h i R r' => h i R trivial r' trivial, fun h i R _ r' _ => h i R r'⟩

theorem isDictatorialOn_univ {f : DirectMechanism I A} :
    IsDictatorialOn Set.univ f ↔ IsDictatorial f :=
  ⟨fun ⟨i, h⟩ => ⟨i, fun R => h R trivial⟩, fun ⟨i, h⟩ => ⟨i, fun R _ => h R⟩⟩

theorem isMonotoneOn_univ {f : DirectMechanism I A} : IsMonotoneOn Set.univ f ↔ IsMonotone f :=
  ⟨fun h R R' => h R trivial R' trivial, fun h R _ R' _ => h R R'⟩

theorem isSetMonotoneOn_univ {f : DirectMechanism I A} :
    IsSetMonotoneOn Set.univ f ↔ IsSetMonotone f :=
  ⟨fun h B R R' => h B R trivial R' trivial, fun h B R _ R' _ => h B R R'⟩

theorem respectsUnanimityOn_univ {f : DirectMechanism I A} :
    RespectsUnanimityOn Set.univ f ↔ RespectsUnanimity f :=
  ⟨fun h R => h R trivial, fun h R _ => h R⟩

/-- Incentive compatibility is inherited by smaller domains. -/
theorem IsDSICOn.mono [DecidableEq I] {D D' : Set (PrefProfile I A)} {f : DirectMechanism I A}
    (h : IsDSICOn D f) (hD : D' ⊆ D) : IsDSICOn D' f :=
  fun i R hR r' hr' => h i R (hD hR) r' (hD hr')

/-- In the game with strategy sets `S i` and outcome function `g`, the strategy `σ i r` is a
dominant strategy of agent `i` for every preference `r` (Börgers, p. 142; the extensive game is
given by its strategic form). -/
def IsDominantStrategyProfile [DecidableEq I] {S : I → Type*} (g : (∀ i, S i) → A)
    (σ : ∀ i, LinearPref A → S i) : Prop :=
  ∀ (i : I) (r : LinearPref A) (s : ∀ j, S j) (s' : S i),
    r.1 (g (Function.update s i (σ i r))) (g (Function.update s i s'))

/-- **The revelation principle** (Börgers, p. 142). If every preference of every agent has a
dominant strategy in the game `g`, the direct mechanism that computes the outcome of these
strategies is dominant strategy incentive-compatible. -/
theorem claim_8_2_revelation_principle [DecidableEq I] {S : I → Type*} (g : (∀ i, S i) → A)
    (σ : ∀ i, LinearPref A → S i) (h : IsDominantStrategyProfile g σ) :
    IsDSIC fun R : PrefProfile I A => g fun i => σ i (R i) := by
  intro i R r'
  have h1 := h i (R i) (fun j => σ j (R j)) (σ i r')
  have e : (fun j => σ j (Function.update R i r' j)) =
      Function.update (fun j => σ j (R j)) i (σ i r') := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [Function.update_eq_self] at h1
  change (R i).1 _ (g fun j => σ j (Function.update R i r' j))
  rw [e]
  exact h1

/-- **The revelation principle**, converse (Börgers, p. 142). A direct mechanism is dominant
strategy incentive-compatible exactly if telling the truth is a dominant strategy in it. -/
theorem claim_8_2_truth_dominant [DecidableEq I] (f : DirectMechanism I A) :
    IsDSIC f ↔ IsDominantStrategyProfile (S := fun _ : I => LinearPref A) f fun _ r => r := by
  constructor
  · intro h i r s s'
    simpa using h i (Function.update s i r) s'
  · intro h i R r'
    simpa using h i (R i) R r'

end Borgers.VotingInterdependence
