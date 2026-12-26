import MWGMechanismDesign.RankUtility
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import MWGSocialChoice.SinglePeaked
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Fin.Basic
import MWGMechanismDesign.GibbardSatterthwaite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MWGMechanismDesign.LinearBIC
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import BorgersIncentiveCompatibility.AppliedModels
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import BorgersIncentiveCompatibility.LotteryOutcomes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import BorgersIncentiveCompatibility.RevenueEquivalence
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Monotone direct mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.2.2 (pp. 144-145) and
Problems 8.6(a) and 8.6(c) (pp. 153-154).

* `proposition_8_2`: dominant strategy incentive compatibility implies monotonicity.
* `proposition_8_3`: monotonicity implies set-monotonicity.
* `proposition_8_4`: a monotone mechanism with range `A` respects unanimity.
* Problem 8.6(a), restricted domains. Proposition 8.2 holds on every product of individual domains
  (`problem_8_a_proposition_8_2`) and fails on some other sets of profiles
  (`problem_8_a_proposition_8_2_fails`). Proposition 8.3 holds on every domain and for every range
  (`problem_8_a_proposition_8_3`). Proposition 8.4 holds on every domain for every alternative in
  the range (`problem_8_a_proposition_8_4`), hence as stated if the range is `A`; it fails if the
  range is smaller (`problem_8_a_proposition_8_4_fails`).
* `problem_8_c`: a monotone mechanism with range `A` never picks a Pareto-dominated alternative.
-/

namespace Borgers.VotingInterdependence

variable {I A : Type*}

/-- The first step of the proof of Proposition 8.2 (Börgers, pp. 144-145): the preferences of one
agent change, in any domain. -/
theorem dsic_single_change [DecidableEq I] {D : Set (PrefProfile I A)} {f : DirectMechanism I A}
    (hf : IsDSICOn D f) {i : I} {R : PrefProfile I A} {r' : LinearPref A} (hR : R ∈ D)
    (hR' : Function.update R i r' ∈ D) (h : ∀ b, (R i).1 (f R) b → r'.1 (f R) b) :
    f (Function.update R i r') = f R := by
  -- the truth is optimal at `R`, so the old choice is above the new one, also under `r'`
  have h1 := h _ (hf i R hR r' hR')
  -- the truth is optimal at the new profile, so the new choice is above the old one
  have h2 := hf i _ hR' (R i) (by simpa using hR)
  rw [Function.update_idem, Function.update_eq_self, Function.update_self] at h2
  exact pref_antisymm r' h2 h1

/-- **Problem 8.6(a)**, Proposition 8.2 (Börgers, p. 153). On a product of sets of individual
preferences, dominant strategy incentive compatibility implies monotonicity, whatever the range. -/
theorem problem_8_a_proposition_8_2 [Finite I] [DecidableEq I] (D : I → Set (LinearPref A))
    {f : DirectMechanism I A} (hf : IsDSICOn {R | ∀ i, R i ∈ D i} f) :
    IsMonotoneOn {R | ∀ i, R i ∈ D i} f := by
  have := Fintype.ofFinite I
  rintro R hR R' hR' a rfl h
  -- the agents in `T` have already changed their preferences
  have key : ∀ T : Finset I, f (fun i => if i ∈ T then R' i else R i) = f R := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      have e : (fun j => if j ∈ insert i T then R' j else R j) =
          Function.update (fun j => if j ∈ T then R' j else R j) i (R' i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have hmem : ∀ T : Finset I,
          (fun j => if j ∈ T then R' j else R j) ∈ {R : PrefProfile I A | ∀ i, R i ∈ D i} := by
        intro T j
        dsimp only
        split_ifs
        · exact hR' j
        · exact hR j
      have hm := hmem (insert i T)
      rw [e] at hm ⊢
      rw [dsic_single_change hf (hmem T) hm, ih]
      rw [ih]
      simpa [hi] using h i
  simpa using key Finset.univ

/-- **Proposition 8.2** (Börgers, pp. 144-145). A dominant strategy incentive-compatible direct
mechanism is monotone. -/
theorem proposition_8_2 [Finite I] [DecidableEq I] {f : DirectMechanism I A} (hf : IsDSIC f) :
    IsMonotone f := by
  have h := problem_8_a_proposition_8_2 (fun _ : I => Set.univ) (f := f)
    ((isDSICOn_univ.2 hf).mono (Set.subset_univ _))
  exact fun R R' => h R (fun _ => trivial) R' fun _ => trivial

/-- **Problem 8.6(a)**, Proposition 8.3 (Börgers, p. 153). Monotonicity implies set-monotonicity
on every set of preference profiles and for every range. -/
theorem problem_8_a_proposition_8_3 (D : Set (PrefProfile I A)) {f : DirectMechanism I A}
    (hf : IsMonotoneOn D f) : IsSetMonotoneOn D f := by
  intro B R hR R' hR' hB h
  by_contra hB'
  refine hB' ((hf R' hR' R hR (f R') rfl fun i b hb => ?_) ▸ hB)
  exact (h i _ b (Or.inl hB')).1 hb

/-- **Proposition 8.3** (Börgers, p. 145). A monotone direct mechanism is set-monotone. -/
theorem proposition_8_3 {f : DirectMechanism I A} (hf : IsMonotone f) : IsSetMonotone f :=
  isSetMonotoneOn_univ.1 (problem_8_a_proposition_8_3 _ (isMonotoneOn_univ.2 hf))

/-- **Problem 8.6(a)**, Proposition 8.4 (Börgers, p. 153). On every set `D` of preference profiles
a monotone mechanism picks a unanimously best alternative if that alternative is picked at some
profile in `D`. -/
theorem problem_8_a_proposition_8_4 (D : Set (PrefProfile I A)) {f : DirectMechanism I A}
    (hf : IsMonotoneOn D f) {a : A} (ha : a ∈ f '' D) {R : PrefProfile I A} (hR : R ∈ D)
    (h : ∀ i b, (R i).1 a b) : f R = a := by
  obtain ⟨R₀, hR₀, rfl⟩ := ha
  exact hf R₀ hR₀ R hR _ rfl fun i b _ => h i b

/-- **Problem 8.6(a)**, Proposition 8.4 with range `A` on the restricted domain (Börgers,
p. 153). -/
theorem problem_8_a_proposition_8_4_onto (D : Set (PrefProfile I A)) {f : DirectMechanism I A}
    (hf : IsMonotoneOn D f) (hr : f '' D = Set.univ) : RespectsUnanimityOn D f :=
  fun _ hR a h => problem_8_a_proposition_8_4 D hf (hr ▸ Set.mem_univ a) hR h

/-- **Proposition 8.4** (Börgers, p. 145). A monotone direct mechanism with range `A` respects
unanimity. -/
theorem proposition_8_4 {f : DirectMechanism I A} (hf : IsMonotone f)
    (hr : Function.Surjective f) : RespectsUnanimity f :=
  respectsUnanimityOn_univ.1 (problem_8_a_proposition_8_4_onto _ (isMonotoneOn_univ.2 hf)
    (by rw [Set.image_univ, hr.range_eq]))

/-- The preference that puts `a` on top and is otherwise the linear order `r`. -/
noncomputable def topPrefOf (a : A) (r : LinearPref A) : LinearPref A := by
  classical exact tierPref (fun x => if x = a then 0 else 1) r

theorem topPrefOf_top (a : A) (r : LinearPref A) (b : A) : (topPrefOf a r).1 a b := by
  classical
  rw [topPrefOf, tierPref_iff]
  by_cases hb : b = a
  · subst hb; exact Or.inr ⟨rfl, pref_refl r _⟩
  · exact Or.inl (by simp [hb])

/-- Every alternative is the best one of some linear order. -/
theorem exists_pref_top (a : A) : ∃ r : LinearPref A, ∀ b, r.1 a b :=
  ⟨topPrefOf a (exists_linearPref A).some, topPrefOf_top a _⟩

/-- **Problem 8.6(a)**, Proposition 8.2 (Börgers, p. 153): on a set of profiles that is not a
product, incentive compatibility need not imply monotonicity, even if the range is `A`. Two agents,
two alternatives; the domain has two profiles that differ in both components. -/
theorem problem_8_a_proposition_8_2_fails :
    ∃ (D : Set (PrefProfile (Fin 2) Bool)) (f : DirectMechanism (Fin 2) Bool),
      IsDSICOn D f ∧ f '' D = Set.univ ∧ ¬ IsMonotoneOn D f := by
  classical
  obtain ⟨r, hr⟩ := exists_pref_top true
  obtain ⟨s, hs⟩ := exists_pref_top false
  have hrs : r ≠ s := by
    rintro rfl
    exact Bool.noConfusion (pref_antisymm r (hr false) (hs true))
  have hne : (fun _ : Fin 2 => r) ≠ fun _ => s := fun h => hrs (congrFun h 0)
  refine ⟨{fun _ => r, fun _ => s}, fun R => if R = fun _ => r then false else true, ?_, ?_, ?_⟩
  · intro i R hR r' hR'
    have e : Function.update R i r' = R := by
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
      have hj' : Function.update R i r' j = R j := Function.update_of_ne hj _ _
      rcases hR with rfl | rfl <;> rcases hR' with h | h <;> rw [h] at hj' ⊢
      · exact absurd hj'.symm hrs
      · exact absurd hj' hrs
    rw [e]
    exact pref_refl _ _
  · refine Set.eq_univ_of_forall fun b => ?_
    cases b
    · exact ⟨_, Or.inl rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, by simp [hne.symm]⟩
  · intro h
    have h1 := h _ (Or.inl rfl) _ (Or.inr rfl) false (by simp) fun i b _ => hs b
    simp [hne.symm] at h1

/-- **Problem 8.6(a)**, Proposition 8.4 (Börgers, p. 153): without the assumption on the range a
monotone mechanism need not respect unanimity. The constant mechanisms are examples, on the full
domain, as soon as there are two alternatives. -/
theorem problem_8_a_proposition_8_4_fails [Nontrivial A] (a : A) :
    IsMonotone (fun _ : PrefProfile I A => a) ∧
      ¬ RespectsUnanimity (fun _ : PrefProfile I A => a) := by
  refine ⟨fun _ _ _ h _ => h, fun h => ?_⟩
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨r, hr⟩ := exists_pref_top b
  exact hb (h (fun _ => r) b fun _ => hr).symm

/-- **Problem 8.6(c)** (Börgers, p. 154). A monotone mechanism with range `A` never picks an
alternative when every agent strictly prefers another one. (With no agents the premise that all
agents prefer `a` is empty, so there must be an agent.) -/
theorem problem_8_c [Nonempty I] {f : DirectMechanism I A} (hf : IsMonotone f)
    (hr : Function.Surjective f) :
    ¬ ∃ (R : PrefProfile I A) (a : A), ∀ i, StrictlyPrefers (R i) a (f R) := by
  classical
  rintro ⟨R, a, h⟩
  have hne : f R ≠ a := fun e =>
    ((strictlyPrefers_iff _).1 (h (Classical.arbitrary I))).2 e.symm
  -- move `a` to the top of every ranking, leaving the rest unchanged: the choice stays the same
  have h1 : f (fun i => topPrefOf a (R i)) = f R := by
    refine hf R _ _ rfl fun i b hb => ?_
    have hba : b ≠ a := fun e => (h i).2 (e ▸ hb)
    rw [topPrefOf, tierPref_iff]
    exact Or.inr ⟨by simp [hba, hne], hb⟩
  -- but `a` is now unanimously best
  exact hne (h1 ▸ proposition_8_4 hf hr _ a fun i => topPrefOf_top a (R i))

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reny's proof: the preference profiles of Figures 8.1-8.9

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.2.3 (pp. 146-149). The
agents are numbered `0, …, N - 1` here (`1, …, N` in the book). In each figure the dots stand for
the other alternatives, ranked by an arbitrary linear order `Q i` that may depend on the agent.

For a monotone mechanism `f` that respects unanimity and two alternatives `a ≠ b`:

* `figure_8_2`: `b` is last and `a` first for all agents; `a` is chosen.
* `figure_8_3` moves `b` just below `a` for one more agent; `a` is still chosen.
* `figure_8_4` exchanges `a` and `b` for that agent; `a` or `b` is chosen.
* `pivotal_agent`: some agent `n` is the first for whom the choice switches from `a`
  (Figure 8.5) to `b` (Figure 8.6).
* `figure_8_8`, `figure_8_7`: `a` is moved down for all agents except `n`; the choices are the
  same as in Figures 8.6 and 8.5.
* `figure_8_9`, with a third alternative `c`: `a` is chosen.
* `figure_8_1`: `a` is first for agent `n`, last for all others, and `a` is chosen.
* `dictator_for`: hence `n` gets `a` whenever `a` is `n`'s best alternative.

The third alternative is used in Figures 8.9 and 8.1 only (Problem 8.6(b); see
`GibbardSatterthwaite`).
-/

namespace Borgers.VotingInterdependence

variable {A : Type*} {N : ℕ}

/-- Priorities that give `a` the value `i` and `b` the value `j`; all others have the value 5. -/
noncomputable def placeTwo (a : A) (i : ℕ) (b : A) (j : ℕ) : A → ℕ := by
  classical exact fun x => if x = a then i else if x = b then j else 5

/-- Priorities that give `a` the value `i`, `b` the value `j` and `c` the value `k`; all others
have the value 5. -/
noncomputable def placeThree (a : A) (i : ℕ) (b : A) (j : ℕ) (c : A) (k : ℕ) : A → ℕ := by
  classical exact fun x => if x = a then i else if x = b then j else if x = c then k else 5

theorem placeTwo_fst (a b : A) (i j : ℕ) : placeTwo a i b j a = i := by simp [placeTwo]

theorem placeTwo_snd {a b : A} (h : a ≠ b) (i j : ℕ) : placeTwo a i b j b = j := by
  simp [placeTwo, h.symm]

theorem placeTwo_other {a b x : A} (ha : x ≠ a) (hb : x ≠ b) (i j : ℕ) :
    placeTwo a i b j x = 5 := by simp [placeTwo, ha, hb]

theorem placeThree_fst (a b c : A) (i j k : ℕ) : placeThree a i b j c k a = i := by
  simp [placeThree]

theorem placeThree_snd {a b : A} (h : a ≠ b) (c : A) (i j k : ℕ) :
    placeThree a i b j c k b = j := by simp [placeThree, h.symm]

theorem placeThree_trd {a b c : A} (ha : a ≠ c) (hb : b ≠ c) (i j k : ℕ) :
    placeThree a i b j c k c = k := by simp [placeThree, ha.symm, hb.symm]

theorem placeThree_other {a b c x : A} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i j k : ℕ) :
    placeThree a i b j c k x = 5 := by simp [placeThree, ha, hb, hc]

/-- The profile in which the agents before `k` rank `b` first and `a` second, and the others rank
`a` first and `b` last. Figure 8.2 is `k = 0`, Figure 8.4 is `k = 1` and Figure 8.6 is
`k = n + 1`. -/
noncomputable def switchedProfile (a b : A) (Q : PrefProfile (Fin N) A) (k : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < k then tierPref (placeTwo a 1 b 0) (Q i) else tierPref (placeTwo a 0 b 9) (Q i)

/-- The profile in which the agents before `n` rank `b` first and `a` second, agent `n` ranks `a`
first and `b` second, and the others rank `a` first and `b` last. Figure 8.3 is `n = 0`, Figure 8.5
is the general case. -/
noncomputable def raisedProfile (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 1 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 0 b 1) (Q i)
  else tierPref (placeTwo a 0 b 9) (Q i)

/-- The profile of Figure 8.7: the agents before `n` rank `b` first and `a` last, agent `n` ranks
`a` first and `b` second, and the others rank `a` second to last and `b` last. -/
noncomputable def profile_8_7 (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 9 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 0 b 1) (Q i)
  else tierPref (placeTwo a 8 b 9) (Q i)

/-- The profile of Figure 8.8: as Figure 8.7, except that agent `n` ranks `b` first and `a`
second. -/
noncomputable def profile_8_8 (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 9 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 1 b 0) (Q i)
  else tierPref (placeTwo a 8 b 9) (Q i)

/-- The profile of Figure 8.9: agent `n` ranks `a, c, b` at the top; at the bottom the agents
before `n` rank `c, b, a` and those after `n` rank `c, a, b`. -/
noncomputable def profile_8_9 (a b c : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeThree a 9 b 8 c 7) (Q i)
  else if i.val = n then tierPref (placeThree a 0 b 2 c 1) (Q i)
  else tierPref (placeThree a 8 b 9 c 7) (Q i)

/-- The profile of Figure 8.1: agent `n` ranks `a, c, b` at the top and all others rank `c, b, a`
at the bottom. -/
noncomputable def profile_8_1 (a b c : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val = n then tierPref (placeThree a 0 b 2 c 1) (Q i)
  else tierPref (placeThree a 9 b 8 c 7) (Q i)

variable {f : DirectMechanism (Fin N) A} {a b c : A} (Q : PrefProfile (Fin N) A)

/-- **Figure 8.2** (Börgers, p. 146). Every agent ranks `a` first and `b` last; `a` is chosen. -/
theorem figure_8_2 (hU : RespectsUnanimity f) : f (switchedProfile a b Q 0) = a := by
  refine hU _ a fun i x => ?_
  simp only [switchedProfile, Nat.not_lt_zero, ↓reduceIte, tierPref_iff, placeTwo_fst]
  by_cases hx : x = a
  · subst hx; simp [placeTwo_fst, pref_refl]
  · by_cases hx' : x = b
    · subst hx'; simp [placeTwo_snd (Ne.symm hx)]
    · simp [placeTwo_other hx hx']

/-- **Figures 8.3 and 8.5** (Börgers, pp. 146-148). Moving `b` up to the place just below `a` for
agent `n` does not change the choice `a`. -/
theorem figure_8_3 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (switchedProfile a b Q n) = a) : f (raisedProfile a b Q n) = a := by
  refine hM _ _ a h fun i x => ?_
  simp only [switchedProfile, raisedProfile]
  by_cases hx : x = a
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = b
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_other]

/-- **Figure 8.4** (Börgers, p. 147). Moving `b` above `a` for agent `n`, the choice becomes `b` or
stays `a`, by set-monotonicity for `{a, b}`. -/
theorem figure_8_4 (hS : IsSetMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (raisedProfile a b Q n) = a) :
    f (switchedProfile a b Q (n + 1)) = a ∨ f (switchedProfile a b Q (n + 1)) = b := by
  refine hS {a, b} _ _ (Or.inl h) fun i x y hxy => ?_
  simp only [switchedProfile, raisedProfile, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    Nat.lt_succ_iff_lt_or_eq] at hxy ⊢
  by_cases h1 : i.val < n
  · simp [h1]
  by_cases h2 : i.val = n
  · simp only [h2, lt_irrefl, or_true, ↓reduceIte, tierPref_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
      by_cases hyb : y = b <;> simp_all [placeTwo_fst, placeTwo_snd, placeTwo_other]
  · simp [h1, h2]

/-- If all agents rank `b` first, `b` is chosen (Börgers, p. 147). -/
theorem all_switched (hU : RespectsUnanimity f) (hab : a ≠ b) :
    f (switchedProfile a b Q N) = b := by
  refine hU _ b fun i x => ?_
  simp only [switchedProfile, i.isLt, ↓reduceIte, tierPref_iff, placeTwo_snd hab]
  by_cases hx' : x = b
  · subst hx'; simp [placeTwo_snd hab, pref_refl]
  · by_cases hx : x = a
    · subst hx; simp [placeTwo_fst]
    · simp [placeTwo_other hx hx']

/-- **Figures 8.5 and 8.6** (Börgers, pp. 147-148). There is a first agent `n` for whom the choice
switches from `a` to `b` when `b` is moved to the top of that agent's ranking. -/
theorem pivotal_agent (hM : IsMonotone f) (hU : RespectsUnanimity f) (hab : a ≠ b) :
    ∃ n : Fin N, f (raisedProfile a b Q n) = a ∧ f (switchedProfile a b Q (n + 1)) = b := by
  classical
  have hex : ∃ k, f (switchedProfile a b Q k) ≠ a :=
    ⟨N, by rw [all_switched Q hU hab]; exact hab.symm⟩
  have hpos : Nat.find hex ≠ 0 := fun h0 => Nat.find_spec hex (h0 ▸ figure_8_2 Q hU)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hle : Nat.find hex ≤ N := Nat.find_min' hex (by rw [all_switched Q hU hab]; exact hab.symm)
  have h1 : f (switchedProfile a b Q n) = a := not_not.1 (Nat.find_min hex (by omega))
  have h2 := figure_8_3 Q hM hab h1
  refine ⟨⟨n, by omega⟩, h2, ?_⟩
  exact (figure_8_4 Q (proposition_8_3 hM) hab h2).resolve_left
    fun e => Nat.find_spec hex (by rw [hn]; exact e)

/-- **Figure 8.8** (Börgers, p. 148). Moving `a` down for all agents except `n` in Figure 8.6 does
not change the choice `b`. -/
theorem figure_8_8 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (switchedProfile a b Q (n + 1)) = b) : f (profile_8_8 a b Q n) = b := by
  refine hM _ _ b h fun i x => ?_
  simp only [switchedProfile, profile_8_8, Nat.lt_succ_iff_lt_or_eq]
  by_cases hx : x = b
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = a
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_snd, placeTwo_other]

/-- **Figure 8.7** (Börgers, pp. 148-149). The choice is `a`: by set-monotonicity from Figure 8.8 it
is `a` or `b`, and if it were `b` it would be `b` in Figure 8.5. -/
theorem figure_8_7 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h5 : f (raisedProfile a b Q n) = a) (h6 : f (switchedProfile a b Q (n + 1)) = b) :
    f (profile_8_7 a b Q n) = a := by
  have h : f (profile_8_7 a b Q n) = a ∨ f (profile_8_7 a b Q n) = b := by
    refine proposition_8_3 hM {a, b} _ _ (Or.inr (figure_8_8 Q hM hab h6)) fun i x y hxy => ?_
    simp only [profile_8_7, profile_8_8, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      at hxy ⊢
    by_cases h1 : i.val < n
    · simp [h1]
    by_cases h2 : i.val = n
    · simp only [h2, lt_irrefl, ↓reduceIte, tierPref_iff]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
        by_cases hyb : y = b <;> simp_all [placeTwo_fst, placeTwo_snd, placeTwo_other]
    · simp [h1, h2]
  refine h.resolve_right fun hb => hab ?_
  rw [← h5]
  refine hM _ _ b hb fun i x => ?_
  simp only [raisedProfile, profile_8_7]
  by_cases hx : x = b
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = a
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_snd, placeTwo_other]

/-- **Figure 8.9** (Börgers, p. 149). A third alternative `c` is moved up for agent `n` and down for
the others; the position of `a` relative to the others is unchanged, so `a` is chosen. -/
theorem figure_8_9 (hM : IsMonotone f) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n : ℕ}
    (h : f (profile_8_7 a b Q n) = a) : f (profile_8_9 a b c Q n) = a := by
  refine hM _ _ a h fun i x => ?_
  simp only [profile_8_7, profile_8_9]
  by_cases hx : x = a
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = b
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd, placeThree_fst,
      placeThree_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_other, placeThree_fst]
    by_cases hxc : x = c <;> simp_all [placeThree_trd, placeThree_other]

/-- **Figure 8.1** (Börgers, pp. 146, 149). Agent `n` ranks `a` first, all others rank `a` last, and
`a` is chosen. By set-monotonicity from Figure 8.9 the choice is `a` or `b`; if it were `b`, it
would still be `b` with `c` at the top of all rankings, against unanimity. -/
theorem figure_8_1 (hM : IsMonotone f) (hU : RespectsUnanimity f) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {n : ℕ} (h : f (profile_8_9 a b c Q n) = a) :
    f (profile_8_1 a b c Q n) = a := by
  have h : f (profile_8_1 a b c Q n) = a ∨ f (profile_8_1 a b c Q n) = b := by
    refine proposition_8_3 hM {a, b} _ _ (Or.inl h) fun i x y hxy => ?_
    simp only [profile_8_1, profile_8_9, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      at hxy ⊢
    by_cases h2 : i.val = n
    · simp [h2]
    by_cases h1 : i.val < n
    · simp [h1, h2]
    simp only [h1, h2, ↓reduceIte, tierPref_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
      by_cases hyb : y = b <;> by_cases hxc : x = c <;> by_cases hyc : y = c <;>
      simp_all [placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other]
  refine h.resolve_right fun hb => hbc ?_
  -- move `c` to the top of every ranking
  let R' : PrefProfile (Fin N) A := fun i =>
    if i.val = n then tierPref (placeThree a 1 b 2 c 0) (Q i)
    else tierPref (placeThree a 9 b 8 c 0) (Q i)
  have hc : f R' = c := by
    refine hU _ c fun i x => ?_
    simp only [R']
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> split_ifs <;>
      simp_all [tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other,
        pref_refl]
  rw [← hc]
  refine (hM _ R' b hb fun i x => ?_).symm
  simp only [profile_8_1, R']
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> split_ifs <;>
    simp_all [tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other]

/-- For every alternative `a` there is a dictator for `a` (Börgers, p. 146): an agent `n` such that
`a` is chosen whenever `n` ranks `a` first. -/
theorem dictator_for (hM : IsMonotone f) (hU : RespectsUnanimity f)
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (a : A) :
    ∃ n : Fin N, ∀ R : PrefProfile (Fin N) A, (∀ x, (R n).1 a x) → f R = a := by
  obtain ⟨b, c, hab, hac, hbc⟩ : ∃ b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hA
    by_cases hx : a = x
    · subst hx; exact ⟨y, z, hxy, hxz, hyz⟩
    · by_cases hy : a = y
      · subst hy; exact ⟨x, z, hx, hyz, hxz⟩
      · exact ⟨x, y, hx, hy, hxy⟩
  let Q : PrefProfile (Fin N) A := fun _ => (exists_linearPref A).some
  obtain ⟨n, h5, h6⟩ := pivotal_agent Q hM hU hab
  have h1 := figure_8_1 Q hM hU hab hac hbc
    (figure_8_9 Q hM hab hac hbc (figure_8_7 Q hM hab h5 h6))
  refine ⟨n, fun R hR => hM _ R a h1 fun i x => ?_⟩
  by_cases hin : i = n
  · subst hin; exact fun _ => hR x
  · have hin' : i.val ≠ n.val := fun e => hin (Fin.ext e)
    by_cases hxa : x = a
    · subst hxa; exact fun _ => pref_refl _ _
    · by_cases hxb : x = b <;> by_cases hxc : x = c <;>
        simp_all [profile_8_1, tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd,
          placeThree_other]

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Gibbard-Satterthwaite theorem

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 8.2.2-8.2.3 (pp. 143-149).

* `proposition_8_5`: with at least three alternatives, a monotone mechanism with range `A` is
  dictatorial. The proof is the book's (Reny's), with the profiles of `RenyFigures`.
* `proposition_8_1`: the Gibbard-Satterthwaite theorem. `proposition_8_1_general` is the version for
  a possibly infinite set of alternatives.
* `claim_8_2_range`: the range may be a proper subset of `A`. If it has at least three elements, the
  mechanism is dominant strategy incentive-compatible exactly if some agent always gets his or her
  best alternative in the range. `claim_8_2_irrelevant_alternatives`: preferences over alternatives
  outside the range have no influence.
* `gibbard_satterthwaite_utility_form`: Proposition 23.C.3 of MWG, derived from Proposition 8.1.

"At least three elements" is `3 ≤ Nat.card A`, which includes that `A` is finite.
-/

namespace Borgers.VotingInterdependence

variable {I A : Type*}

/-- The end of the proof of Proposition 8.5 (Börgers, p. 146), agents numbered: the dictators for
the different alternatives are the same agent, and this agent is a dictator. -/
theorem dictatorial_of_monotone_fin {N : ℕ} {f : DirectMechanism (Fin N) A} (hM : IsMonotone f)
    (hU : RespectsUnanimity f) (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) : IsDictatorial f := by
  classical
  choose d hd using dictator_for hM hU hA
  have hsame : ∀ a b, d a = d b := by
    intro a b
    by_contra hne
    -- the dictator for `a` ranks `a` first and the dictator for `b` ranks `b` first
    let r := (exists_linearPref A).some
    let R : PrefProfile (Fin N) A := fun i => if i = d a then topPrefOf a r else topPrefOf b r
    have h1 : f R = a := hd a R fun x => by simpa [R] using topPrefOf_top a r x
    have h2 : f R = b := hd b R fun x => by simpa [R, Ne.symm hne] using topPrefOf_top b r x
    exact hne (by rw [← h1, ← h2])
  obtain ⟨a₀, -⟩ := hA
  refine ⟨d a₀, fun R y => ?_⟩
  by_contra hy
  -- otherwise move `y` to the top for the dictator: the choice cannot change, but must be `y`
  have hne : f R ≠ y := fun e => hy (e ▸ pref_refl _ _)
  have h1 : f (Function.update R (d a₀) (topPrefOf y (R (d a₀)))) = f R := by
    refine hM R _ _ rfl fun i b hb => ?_
    by_cases hi : i = d a₀
    · subst hi
      have hby : b ≠ y := fun e => hy (e ▸ hb)
      rw [Function.update_self, topPrefOf, tierPref_iff]
      exact Or.inr ⟨by simp [hby, hne], hb⟩
    · rwa [Function.update_of_ne hi]
  refine hne (h1 ▸ hd y _ fun x => ?_)
  rw [hsame y a₀, Function.update_self]
  exact topPrefOf_top y _ x

/-- **Proposition 8.5** (Börgers, pp. 146-149), for a possibly infinite set of alternatives. -/
theorem proposition_8_5_general [Finite I] {f : DirectMechanism I A}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hr : Function.Surjective f) (hM : IsMonotone f) :
    IsDictatorial f := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  -- number the agents
  let g : DirectMechanism (Fin N) A := fun R => f fun i => R (e i)
  have hgM : IsMonotone g := fun R R' a h h' => hM _ _ a h fun i => h' (e i)
  have hgr : Function.Surjective g := fun a => by
    obtain ⟨R, hR⟩ := hr a
    exact ⟨fun n => R (e.symm n), by simp [g, hR]⟩
  obtain ⟨n, hn⟩ := dictatorial_of_monotone_fin hgM (proposition_8_4 hgM hgr) hA
  refine ⟨e.symm n, fun R a => ?_⟩
  have := hn (fun n => R (e.symm n)) a
  simpa [g] using this

theorem exists_three_of_card (hA : 3 ≤ Nat.card A) : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have := Nat.finite_of_card_ne_zero (α := A) (by omega)
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hA
  exact Fintype.two_lt_card_iff.1 hA

/-- **Proposition 8.5** (Börgers, pp. 146-149). If `A` has at least three elements and the range
of `f` is `A`, a monotone direct mechanism is dictatorial. -/
theorem proposition_8_5 [Finite I] {f : DirectMechanism I A} (hA : 3 ≤ Nat.card A)
    (hr : Set.range f = Set.univ) (hM : IsMonotone f) : IsDictatorial f :=
  proposition_8_5_general (exists_three_of_card hA) (Set.range_eq_univ.1 hr) hM

/-- The sufficiency part of Proposition 8.1 (Börgers, p. 144), on every domain and for any number
of alternatives: a dictatorial mechanism is dominant strategy incentive-compatible. -/
theorem claim_8_2_sufficiency [DecidableEq I] {D : Set (PrefProfile I A)} {f : DirectMechanism I A}
    (h : IsDictatorialOn D f) : IsDSICOn D f := by
  obtain ⟨d, hd⟩ := h
  intro i R hR r' hR'
  by_cases hi : i = d
  · subst hi; exact hd R hR _
  · have h2 := hd _ hR' (f R)
    rw [Function.update_of_ne (Ne.symm hi)] at h2
    rw [pref_antisymm (R d) h2 (hd R hR _)]
    exact pref_refl _ _

/-- **Proposition 8.1**, the Gibbard-Satterthwaite theorem (Börgers, p. 143), for a possibly
infinite set of alternatives. -/
theorem proposition_8_1_general [Finite I] [DecidableEq I] {f : DirectMechanism I A}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hr : Function.Surjective f) :
    IsDSIC f ↔ IsDictatorial f :=
  ⟨fun h => proposition_8_5_general hA hr (proposition_8_2 h), fun h =>
    isDSICOn_univ.1 (claim_8_2_sufficiency (isDictatorialOn_univ.2 h))⟩

/-- **Proposition 8.1**, the Gibbard-Satterthwaite theorem (Börgers, p. 143). If `A` has at least
three elements and the range of `f` is `A`, then `f` is dominant strategy incentive-compatible if
and only if it is dictatorial. -/
theorem proposition_8_1 [Finite I] [DecidableEq I] {f : DirectMechanism I A} (hA : 3 ≤ Nat.card A)
    (hr : Set.range f = Set.univ) : IsDSIC f ↔ IsDictatorial f :=
  proposition_8_1_general (exists_three_of_card hA) (Set.range_eq_univ.1 hr)

/-- The rule that picks the best alternative of agent `d`. -/
noncomputable def dictatorship [Finite A] [Nonempty A] (d : I) : DirectMechanism I A :=
  fun R => (exists_top (R d)).choose

theorem dictatorship_best [Finite A] [Nonempty A] (d : I) (R : PrefProfile I A) (a : A) :
    (R d).1 (dictatorship d R) a := (exists_top (R d)).choose_spec a

/-- The hypotheses of Propositions 8.1-8.5 are satisfied by a dictatorship: it is dictatorial,
incentive-compatible, monotone, set-monotone, respects unanimity and has range `A`. -/
theorem proposition_8_1_instance [Finite I] [DecidableEq I] [Finite A] [Nonempty A] (d : I) :
    IsDictatorial (dictatorship (A := A) d) ∧ IsDSIC (dictatorship (A := A) d) ∧
      IsMonotone (dictatorship (A := A) d) ∧ IsSetMonotone (dictatorship (A := A) d) ∧
      RespectsUnanimity (dictatorship (A := A) d) ∧
      Set.range (dictatorship (A := A) d) = Set.univ := by
  have h1 : IsDictatorial (dictatorship (A := A) d) := ⟨d, dictatorship_best d⟩
  have h2 := isDSICOn_univ.1 (claim_8_2_sufficiency (isDictatorialOn_univ.2 h1))
  have h3 : RespectsUnanimity (dictatorship (A := A) d) := fun R a h =>
    pref_antisymm (R d) (dictatorship_best d R a) (h d _)
  refine ⟨h1, h2, proposition_8_2 h2, proposition_8_3 (proposition_8_2 h2), h3,
    Set.range_eq_univ.2 fun a => ?_⟩
  obtain ⟨r, hr⟩ := exists_pref_top a
  exact ⟨fun _ => r, h3 _ a fun _ => hr⟩

/-- Preferences over alternatives outside the range do not influence the outcome (Börgers,
p. 144). -/
theorem claim_8_2_irrelevant_alternatives [Finite I] [DecidableEq I] {f : DirectMechanism I A}
    (hf : IsDSIC f) {R R' : PrefProfile I A}
    (h : ∀ i, ∀ a ∈ Set.range f, ∀ b ∈ Set.range f, (R i).1 a b ↔ (R' i).1 a b) : f R = f R' := by
  classical
  have hM := proposition_8_2 hf
  -- move the range to the top of all rankings
  let κ : A → ℕ := fun x => if x ∈ Set.range f then 0 else 1
  have key : ∀ R₀ : PrefProfile I A,
      (∀ i, ∀ a ∈ Set.range f, ∀ b ∈ Set.range f, (R₀ i).1 a b ↔ (R' i).1 a b) →
      f (fun i => tierPref κ (R' i)) = f R₀ := by
    intro R₀ h₀
    refine hM R₀ _ _ rfl fun i b hb => ?_
    have hmem : f R₀ ∈ Set.range f := ⟨R₀, rfl⟩
    rw [tierPref_iff]
    by_cases hbr : b ∈ Set.range f
    · exact Or.inr ⟨by simp only [κ, hmem, hbr, ↓reduceIte], (h₀ i _ hmem b hbr).1 hb⟩
    · exact Or.inl (by simp only [κ, hmem, hbr, ↓reduceIte]; exact Nat.zero_lt_one)
  rw [← key R h, key R' fun _ _ _ _ _ => Iff.rfl]

/-- The linear order induced on a subset. -/
def restrictPref (B : Set A) (r : LinearPref A) : LinearPref B :=
  ⟨fun a b => r.1 a b, ⟨fun a b => pref_total r a b, fun _ _ _ h h' => pref_trans r h h'⟩,
    fun _ _ h h' => Subtype.ext (pref_antisymm r h h')⟩

/-- A linear order on a subset `B` extends to the whole set, for instance with `B` on top. -/
theorem exists_extendPref (B : Set A) (s : LinearPref B) :
    ∃ r : LinearPref A, ∀ a b : B, r.1 a b ↔ s.1 a b := by
  classical
  obtain ⟨r₀⟩ := exists_linearPref A
  refine ⟨⟨fun a b => if ha : a ∈ B then (if hb : b ∈ B then s.1 ⟨a, ha⟩ ⟨b, hb⟩ else True)
    else (b ∉ B ∧ r₀.1 a b), ⟨fun a b => ?_, fun a b c => ?_⟩, fun a b => ?_⟩, fun a b => ?_⟩
  · by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp only [ha, hb, ↓reduceDIte, not_true,
      not_false_iff, false_and, true_and, or_true, true_or]
    · exact pref_total s _ _
    · exact pref_total r₀ _ _
  · by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> by_cases hc : c ∈ B <;>
      simp only [ha, hb, hc, ↓reduceDIte, not_true, not_false_iff, false_and, true_and,
        false_implies, implies_true]
    · exact pref_trans s
    · exact pref_trans r₀
  · by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp only [ha, hb, ↓reduceDIte, not_true,
      not_false_iff, false_and, true_and, false_implies, implies_true]
    · exact fun h h' => congrArg Subtype.val (pref_antisymm s h h')
    · exact pref_antisymm r₀
  · simp

/-- **The range of `f` may be smaller than `A`** (Börgers, p. 144). If the range has at least three
elements, `f` is dominant strategy incentive-compatible exactly if there is an agent for whom the
choice is always the best alternative in the range. -/
theorem claim_8_2_range [Finite I] [DecidableEq I] {f : DirectMechanism I A}
    (hr : ∃ a ∈ Set.range f, ∃ b ∈ Set.range f, ∃ c ∈ Set.range f, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    IsDSIC f ↔ ∃ i : I, ∀ R : PrefProfile I A, ∀ a ∈ Set.range f, (R i).1 (f R) a := by
  constructor
  · intro hf
    choose ext hext using exists_extendPref (Set.range f)
    -- redefine the set of alternatives to be the range
    let g : DirectMechanism I (Set.range f) := fun T => ⟨f fun i => ext (T i), _, rfl⟩
    have hg : ∀ R : PrefProfile I A, (g fun i => restrictPref _ (R i)).1 = f R := fun R =>
      claim_8_2_irrelevant_alternatives hf fun i a ha b hb =>
        hext (restrictPref _ (R i)) ⟨a, ha⟩ ⟨b, hb⟩
    have hgic : IsDSIC g := by
      intro i T t'
      have h1 := hf i (fun j => ext (T j)) (ext t')
      have e : (fun j => ext (Function.update T i t' j)) =
          Function.update (fun j => ext (T j)) i (ext t') := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      refine (hext (T i) _ _).1 ?_
      change (ext (T i)).1 (f _) (f fun j => ext (Function.update T i t' j))
      rw [e]
      exact h1
    have hgr : Function.Surjective g := by
      rintro ⟨_, R, rfl⟩
      exact ⟨fun i => restrictPref _ (R i), Subtype.ext (hg R)⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hr
    obtain ⟨i, hi⟩ := (proposition_8_1_general ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, by simpa using hab,
      by simpa using hac, by simpa using hbc⟩ hgr).1 hgic
    refine ⟨i, fun R x hx => ?_⟩
    have := hi (fun i => restrictPref _ (R i)) ⟨x, hx⟩
    rw [← hg R]
    exact this
  · rintro ⟨d, hd⟩ i R r'
    by_cases hi : i = d
    · subst hi; exact hd R _ ⟨_, rfl⟩
    · have h2 := hd (Function.update R i r') (f R) ⟨R, rfl⟩
      rw [Function.update_of_ne (Ne.symm hi)] at h2
      rw [pref_antisymm (R d) h2 (hd R _ ⟨_, rfl⟩)]
      exact pref_refl _ _

/-- **The Gibbard-Satterthwaite theorem in utility form**, derived from Proposition 8.1: this is
Proposition 23.C.3 of MWG (`MWG.MechanismDesign.proposition_23_C_3`), where the types of agent `i`
are arbitrary and represent, through `u i`, exactly the linear orders over `X`. -/
theorem gibbard_satterthwaite_utility_form {Θ : I → Type*} [Finite I] [DecidableEq I]
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) {u : (i : I) → A → Θ i → ℝ}
    {f : ((i : I) → Θ i) → A}
    (hR : ∀ i, MWG.MechanismDesign.prefSet u i = MWG.SocialChoice.StrictPrefs A)
    (hr : Function.Surjective f) :
    MWG.MechanismDesign.StrategyProof u f ↔ MWG.MechanismDesign.Dictatorial u f := by
  refine ⟨fun h => ?_, MWG.MechanismDesign.strategyProof_of_dictatorial fun i => (hR i).le⟩
  -- the linear order of a type, and a type for every linear order
  let ord : ∀ i, Θ i → LinearPref A := fun i t =>
    ⟨MWG.MechanismDesign.inducedPref u i t, (hR i).le ⟨t, rfl⟩⟩
  have hex : ∀ i (r : LinearPref A), ∃ t : Θ i, ord i t = r := fun i r => by
    obtain ⟨t, ht⟩ := (hR i).ge r.2
    exact ⟨t, Subtype.ext ht⟩
  choose typ htyp using hex
  have hrel : ∀ i r (a b : A), r.1 a b ↔ u i b (typ i r) ≤ u i a (typ i r) := fun i r a b => by
    conv_lhs => rw [← htyp i r]
    rfl
  -- `f` depends on the linear orders of the types only
  have hdep : ∀ θ, f (fun i => typ i (ord i (θ i))) = f θ := fun θ =>
    MWG.MechanismDesign.gs_step_1 (fun i => (hR i).le) h θ _ fun i z hz =>
      (hrel i (ord i (θ i)) (f θ) z).1 hz
  let g : DirectMechanism I A := fun R => f fun i => typ i (R i)
  have hg : IsDSIC g := by
    intro i R r'
    have h1 := h i (fun j => typ j (R j)) (typ i r')
    have e : (fun j => typ j (Function.update R i r' j)) =
        Function.update (fun j => typ j (R j)) i (typ i r') := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    refine (hrel i (R i) _ _).2 ?_
    change u i (f fun j => typ j (Function.update R i r' j)) _ ≤ _
    rw [e]
    exact h1
  have hgr : Function.Surjective g := fun a => by
    obtain ⟨θ, rfl⟩ := hr a
    exact ⟨fun i => ord i (θ i), hdep θ⟩
  obtain ⟨d, hd⟩ := (proposition_8_1_general hA hgr).1 hg
  refine ⟨d, fun θ y => ?_⟩
  have h1 := hd (fun i => ord i (θ i)) y
  change (ord d (θ d)).1 (f _) y at h1
  rw [hdep] at h1
  exact h1

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two alternatives, and where the third one is used

Börgers, *An Introduction to the Theory of Mechanism Design*, p. 144 and Problem 8.6(b) (p. 153).

* `majorityRule a b t`: the alternative with more votes wins; the tie-breaking rule `t` may depend
  on the whole profile. With two alternatives it is dominant strategy incentive-compatible for
  every `t` (`claim_8_2_majority_dsic`).
* It is not dictatorial if ties go to a fixed alternative and there are at least two agents, or for
  any `t` if there are at least three agents (`claim_8_2_majority_not_dictatorial`,
  `claim_8_2_majority_not_dictatorial_of_three`). The book says "clearly not dictatorial" for an
  arbitrary tie-breaking rule. That fails with one agent, and with two agents if ties are broken in
  favour of the first (`claim_8_2_majority_not_dictatorial_printed_false`).
* `claim_8_2_exact_number`: with at least two agents, "every incentive-compatible mechanism with
  range `A` is dictatorial" is true exactly if `A` does not have exactly two elements.
* `problem_8_b`: the profiles of Figures 8.2-8.8 need only two alternatives (see the hypotheses of
  the lemmas of `RenyFigures`). The third one, `c`, is needed to exclude `b` in Figure 8.1: with two
  alternatives there is a monotone rule with range `A` that picks `b` whenever one agent ranks `a`
  first and all others rank `a` last.
-/

namespace Borgers.VotingInterdependence

variable {I A : Type*}

/-- The number of agents who prefer `a` to `b`. -/
noncomputable def votes [Fintype I] (R : PrefProfile I A) (a b : A) : ℕ := by
  classical exact (Finset.univ.filter fun i => (R i).1 a b).card

/-- Majority voting between `a` and `b` with the tie-breaking rule `t` (Börgers, p. 144). -/
noncomputable def majorityRule [Fintype I] (a b : A) (t : PrefProfile I A → A) :
    DirectMechanism I A := fun R =>
  if votes R b a < votes R a b then a else if votes R a b < votes R b a then b else t R

theorem majorityRule_swap [Fintype I] (a b : A) (t : PrefProfile I A → A) :
    majorityRule a b t = majorityRule b a t := by
  funext R
  unfold majorityRule
  split_ifs <;> first | rfl | omega

theorem votes_add [Fintype I] (R : PrefProfile I A) {a b : A} (hab : a ≠ b) :
    votes R a b + votes R b a = Fintype.card I := by
  classical
  have h : (Finset.univ.filter fun i => (R i).1 b a) =
      Finset.univ.filter fun i => ¬ (R i).1 a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h h' => hab (pref_antisymm _ h' h), fun h => (pref_total _ _ _).resolve_left h⟩
  unfold votes
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- With two alternatives a linear order is determined by its best one. -/
theorem pref_eq_of_two {a b : A} (hA : ∀ x : A, x = a ∨ x = b) {r r' : LinearPref A}
    (h : r.1 a b) (h' : r'.1 a b) : r = r' := by
  have key : ∀ s : LinearPref A, s.1 a b → ∀ x y, s.1 x y ↔ (x = a ∨ y = b) := by
    intro s hs x y
    rcases hA x with rfl | rfl <;> rcases hA y with rfl | rfl
    · simp [pref_refl]
    · simp [hs]
    · constructor
      · exact fun e => Or.inl (pref_antisymm s e hs)
      · rintro (e | e) <;> subst e <;> exact pref_refl _ _
    · simp [pref_refl]
  refine Subtype.ext (funext fun x => funext fun y => propext ?_)
  rw [key r h, key r' h']

/-- An agent who prefers `a` never regrets voting for `a`. -/
theorem majority_truthful [Fintype I] [DecidableEq I] {a b : A} (hab : a ≠ b)
    (hA : ∀ x : A, x = a ∨ x = b) (t : PrefProfile I A → A) (i : I) (R : PrefProfile I A)
    (r' : LinearPref A) (h : (R i).1 a b) :
    (R i).1 (majorityRule a b t R) (majorityRule a b t (Function.update R i r')) := by
  classical
  have hbest : ∀ x, (R i).1 a x := fun x => by
    rcases hA x with rfl | rfl
    · exact pref_refl _ _
    · exact h
  rcases pref_total r' a b with h' | h'
  · rw [pref_eq_of_two hA h' h, Function.update_eq_self]
    exact pref_refl _ _
  · rcases hA (majorityRule a b t R) with e | e
    · rw [e]; exact hbest _
    · -- `b` has at least as many votes at `R`, and more after the change
      have hle : votes R a b ≤ votes R b a := by
        by_contra hc
        rw [majorityRule] at e
        simp only [not_le.1 hc, ↓reduceIte] at e
        exact hab e
      have hlt : votes (Function.update R i r') a b < votes R a b := by
        unfold votes
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2
          ⟨i, by simpa using h, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hji : j = i
          · subst hji; exact h
          · rwa [Function.update_of_ne hji] at hj
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
          exact fun hc => hab (pref_antisymm _ hc h')
      have h1 := votes_add R hab
      have h2 := votes_add (Function.update R i r') hab
      have e' : majorityRule a b t (Function.update R i r') = b := by
        unfold majorityRule
        split_ifs <;> first | rfl | omega
      rw [e, e']
      exact pref_refl _ _

/-- **Voting with two alternatives** (Börgers, p. 144). Majority voting is dominant strategy
incentive-compatible for every tie-breaking rule. -/
theorem claim_8_2_majority_dsic [Fintype I] [DecidableEq I] {a b : A} (hab : a ≠ b)
    (hA : ∀ x : A, x = a ∨ x = b) (t : PrefProfile I A → A) : IsDSIC (majorityRule a b t) := by
  intro i R r'
  rcases pref_total (R i) a b with h | h
  · exact majority_truthful hab hA t i R r' h
  · rw [majorityRule_swap]
    exact majority_truthful hab.symm (fun x => (hA x).symm) t i R r' h

/-- If all agents prefer `a`, majority voting picks `a`. -/
theorem majorityRule_unanimous [Fintype I] [Nonempty I] {a b : A} (hab : a ≠ b)
    (t : PrefProfile I A → A) {R : PrefProfile I A} (h : ∀ i, (R i).1 a b) :
    majorityRule a b t R = a := by
  classical
  have h1 := votes_add R hab
  have h2 : votes R a b = Fintype.card I := by
    unfold votes
    rw [Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ]
  have h3 := Fintype.card_pos (α := I)
  unfold majorityRule
  split_ifs <;> first | rfl | omega

/-- With two alternatives and at least one agent the range of majority voting is `A`. -/
theorem claim_8_2_majority_range [Fintype I] [Nonempty I] {a b : A} (hab : a ≠ b)
    (hA : ∀ x : A, x = a ∨ x = b) (t : PrefProfile I A → A) :
    Set.range (majorityRule a b t) = Set.univ := by
  refine Set.range_eq_univ.2 fun x => ?_
  obtain ⟨r, hr⟩ := exists_pref_top x
  refine ⟨fun _ => r, ?_⟩
  rcases hA x with rfl | rfl
  · exact majorityRule_unanimous hab t fun _ => hr b
  · rw [majorityRule_swap]; exact majorityRule_unanimous hab.symm t fun _ => hr a

/-- The profile in which agent `i` prefers `a` and all others prefer `b`: `a` has one vote. -/
theorem exists_lone_voter [Fintype I] {a b : A} (hab : a ≠ b) (i : I) :
    ∃ R : PrefProfile I A, (∀ x, (R i).1 a x) ∧ (∀ j, j ≠ i → ∀ x, (R j).1 b x) ∧
      votes R a b = 1 := by
  classical
  obtain ⟨r, hr⟩ := exists_pref_top a
  obtain ⟨s, hs⟩ := exists_pref_top b
  refine ⟨fun j => if j = i then r else s, by simpa using hr, fun j hj => by simpa [hj] using hs,
    ?_⟩
  unfold votes
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.ext fun j => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · simp [hj, hr]
  · simpa [hj] using fun h => hab (pref_antisymm s h (hs a))

/-- **Voting with two alternatives** (Börgers, p. 144). With at least two agents and ties broken in
favour of a fixed alternative, majority voting is not dictatorial. -/
theorem claim_8_2_majority_not_dictatorial [Fintype I] {a b : A} (hab : a ≠ b)
    (hA : ∀ x : A, x = a ∨ x = b) (hI : 2 ≤ Fintype.card I) (c : A) :
    ¬ IsDictatorial (majorityRule (I := I) a b fun _ => c) := by
  -- by symmetry ties go to `b`
  have key : ∀ a b : A, a ≠ b → ¬ IsDictatorial (majorityRule (I := I) a b fun _ => b) := by
    rintro a b hab ⟨i, hi⟩
    obtain ⟨R, hR, -, hv⟩ := exists_lone_voter hab i
    have h1 := votes_add R hab
    have e : majorityRule a b (fun _ => b) R = b := by
      unfold majorityRule
      split_ifs <;> first | rfl | omega
    exact hab (pref_antisymm _ (hR _) (e ▸ hi R a))
  rcases hA c with rfl | rfl
  · rw [majorityRule_swap]; exact key b c hab.symm
  · exact key a c hab

/-- **Voting with two alternatives** (Börgers, p. 144). With at least three agents, majority voting
is not dictatorial, whatever the tie-breaking rule. -/
theorem claim_8_2_majority_not_dictatorial_of_three [Fintype I] {a b : A} (hab : a ≠ b)
    (hI : 3 ≤ Fintype.card I) (t : PrefProfile I A → A) :
    ¬ IsDictatorial (majorityRule a b t) := by
  rintro ⟨i, hi⟩
  obtain ⟨R, hR, -, hv⟩ := exists_lone_voter hab i
  have h1 := votes_add R hab
  have e : majorityRule a b t R = b := by
    unfold majorityRule
    split_ifs <;> first | rfl | omega
  exact hab (pref_antisymm _ (hR _) (e ▸ hi R a))

/-- **Voting with two alternatives** (Börgers, p. 144), as printed: "with some arbitrary
tie-breaking rule" majority voting need not be nondictatorial. It is dictatorial with one agent,
and with two agents if ties are broken in favour of the first one's best alternative. -/
theorem claim_8_2_majority_not_dictatorial_printed_false :
    (∀ t, IsDictatorial (majorityRule (I := Fin 1) true false t)) ∧
      ∃ t, IsDictatorial (majorityRule (I := Fin 2) true false t) := by
  have two : ∀ x : Bool, x = true ∨ x = false := by decide
  constructor
  · intro t
    refine ⟨0, fun R x => ?_⟩
    rcases pref_total (R 0) true false with h | h
    · rw [majorityRule_unanimous (by decide) t fun i => by rwa [Subsingleton.elim i 0]]
      rcases two x with rfl | rfl
      · exact pref_refl _ _
      · exact h
    · rw [majorityRule_swap,
        majorityRule_unanimous (by decide) t fun i => by rwa [Subsingleton.elim i 0]]
      rcases two x with rfl | rfl
      · exact h
      · exact pref_refl _ _
  · refine ⟨dictatorship 0, 0, fun R x => ?_⟩
    have hbest := dictatorship_best (0 : Fin 2) R
    have key : majorityRule true false (dictatorship 0) R = dictatorship 0 R := by
      rcases pref_total (R 0) true false with h | h <;>
        rcases pref_total (R 1) true false with h' | h'
      · rw [majorityRule_unanimous (by decide) _ (Fin.forall_fin_two.2 ⟨h, h'⟩)]
        exact pref_antisymm _ ((two (dictatorship 0 R)).elim (fun e => e ▸ pref_refl _ _)
          fun e => e ▸ h) (hbest _)
      · have h1 : votes R true false = 1 := by
          have : ¬ (R 1).1 true false := fun e => Bool.noConfusion (pref_antisymm _ e h')
          unfold votes
          simp [Finset.filter, Fin.univ_succ, h, this]
        have h2 := votes_add R (a := true) (b := false) (by decide)
        rw [h1, Fintype.card_fin] at h2
        unfold majorityRule
        split_ifs <;> first | rfl | omega
      · have h1 : votes R false true = 1 := by
          have : ¬ (R 1).1 false true := fun e => Bool.noConfusion (pref_antisymm _ e h')
          unfold votes
          simp [Finset.filter, Fin.univ_succ, h, this]
        have h2 := votes_add R (a := true) (b := false) (by decide)
        rw [h1, Fintype.card_fin] at h2
        unfold majorityRule
        split_ifs <;> first | rfl | omega
      · rw [majorityRule_swap,
          majorityRule_unanimous (by decide) _ (Fin.forall_fin_two.2 ⟨h, h'⟩)]
        exact pref_antisymm _ ((two (dictatorship 0 R)).elim (fun e => e ▸ h)
          fun e => e ▸ pref_refl _ _) (hbest _)
    rw [key]
    exact hbest x

/-- **How many alternatives are needed** (Börgers, p. 144). With at least two agents, all dominant
strategy incentive-compatible mechanisms with range `A` are dictatorial if and only if the number
of alternatives is not two. -/
theorem claim_8_2_exact_number [Finite I] [DecidableEq I] (hI : 2 ≤ Nat.card I) :
    (∀ f : DirectMechanism I A, IsDSIC f → Set.range f = Set.univ → IsDictatorial f) ↔
      Nat.card A ≠ 2 := by
  have := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at hI
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  constructor
  · intro h h2
    obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 h2
    have hA : ∀ x : A, x = a ∨ x = b := fun x => by simpa using hu.ge (Set.mem_univ x)
    exact claim_8_2_majority_not_dictatorial hab hA hI b
      (h _ (claim_8_2_majority_dsic hab hA _) (claim_8_2_majority_range hab hA _))
  · intro h2 f hf hr
    by_cases h3 : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c
    · exact (proposition_8_1_general h3 (Set.range_eq_univ.1 hr)).1 hf
    · -- at most one alternative
      have hs : ∀ a b : A, a = b := by
        intro a b
        by_contra hab
        refine h2 (Nat.card_eq_two_iff.2 ⟨a, b, hab, Set.eq_univ_of_forall fun c => ?_⟩)
        by_contra hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        exact h3 ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2⟩
      exact ⟨Classical.arbitrary I, fun R a => hs (f R) a ▸ pref_refl _ _⟩

/-- **Problem 8.6(b)** (Börgers, p. 153). The third alternative is used in the last step of the
proof of Proposition 8.5, to show that `b` is not chosen in the profile of Figure 8.1. With two
alternatives and at least two agents that step fails: there is a monotone mechanism with range `A`
that respects unanimity and picks `b` at every profile in which one agent ranks `a` first and all
others rank `a` last. -/
theorem problem_8_b [Finite I] {a b : A} (hab : a ≠ b) (hA : ∀ x : A, x = a ∨ x = b)
    (hI : 2 ≤ Nat.card I) :
    ∃ f : DirectMechanism I A, IsMonotone f ∧ Set.range f = Set.univ ∧ RespectsUnanimity f ∧
      ∀ (n : I) (R : PrefProfile I A), (∀ x, (R n).1 a x) → (∀ i, i ≠ n → ∀ x, (R i).1 x a) →
        f R = b := by
  classical
  have := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at hI
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have hM := proposition_8_2 (claim_8_2_majority_dsic (I := I) hab hA fun _ => b)
  have hr := claim_8_2_majority_range (I := I) hab hA fun _ => b
  refine ⟨_, hM, hr, proposition_8_4 hM (Set.range_eq_univ.1 hr), fun n R h h' => ?_⟩
  have hv : votes R a b = 1 := by
    unfold votes
    rw [Finset.card_eq_one]
    refine ⟨n, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = n
    · simp [hj, h]
    · simpa [hj] using fun e => hab (pref_antisymm _ e (h' j hj b))
  have h1 := votes_add R hab
  unfold majorityRule
  split_ifs <;> first | rfl | omega

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Single-peaked preferences

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.3 (pp. 149-150).

The labels `1, …, K` of the alternatives are a linear order on a finite set `A`.

* `IsSinglePeaked`: the definition for any linear order on `A`. By `isSinglePeaked_fin_iff` it is
  the book's definition with neighbouring labels, after a correction.
* As printed, condition (ii) says that `ℓ - 1` is preferred to `ℓ` for `ℓ ≤ k(i)`, which contradicts
  the peak. `singlePeaked_printed_iff`: the only preference with the printed property is
  `1, 2, …, K`; `singlePeaked_printed_no_onto`: no mechanism on the printed domain has range
  `A`.
* `isSinglePeaked_iff_mwg`: agreement with Definition 21.D.4 of MWG.
* `claim_8_3_interior_not_worst` and `claim_8_3_figure_8_1`: where the proof of the
  Gibbard-Satterthwaite theorem fails. An alternative with others on both sides is never ranked
  last, so the profile of Figure 8.1 is not in the domain.
-/

namespace Borgers.VotingInterdependence

/-- The best alternative of a linear order on a finite set: the book's `k(i)`. -/
noncomputable def bestOf {A : Type*} [Finite A] [Nonempty A] (r : LinearPref A) : A :=
  (exists_top r).choose

theorem bestOf_spec {A : Type*} [Finite A] [Nonempty A] (r : LinearPref A) (a : A) :
    r.1 (bestOf r) a := (exists_top r).choose_spec a

theorem bestOf_eq {A : Type*} [Finite A] [Nonempty A] {r : LinearPref A} {a : A}
    (h : ∀ b, r.1 a b) : bestOf r = a := pref_antisymm r (bestOf_spec r a) (h _)

variable {I A : Type*} [LinearOrder A]

/-- `r` is single-peaked with peak `k` (Börgers, p. 149): `k` is the best alternative, and
preference declines to the right and to the left of `k`. -/
def IsSinglePeakedAt (k : A) (r : LinearPref A) : Prop :=
  (∀ a, r.1 k a) ∧ (∀ x y, k ≤ x → x ≤ y → r.1 x y) ∧ ∀ x y, x ≤ k → y ≤ x → r.1 x y

/-- Single-peaked preferences (Börgers, p. 149, corrected). -/
def IsSinglePeaked (r : LinearPref A) : Prop := ∃ k, IsSinglePeakedAt k r

/-- The restricted domain: all agents have single-peaked preferences (Börgers, p. 150). -/
def singlePeakedProfiles (I A : Type*) [LinearOrder A] : Set (PrefProfile I A) :=
  {R | ∀ i, IsSinglePeaked (R i)}

/-- An alternative between the peak and `z` is at least as good as `z`. -/
theorem IsSinglePeakedAt.between {k : A} {r : LinearPref A} (h : IsSinglePeakedAt k r) {w z : A}
    (h' : (k ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ k)) : r.1 w z :=
  h'.elim (fun h' => h.2.1 w z h'.1 h'.2) fun h' => h.2.2 w z h'.2 h'.1

theorem IsSinglePeaked.at_bestOf [Finite A] [Nonempty A] {r : LinearPref A}
    (h : IsSinglePeaked r) : IsSinglePeakedAt (bestOf r) r := by
  obtain ⟨k, hk⟩ := h
  rwa [bestOf_eq hk.1]

/-- Every alternative is the peak of a single-peaked preference. -/
theorem exists_singlePeaked (k : A) : ∃ r : LinearPref A, IsSinglePeakedAt k r := by
  refine ⟨⟨fun x y => (k ≤ x ∧ (y < k ∨ x ≤ y)) ∨ (x < k ∧ y ≤ x), ⟨fun x y => ?_,
    fun x y z h h' => ?_⟩, fun x y h h' => ?_⟩, fun a => ?_, fun x y h h' => ?_, fun x y h h' => ?_⟩
  · rcases lt_or_ge x k with hx | hx <;> rcases lt_or_ge y k with hy | hy
    · exact (le_total y x).imp (fun h => Or.inr ⟨hx, h⟩) fun h => Or.inr ⟨hy, h⟩
    · exact Or.inr (Or.inl ⟨hy, Or.inl hx⟩)
    · exact Or.inl (Or.inl ⟨hx, Or.inl hy⟩)
    · exact (le_total x y).imp (fun h => Or.inl ⟨hx, Or.inr h⟩) fun h => Or.inl ⟨hy, Or.inr h⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine Or.inl ⟨h1, h4.imp id fun h4 => ?_⟩
      exact (h2.resolve_left h3.not_gt).trans h4
    · exact Or.inl ⟨h1, Or.inl (h4.trans_lt h3)⟩
    · exact absurd (h3.trans h2) h1.not_ge
    · exact Or.inr ⟨h1, h4.trans h2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact le_antisymm (h2.resolve_left h3.not_gt) (h4.resolve_left h1.not_gt)
    · exact absurd (h1.trans h4) h3.not_ge
    · exact absurd (h3.trans h2) h1.not_ge
    · exact le_antisymm h4 h2
  · exact Or.inl ⟨le_rfl, lt_or_ge a k⟩
  · exact Or.inl ⟨h, Or.inr h'⟩
  · rcases h.lt_or_eq with h1 | rfl
    · exact Or.inr ⟨h1, h'⟩
    · exact Or.inl ⟨le_rfl, lt_or_ge y x⟩

/-- A single-peaked profile with prescribed peaks. -/
theorem exists_singlePeaked_profile [Finite A] [Nonempty A] (p : I → A) :
    ∃ R ∈ singlePeakedProfiles I A, ∀ i, bestOf (R i) = p i := by
  choose r hr using exists_singlePeaked (A := A)
  exact ⟨fun i => r (p i), fun i => ⟨_, hr (p i)⟩, fun i => bestOf_eq (hr (p i)).1⟩

/-- Single-peakedness in the sense of Börgers is the strict single-peakedness of MWG (Definition
21.D.3 and the set `𝓟_≥`, pp. 801-803). -/
theorem isSinglePeaked_iff_mwg (r : LinearPref A) :
    IsSinglePeaked r ↔ r.1 ∈ MWG.SocialChoice.StrictSinglePeakedPrefs A := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨⟨r.2.1, k, fun y z => ⟨fun hz hy => ?_, fun hz hy => ?_⟩⟩, r.2.2⟩
    · exact (strictlyPrefers_iff r).2 ⟨h3 z y hz hy.le, hy.ne'⟩
    · exact (strictlyPrefers_iff r).2 ⟨h2 z y hz hy.le, hy.ne⟩
  · rintro ⟨⟨-, k, hk⟩, -⟩
    have h2 : ∀ x y, k ≤ x → x ≤ y → r.1 x y := fun x y hx hy => by
      rcases hy.lt_or_eq with h | rfl
      · exact ((hk y x).2 hx h).1
      · exact pref_refl r _
    have h3 : ∀ x y, x ≤ k → y ≤ x → r.1 x y := fun x y hx hy => by
      rcases hy.lt_or_eq with h | rfl
      · exact ((hk y x).1 hx h).1
      · exact pref_refl r _
    exact ⟨k, fun a => (le_total k a).elim (h2 k a le_rfl) (h3 k a le_rfl), h2, h3⟩

/-- The book's definition for alternatives labelled `1, …, K` (Börgers, p. 149), corrected: if
`ℓ ≥ k(i)` then `ℓ` is preferred to `ℓ + 1`, and if `ℓ ≤ k(i)` then `ℓ` is preferred to `ℓ - 1`. In
the statement `m` is the right neighbour of `l`. -/
theorem isSinglePeaked_fin_iff {K : ℕ} (r : LinearPref (Fin K)) :
    IsSinglePeaked r ↔ ∃ k : Fin K, (∀ a, r.1 k a) ∧ ∀ l m : Fin K, m.val = l.val + 1 →
      (k ≤ l → r.1 l m) ∧ (m ≤ k → r.1 m l) := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨k, h1, fun l m hlm => ⟨fun h => h2 l m h ?_, fun h => h3 m l h ?_⟩⟩ <;>
      exact Fin.le_def.2 (by omega)
  · rintro ⟨k, h1, h⟩
    refine ⟨k, h1, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
    · -- step from `x` to the right
      have key : ∀ n (hn : x.val + n < K), r.1 x ⟨x.val + n, hn⟩ := by
        intro n
        induction n with
        | zero => exact fun _ => pref_refl r _
        | succ n ih =>
          intro hn
          refine pref_trans r (ih (by omega)) ((h _ _ rfl).1 (hx.trans ?_))
          exact Fin.le_def.2 (Nat.le_add_right _ _)
      have h2 := key (y.val - x.val) (by have := y.isLt; have := Fin.le_def.1 hy; omega)
      have e : (⟨x.val + (y.val - x.val), by have := y.isLt; have := Fin.le_def.1 hy; omega⟩ :
          Fin K) = y := Fin.ext (by have := Fin.le_def.1 hy; simp only; omega)
      rwa [e] at h2
    · -- step from `x` to the left
      have key : ∀ n (hn : n ≤ x.val), r.1 x ⟨x.val - n, by omega⟩ := by
        intro n
        induction n with
        | zero => exact fun _ => pref_refl r _
        | succ n ih =>
          intro hn
          refine pref_trans r (ih (by omega)) ((h ⟨x.val - (n + 1), by omega⟩ ⟨x.val - n, by omega⟩
            (by simp only; omega)).2 (le_trans ?_ hx))
          exact Fin.le_def.2 (Nat.sub_le _ _)
      have h2 := key (x.val - y.val) (Nat.sub_le _ _)
      have e : (⟨x.val - (x.val - y.val), by omega⟩ : Fin K) = y :=
        Fin.ext (by have := Fin.le_def.1 hy; simp only; omega)
      rwa [e] at h2

/-- The definition of single-peakedness as printed (Börgers, p. 149): if `ℓ ≤ k(i)`, then `ℓ - 1`
is preferred to `ℓ`. -/
def IsSinglePeakedPrinted {K : ℕ} (r : LinearPref (Fin K)) : Prop :=
  ∃ k : Fin K, (∀ a, r.1 k a) ∧ ∀ l m : Fin K, m.val = l.val + 1 →
    (k ≤ l → r.1 l m) ∧ (m ≤ k → r.1 l m)

/-- As printed, only the preference that ranks the alternatives in the order of their labels is
single-peaked. -/
theorem singlePeaked_printed_iff {K : ℕ} (r : LinearPref (Fin (K + 1))) :
    IsSinglePeakedPrinted r ↔ ∀ x y, r.1 x y ↔ x ≤ y := by
  constructor
  · rintro ⟨k, -, h⟩
    have key : ∀ x y : Fin (K + 1), x ≤ y → r.1 x y := by
      have step : ∀ l m : Fin (K + 1), m.val = l.val + 1 → r.1 l m := fun l m hlm => by
        rcases le_or_gt k l with hk | hk
        · exact (h l m hlm).1 hk
        · exact (h l m hlm).2 (Fin.le_def.2 (by have := Fin.lt_def.1 hk; omega))
      intro x y hxy
      have go : ∀ n (hn : x.val + n < K + 1), r.1 x ⟨x.val + n, hn⟩ := by
        intro n
        induction n with
        | zero => exact fun _ => pref_refl r _
        | succ n ih => exact fun hn => pref_trans r (ih (by omega)) (step _ _ rfl)
      have h2 := go (y.val - x.val) (by have := y.isLt; have := Fin.le_def.1 hxy; omega)
      have e : (⟨x.val + (y.val - x.val), by have := y.isLt; have := Fin.le_def.1 hxy; omega⟩ :
          Fin (K + 1)) = y := Fin.ext (by have := Fin.le_def.1 hxy; simp only; omega)
      rwa [e] at h2
    refine fun x y => ⟨fun hr => ?_, key x y⟩
    by_contra hc
    exact hc (pref_antisymm r hr (key y x (not_le.1 hc).le)).le
  · intro h
    refine ⟨0, fun a => (h _ _).2 (Fin.zero_le a), fun l m hlm => ?_⟩
    have : r.1 l m := (h _ _).2 (Fin.le_def.2 (by omega))
    exact ⟨fun _ => this, fun _ => this⟩

/-- With the printed definition the domain has at most one profile, so with at least two
alternatives no direct mechanism on it has range `A`: Proposition 8.6 would be empty. -/
theorem singlePeaked_printed_no_onto {K : ℕ} (hK : 1 ≤ K)
    (f : DirectMechanism I (Fin (K + 1))) :
    f '' {R | ∀ i, IsSinglePeakedPrinted (R i)} ≠ Set.univ := by
  intro h
  obtain ⟨R, hR, h1⟩ := h.ge (Set.mem_univ (0 : Fin (K + 1)))
  obtain ⟨R', hR', h2⟩ := h.ge (Set.mem_univ (Fin.last K))
  have e : R = R' := by
    refine funext fun i => Subtype.ext (funext fun x => funext fun y => propext ?_)
    exact ((singlePeaked_printed_iff _).1 (hR i) x y).trans
      ((singlePeaked_printed_iff _).1 (hR' i) x y).symm
  rw [e, h2] at h1
  have := congrArg Fin.val h1
  simp only [Fin.val_last, Fin.val_zero] at this
  omega

/-- An alternative with others on both sides is never ranked last by a single-peaked
preference. -/
theorem claim_8_3_interior_not_worst {r : LinearPref A} (h : IsSinglePeaked r) {x a y : A}
    (hx : x < a) (hy : a < y) : ¬ ∀ z, r.1 z a := by
  obtain ⟨k, -, h2, h3⟩ := h
  intro hz
  rcases le_total a k with hk | hk
  · exact hx.ne (pref_antisymm r (hz x) (h3 a x hk hx.le))
  · exact hy.ne (pref_antisymm r (h2 a y hk hy.le) (hz y))

/-- **Where the proof of the Gibbard-Satterthwaite theorem fails on the single-peaked domain**
(Section 8.3). With at least two agents and an alternative `a` that has others on both sides, the
profile of Figure 8.1, which makes an agent the dictator for `a`, is not single-peaked. -/
theorem claim_8_3_figure_8_1 {N : ℕ} (hN : 2 ≤ N) (n : Fin N) {a b c x y : A} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hx : x < a) (hy : a < y) (Q : PrefProfile (Fin N) A) :
    profile_8_1 a b c Q n ∉ singlePeakedProfiles (Fin N) A := by
  intro h
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨i, hi⟩ := exists_ne n
  refine claim_8_3_interior_not_worst (h i) hx hy fun z => ?_
  have hin : i.val ≠ n.val := fun e => hi (Fin.ext e)
  by_cases hza : z = a
  · subst hza; exact pref_refl _ _
  · by_cases hzb : z = b <;> by_cases hzc : z = c <;>
      simp_all [profile_8_1, tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd,
        placeThree_other]

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The median voting mechanism and other rules on the single-peaked domain

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 8.6 (p. 150) and Problem
8.6(d) (p. 154).

* `medianOf p`: the median of finitely many positions, a position `p h` with at least half of the
  positions on each side; for an odd number it is given by `le_medianOf_iff`.
* `medianRule`: the median of the agents' best alternatives. `phantomMedian ph`: the median of the
  agents' best alternatives and the fixed positions `ph`, the votes of "phantom" agents. The book
  uses no phantom if the number of agents is odd and one if it is even.
* `claim_8_3_median_range`: the median as a function of one agent's position is that position,
  cut off below and above by two order statistics of the other positions.
* `proposition_8_6_odd`, `proposition_8_6_even`, `proposition_8_6`: with at least two agents these
  rules are dominant strategy incentive-compatible, have range `A` and are not dictatorial.
  `proposition_8_6_one_agent_printed_false`: with one agent every such mechanism is dictatorial.
* `claim_8_3_proposition_8_5_fails`: Proposition 8.5 does not hold on the single-peaked domain.
* `problem_8_d_phantoms`: the same for any number of phantoms (range `A` if there are fewer
  phantoms than agents). `problem_8_d`: a rule that treats two agents differently and is not the
  median rule for any phantoms.
-/

namespace Borgers.VotingInterdependence

variable {I J P A : Type*} [LinearOrder A]

/-- The number of positions at or above `x`. -/
def countAbove [Fintype J] (p : J → A) (x : A) : ℕ := (Finset.univ.filter fun j => x ≤ p j).card

/-- The median of finitely many positions: the position of a median agent (MWG, Definition
21.D.5). It is unique if the number of positions is odd. -/
noncomputable def medianOf [Fintype J] [Nonempty J] (p : J → A) : A :=
  p (MWG.SocialChoice.median_exists p).choose

/-- For an odd number of positions, `x` is at most the median exactly if more than half of the
positions are at or above `x`. -/
theorem le_medianOf_iff [Fintype J] [Nonempty J] (hJ : Odd (Fintype.card J)) (p : J → A) (x : A) :
    x ≤ medianOf p ↔ Fintype.card J < 2 * countAbove p x := by
  obtain ⟨h1, h2⟩ := (MWG.SocialChoice.median_exists p).choose_spec
  change _ ≤ 2 * (Finset.univ.filter fun i => medianOf p ≤ p i).card at h1
  change _ ≤ 2 * (Finset.univ.filter fun i => p i ≤ medianOf p).card at h2
  obtain ⟨q, hq⟩ := hJ
  constructor
  · intro hx
    have h3 : (Finset.univ.filter fun i => medianOf p ≤ p i).card ≤ countAbove p x :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hx.trans hi)
    omega
  · intro h
    by_contra hx
    have hd : Disjoint (Finset.univ.filter fun i => x ≤ p i)
        (Finset.univ.filter fun i => p i ≤ medianOf p) := by
      rw [Finset.disjoint_filter]
      exact fun i _ hi hi' => hx (hi.trans hi')
    have h3 := Finset.card_le_univ ((Finset.univ.filter fun i => x ≤ p i).disjUnion _ hd)
    rw [Finset.card_disjUnion] at h3
    unfold countAbove at h
    omega

/-- The count after one position is changed. -/
theorem countAbove_update [Fintype J] [DecidableEq J] (p : J → A) (j : J) (k x : A) :
    countAbove (Function.update p j k) x =
      ((Finset.univ.erase j).filter fun i => x ≤ p i).card + if x ≤ k then 1 else 0 := by
  unfold countAbove
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The median lies between any position and the median after a change of that position. -/
theorem median_between [Fintype J] [Nonempty J] [DecidableEq J] (hJ : Odd (Fintype.card J))
    (p : J → A) (j : J) (k : A) :
    (p j ≤ medianOf p ∧ medianOf p ≤ medianOf (Function.update p j k)) ∨
      (medianOf (Function.update p j k) ≤ medianOf p ∧ medianOf p ≤ p j) := by
  have key : ∀ x, countAbove p x =
      ((Finset.univ.erase j).filter fun i => x ≤ p i).card + if x ≤ p j then 1 else 0 := by
    intro x
    conv_lhs => rw [← Function.update_eq_self j p]
    exact countAbove_update p j (p j) x
  rcases lt_or_ge (medianOf p) (p j) with h | h
  · refine Or.inr ⟨?_, h.le⟩
    by_contra hc
    -- a point above the median that is counted for `j` and is below the new median
    have h1 : min (p j) (medianOf (Function.update p j k)) ≤ medianOf (Function.update p j k) :=
      min_le_right _ _
    rw [le_medianOf_iff hJ, countAbove_update] at h1
    have h2 : min (p j) (medianOf (Function.update p j k)) ≤ medianOf p := by
      rw [le_medianOf_iff hJ, key]
      simp only [min_le_left, ↓reduceIte]
      split_ifs at h1 <;> omega
    exact absurd h2 (not_le.2 (lt_min h (not_le.1 hc)))
  · rcases h.lt_or_eq with h | h
    · refine Or.inl ⟨h.le, ?_⟩
      have h1 := (le_medianOf_iff hJ p (medianOf p)).1 le_rfl
      rw [key] at h1
      simp only [not_le.2 h, ↓reduceIte] at h1
      rw [le_medianOf_iff hJ, countAbove_update]
      omega
    · rw [h]
      exact (le_total (medianOf p) _).imp (fun h' => ⟨le_rfl, h'⟩) fun h' => ⟨h', le_rfl⟩

/-- **The range of possible medians** (Börgers, p. 150). Let the number `N ≥ 3` of positions be odd.
Given the other positions, let `hi` be the `(N - 1)/2`-th largest and `lo` the `(N + 1)/2`-th
largest of them. Then `lo ≤ hi`, and for every position `k` of agent `j` the median is `k` if
`lo ≤ k ≤ hi`, and otherwise the nearer of `lo` and `hi`. (The book calls the `(N - 1)/2`-th largest
`m₋` and the `(N + 1)/2`-th largest `m₊`, but then uses `m₋` as the smaller number.) -/
theorem claim_8_3_median_range [Fintype J] [Nonempty J] [DecidableEq J]
    (hJ : Odd (Fintype.card J)) (h3 : 3 ≤ Fintype.card J) (p : J → A) (j : J) :
    ∃ lo hi : A, lo ≤ hi ∧
      (∀ x, x ≤ hi ↔
        (Fintype.card J - 1) / 2 ≤ ((Finset.univ.erase j).filter fun i => x ≤ p i).card) ∧
      (∀ x, x ≤ lo ↔
        (Fintype.card J + 1) / 2 ≤ ((Finset.univ.erase j).filter fun i => x ≤ p i).card) ∧
      ∀ k, medianOf (Function.update p j k) = max lo (min hi k) := by
  obtain ⟨q, hq⟩ := hJ
  have hJ : Odd (Fintype.card J) := ⟨q, hq⟩
  let c : A → ℕ := fun x => ((Finset.univ.erase j).filter fun i => x ≤ p i).card
  have hcle : ∀ x, c x ≤ 2 * q := fun x => by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  let u := Finset.univ.inf' Finset.univ_nonempty p
  let v := Finset.univ.sup' Finset.univ_nonempty p
  have hu : ∀ i, u ≤ p i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hv : ∀ i, p i ≤ v := fun i => Finset.le_sup' p (Finset.mem_univ i)
  have hmed : ∀ k x, x ≤ medianOf (Function.update p j k) ↔
      q + 1 ≤ c x + if x ≤ k then 1 else 0 := by
    intro k x
    rw [le_medianOf_iff hJ, countAbove_update, hq]
    change 2 * q + 1 < 2 * (c x + _) ↔ _
    constructor <;> intro h <;> omega
  have hhi : ∀ x, x ≤ medianOf (Function.update p j v) ↔ q ≤ c x := by
    intro x
    rw [hmed]
    by_cases hx : x ≤ v
    · simp only [hx, ↓reduceIte]; omega
    · have h0 : c x = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_)
        exact hx (h.trans (hv i))
      simp only [hx, ↓reduceIte, h0]; omega
  have hlo : ∀ x, x ≤ medianOf (Function.update p j u) ↔ q + 1 ≤ c x := by
    intro x
    rw [hmed]
    by_cases hx : x ≤ u
    · have h0 : c x = 2 * q := by
        change ((Finset.univ.erase j).filter fun i => x ≤ p i).card = _
        rw [Finset.filter_true_of_mem fun i _ => hx.trans (hu i),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
        omega
      simp only [hx, ↓reduceIte, h0]; omega
    · simp only [hx, ↓reduceIte]; omega
  refine ⟨_, _, ?_, fun x => (hhi x).trans ?_, fun x => (hlo x).trans ?_, fun k => ?_⟩
  · exact (hhi _).2 (Nat.le_of_succ_le ((hlo _).1 le_rfl))
  · rw [hq, show (2 * q + 1 - 1) / 2 = q by omega]
  · rw [hq, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
  · refine eq_of_forall_le_iff fun x => ?_
    rw [le_max_iff, le_min_iff, hmed, hhi, hlo]
    by_cases hx : x ≤ k
    · simp only [hx, ↓reduceIte, and_true]; omega
    · simp only [hx, ↓reduceIte, and_false, or_false]; omega

variable [Finite A] [Nonempty A]

/-- **The median voting mechanism** (Börgers, p. 150): the median of the agents' best
alternatives. -/
noncomputable def medianRule [Fintype I] [Nonempty I] : DirectMechanism I A := fun R =>
  medianOf fun i => bestOf (R i)

/-- The median of the agents' best alternatives and the fixed positions `ph` of additional
"phantom" agents (Börgers, p. 150, with one phantom; Problem 8.6(d)). -/
noncomputable def phantomMedian [Fintype I] [Nonempty I] [Fintype P] (ph : P → A) :
    DirectMechanism I A := fun R => medianOf (Sum.elim (fun i => bestOf (R i)) ph)

omit [Finite A] [Nonempty A] in
theorem countAbove_elim [Fintype I] [Fintype P] (p : I → A) (ph : P → A) (x : A) :
    countAbove (Sum.elim p ph) x = countAbove p x + countAbove ph x := by
  unfold countAbove
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
  rfl

theorem le_phantomMedian_iff [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (R : PrefProfile I A) (x : A) :
    x ≤ phantomMedian ph R ↔ Fintype.card I + Fintype.card P <
      2 * (countAbove (fun i => bestOf (R i)) x + countAbove ph x) := by
  rw [phantomMedian, le_medianOf_iff (by rwa [Fintype.card_sum]), Fintype.card_sum,
    countAbove_elim]

/-- For an odd number of agents the median voting mechanism is the rule without phantoms. -/
theorem medianRule_eq_phantomMedian [Fintype I] [Nonempty I] (hodd : Odd (Fintype.card I)) :
    medianRule (I := I) (A := A) = phantomMedian (P := Empty) Empty.elim := by
  funext R
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_phantomMedian_iff _ (by simpa using hodd), medianRule, le_medianOf_iff hodd]
  simp [countAbove]

/-- **Median rules are dominant strategy incentive-compatible** on the single-peaked domain, with
any phantoms that make the total number of votes odd (Börgers, p. 150). -/
theorem phantomMedian_dsic [Fintype I] [Nonempty I] [DecidableEq I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian ph) := by
  classical
  intro i R hR r' _
  have h := median_between (by rwa [Fintype.card_sum]) (Sum.elim (fun i => bestOf (R i)) ph)
    (Sum.inl i) (bestOf r')
  have e : (fun j => bestOf (Function.update R i r' j)) =
      Function.update (fun j => bestOf (R j)) i (bestOf r') := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [Sum.update_elim_inl, ← e] at h
  exact (hR i).at_bestOf.between h

/-- With fewer phantoms than agents every alternative is chosen at some single-peaked profile. -/
theorem phantomMedian_range [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hP : Fintype.card P < Fintype.card I) :
    phantomMedian ph '' singlePeakedProfiles I A = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun _ : I => x
  refine ⟨R, hR, eq_of_forall_le_iff fun y => ?_⟩
  rw [le_phantomMedian_iff ph hodd]
  simp only [hp]
  have h1 : countAbove ph y ≤ Fintype.card P := Finset.card_le_univ _
  by_cases hy : y ≤ x
  · have : countAbove (fun _ : I => x) y = Fintype.card I := by simp [countAbove, hy]
    simp only [this, hy, iff_true]; omega
  · have : countAbove (fun _ : I => x) y = 0 := by simp [countAbove, hy]
    simp only [this, hy, iff_false]; omega

/-- Let agent `i` be at `v` and all others at `u < v`, and then exchange the two positions. With at
least two agents, a median rule that is at least `w` in the first case, `u < w ≤ v`, is at least `w`
in the second. -/
theorem phantomMedian_exchange [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) (i : I) {u w v : A}
    (huw : u < w) (hwv : w ≤ v) {R R' : PrefProfile I A} (hi : bestOf (R i) = v)
    (hj : ∀ j, j ≠ i → bestOf (R j) = u) (hi' : bestOf (R' i) = u)
    (hj' : ∀ j, j ≠ i → bestOf (R' j) = v) (h : w ≤ phantomMedian ph R) :
    w ≤ phantomMedian ph R' := by
  classical
  rw [le_phantomMedian_iff ph hodd] at h ⊢
  have h1 : countAbove (fun j => bestOf (R j)) w = 1 := by
    refine Finset.card_eq_one.2 ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hi, hwv]
    · simp [hj j hji, hji, not_le.2 huw]
  have h2 : countAbove (fun j => bestOf (R' j)) w = Fintype.card I - 1 := by
    have : (Finset.univ.filter fun j => w ≤ bestOf (R' j)) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      by_cases hji : j = i
      · subst hji; simp [hi', not_le.2 huw]
      · simp [hj' j hji, hji, hwv]
    unfold countAbove
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

/-- With at least two agents and two alternatives no median rule is dictatorial. -/
theorem phantomMedian_not_dictatorial [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) [Nontrivial A] :
    ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian (I := I) ph) := by
  classical
  rintro ⟨i, hd⟩
  obtain ⟨u, v, huv⟩ := exists_pair_lt A
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun j : I => if j = i then v else u
  obtain ⟨R', hR', hp'⟩ := exists_singlePeaked_profile fun j : I => if j = i then u else v
  have e : phantomMedian ph R = v := by
    rw [← bestOf_eq (hd R hR), hp i]; simp
  have e' : phantomMedian ph R' = u := by
    rw [← bestOf_eq (hd R' hR'), hp' i]; simp
  have := phantomMedian_exchange (R := R) (R' := R') ph hodd hI i huv le_rfl (by simp [hp])
    (fun j hj => by simp [hp, hj]) (by simp [hp']) (fun j hj => by simp [hp', hj]) e.ge
  rw [e'] at this
  exact absurd this huv.not_ge

/-- **Proposition 8.6**, odd number of agents (Börgers, p. 150). The median voting mechanism is
dominant strategy incentive-compatible on the single-peaked domain, its range is `A`, and with more
than one agent and more than one alternative it is not dictatorial. -/
theorem proposition_8_6_odd [Fintype I] [DecidableEq I] [Nonempty I]
    (hodd : Odd (Fintype.card I)) :
    IsDSICOn (singlePeakedProfiles I A) medianRule ∧
      medianRule '' singlePeakedProfiles I A = Set.univ ∧
      (2 ≤ Fintype.card I → Nontrivial A →
        ¬ IsDictatorialOn (singlePeakedProfiles I A) medianRule) := by
  have h : Odd (Fintype.card I + Fintype.card Empty) := by simpa using hodd
  rw [medianRule_eq_phantomMedian hodd]
  exact ⟨phantomMedian_dsic _ h, phantomMedian_range _ h (by simpa using Fintype.card_pos),
    fun hI _ => phantomMedian_not_dictatorial _ h hI⟩

/-- **Proposition 8.6**, even number of agents (Börgers, p. 150). The median of the agents' best
alternatives and one fixed alternative `a` is dominant strategy incentive-compatible on the
single-peaked domain, its range is `A`, and it is not dictatorial. -/
theorem proposition_8_6_even [Fintype I] [DecidableEq I] [Nonempty I]
    (heven : Even (Fintype.card I)) (a : A) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian fun _ : Unit => a) ∧
      phantomMedian (fun _ : Unit => a) '' singlePeakedProfiles I A = Set.univ ∧
      (Nontrivial A →
        ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian fun _ : Unit => a)) := by
  have h : Odd (Fintype.card I + Fintype.card Unit) := by simpa using heven.add_one
  have hI : 2 ≤ Fintype.card I := by
    have := Fintype.card_pos (α := I)
    obtain ⟨m, hm⟩ := heven
    omega
  exact ⟨phantomMedian_dsic _ h, phantomMedian_range _ h (by rw [Fintype.card_unit]; exact hI),
    fun _ => phantomMedian_not_dictatorial _ h hI⟩

omit [Finite A] [Nonempty A] in
/-- **Proposition 8.6** (Börgers, p. 150). If `A` has at least three elements and there are at least
two agents, there is a dominant strategy incentive-compatible direct mechanism on the domain of
single-peaked preferences that has range `A` and is not dictatorial. -/
theorem proposition_8_6 [Finite I] [DecidableEq I] (hI : 2 ≤ Nat.card I) (hA : 3 ≤ Nat.card A) :
    ∃ f : DirectMechanism I A, IsDSICOn (singlePeakedProfiles I A) f ∧
      f '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) f := by
  have := Fintype.ofFinite I
  have := Nat.finite_of_card_ne_zero (α := A) (by omega)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  rw [Nat.card_eq_fintype_card] at hI
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  rcases Nat.even_or_odd (Fintype.card I) with h | h
  · obtain ⟨h1, h2, h3⟩ := proposition_8_6_even (A := A) h (Classical.arbitrary A)
    exact ⟨_, h1, h2, h3 inferInstance⟩
  · obtain ⟨h1, h2, h3⟩ := proposition_8_6_odd (A := A) h
    exact ⟨_, h1, h2, h3 hI inferInstance⟩

omit [Finite A] [Nonempty A] in
/-- **Proposition 8.5 fails on the single-peaked domain** (Börgers, Section 8.3). With at least two
agents and three alternatives there is a mechanism on this domain that is monotone, set-monotone,
respects unanimity and has range `A`, but is not dictatorial. -/
theorem claim_8_3_proposition_8_5_fails [Finite I] (hI : 2 ≤ Nat.card I)
    (hA : 3 ≤ Nat.card A) :
    ∃ f : DirectMechanism I A, IsMonotoneOn (singlePeakedProfiles I A) f ∧
      IsSetMonotoneOn (singlePeakedProfiles I A) f ∧
      RespectsUnanimityOn (singlePeakedProfiles I A) f ∧
      f '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) f := by
  classical
  obtain ⟨f, h1, h2, h3⟩ := proposition_8_6 (I := I) hI hA
  have hM := problem_8_a_proposition_8_2 (fun _ : I => {r : LinearPref A | IsSinglePeaked r}) h1
  exact ⟨f, hM, problem_8_a_proposition_8_3 _ hM, problem_8_a_proposition_8_4_onto _ hM h2, h2, h3⟩

omit [Finite A] [Nonempty A] in
/-- Proposition 8.6 needs a second agent, which the book does not say: with one agent every dominant
strategy incentive-compatible mechanism with range `A` is dictatorial, also on the single-peaked
domain. -/
theorem proposition_8_6_one_agent_printed_false [Unique I] {f : DirectMechanism I A}
    (hf : IsDSICOn (singlePeakedProfiles I A) f)
    (hr : f '' singlePeakedProfiles I A = Set.univ) :
    IsDictatorialOn (singlePeakedProfiles I A) f := by
  refine ⟨default, fun R hR a => ?_⟩
  obtain ⟨R', hR', rfl⟩ := hr.ge (Set.mem_univ a)
  have e : Function.update R default (R' default) = R' := by
    funext j
    rw [Unique.eq_default j, Function.update_self]
  have := hf default R hR (R' default) (by rwa [e])
  rwa [e] at this

/-- **Problem 8.6(d)** (Börgers, p. 154), generalised median rules. For any phantom votes that make
the total odd, the median rule is dominant strategy incentive-compatible on the single-peaked
domain and, with at least two agents, not dictatorial; with fewer phantoms than agents its range is
`A`. -/
theorem problem_8_d_phantoms [Fintype I] [Nonempty I] [DecidableEq I] [Nontrivial A] [Fintype P]
    (ph : P → A) (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian ph) ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian (I := I) ph) ∧
      (Fintype.card P < Fintype.card I →
        phantomMedian ph '' singlePeakedProfiles I A = Set.univ) :=
  ⟨phantomMedian_dsic ph hodd, phantomMedian_not_dictatorial ph hodd hI,
    phantomMedian_range ph hodd⟩

/-- The rule that picks agent `i`'s best alternative, but nothing to the right of both `α` and
agent `j`'s best alternative. -/
noncomputable def limitedRule (i j : I) (α : A) : DirectMechanism I A := fun R =>
  min (bestOf (R i)) (max α (bestOf (R j)))

/-- **Problem 8.6(d)** (Börgers, p. 154). For any number of agents `≥ 2` and an alternative `α` that
has others on both sides, `limitedRule i j α` is dominant strategy incentive-compatible on the
single-peaked domain, has range `A`, is not dictatorial, and differs from the rules in the proof of
Proposition 8.6, and indeed from the median rule with any phantoms. -/
theorem problem_8_d [Fintype I] [Nonempty I] [DecidableEq I] {i j : I} (hij : i ≠ j) {u α v : A}
    (hu : u < α) (hv : α < v) :
    IsDSICOn (singlePeakedProfiles I A) (limitedRule i j α) ∧
      limitedRule i j α '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) (limitedRule i j α) ∧
      (Odd (Fintype.card I) → ∃ R ∈ singlePeakedProfiles I A,
        limitedRule i j α R ≠ medianRule R) ∧
      ∀ (P : Type) [Fintype P] (ph : P → A), Odd (Fintype.card I + Fintype.card P) →
        ∃ R ∈ singlePeakedProfiles I A, limitedRule i j α R ≠ phantomMedian ph R := by
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun l : I => if l = i then v else u
  obtain ⟨R', hR', hp'⟩ := exists_singlePeaked_profile fun l : I => if l = i then u else v
  have e : limitedRule i j α R = α := by
    simp [limitedRule, hp, hij.symm, hu.le, hv.le]
  have e' : limitedRule i j α R' = u := by
    simp [limitedRule, hp', hij.symm, (hu.trans hv).le]
  have hdiff : ∀ (P : Type) [Fintype P] (ph : P → A), Odd (Fintype.card I + Fintype.card P) →
      ∃ R ∈ singlePeakedProfiles I A, limitedRule i j α R ≠ phantomMedian ph R := by
    intro P _ ph hodd
    by_contra hc
    push Not at hc
    have hI : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    have := phantomMedian_exchange (R := R) (R' := R') ph hodd hI i hu hv.le (by simp [hp])
      (fun j hj => by simp [hp, hj]) (by simp [hp']) (fun j hj => by simp [hp', hj])
      (by rw [← hc R hR, e])
    rw [← hc R' hR', e'] at this
    exact absurd this hu.not_ge
  refine ⟨fun l T hT r' _ => ?_, Set.eq_univ_of_forall fun x => ?_, ?_, fun hodd => ?_, hdiff⟩
  · have hsp := (hT l).at_bestOf
    by_cases hli : l = i
    · subst hli
      simp only [limitedRule, Function.update_self, Function.update_of_ne hij.symm]
      rcases le_total (bestOf (T l)) (max α (bestOf (T j))) with h | h
      · rw [min_eq_left h]; exact hsp.1 _
      · rw [min_eq_right h]; exact hsp.between (Or.inr ⟨min_le_right _ _, h⟩)
    · by_cases hlj : l = j
      · subst hlj
        simp only [limitedRule, Function.update_self, Function.update_of_ne hij]
        refine hsp.between ?_
        rcases le_total (bestOf (T i)) (max α (bestOf (T l))) with h | h
        · rw [min_eq_left h]
          rcases le_max_iff.1 h with h | h
          · rw [min_eq_left (h.trans (le_max_left _ _))]
            exact (le_total (bestOf (T l)) (bestOf (T i))).imp (fun h => ⟨h, le_rfl⟩)
              fun h => ⟨le_rfl, h⟩
          · exact Or.inr ⟨min_le_left _ _, h⟩
        · rw [min_eq_right h]
          rcases le_total α (bestOf (T l)) with h' | h'
          · rw [max_eq_right h']
            exact (le_total (bestOf (T l)) _).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩
          · rw [max_eq_left h'] at h ⊢
            exact Or.inl ⟨h', le_min h (le_max_left _ _)⟩
      · simp only [limitedRule, Function.update_of_ne (Ne.symm hli),
          Function.update_of_ne (Ne.symm hlj)]
        exact pref_refl _ _
  · obtain ⟨T, hT, hq⟩ := exists_singlePeaked_profile fun _ : I => x
    exact ⟨T, hT, by simp [limitedRule, hq]⟩
  · rintro ⟨l, hl⟩
    have h1 := bestOf_eq (hl R hR)
    rw [e, hp l] at h1
    split_ifs at h1
    · exact hv.ne' h1
    · exact hu.ne h1
  · rw [medianRule_eq_phantomMedian hodd]
    exact hdiff Empty Empty.elim (by simpa using hodd)

/-- A concrete case of Proposition 8.6 and Problem 8.6(d): three agents and three alternatives. -/
theorem proposition_8_6_instance :
    IsDSICOn (singlePeakedProfiles (Fin 3) (Fin 3)) medianRule ∧
      ¬ IsDictatorialOn (singlePeakedProfiles (Fin 3) (Fin 3)) medianRule ∧
      IsDSICOn (singlePeakedProfiles (Fin 3) (Fin 3)) (limitedRule 0 1 1) ∧
      ∃ R ∈ singlePeakedProfiles (Fin 3) (Fin 3), limitedRule 0 1 1 R ≠ medianRule R := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  obtain ⟨h1, -, h3⟩ := proposition_8_6_odd (I := Fin 3) (A := Fin 3) hodd
  obtain ⟨g1, -, -, g4, -⟩ := problem_8_d (i := (0 : Fin 3)) (j := 1) (by decide)
    (u := (0 : Fin 3)) (α := 1) (v := 2) (by decide) (by decide)
  exact ⟨h1, h3 (by decide) inferInstance, g1, g4 hodd⟩

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The fixed-price rule for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, p. 151: on the domain of quasi-linear
preferences there are simple rules that are dominant strategy incentive-compatible and not
dictatorial, such as the fixed-price rule for bilateral trade.

An alternative is `none` (no trade) or `some t` (trade at the price `t`). The seller (agent 0) and
the buyer (agent 1) have values `θ 0` and `θ 1` for the good, and utility is linear in money.
-/

namespace Borgers.VotingInterdependence

/-- Utility from no trade or from trade at a price, for the seller (agent 0) and the buyer (agent
1) with value `v`. -/
def tradeUtility (i : Fin 2) (x : Option ℝ) (v : ℝ) : ℝ :=
  x.elim 0 fun t => if i = 0 then t - v else v - t

/-- Trade takes place at the price `p` if both agents want it. -/
noncomputable def fixedPriceRule (p : ℝ) (θ : Fin 2 → ℝ) : Option ℝ :=
  if θ 0 ≤ p ∧ p ≤ θ 1 then some p else none

/-- **The fixed-price rule** (Börgers, p. 151) is dominant strategy incentive-compatible and not
dictatorial: no agent always gets his or her best alternative among those that can occur, `none`
and `some p`. In particular the rule is not dictatorial in the sense of Definition 8.3. -/
theorem claim_8_3_fixed_price (p : ℝ) :
    MWG.MechanismDesign.StrategyProof (Θ := fun _ : Fin 2 => ℝ) tradeUtility (fixedPriceRule p) ∧
      Set.range (fixedPriceRule p) = {none, some p} ∧
      (¬ ∃ i : Fin 2, ∀ θ : Fin 2 → ℝ, ∀ y ∈ Set.range (fixedPriceRule p),
        tradeUtility i y (θ i) ≤ tradeUtility i (fixedPriceRule p θ) (θ i)) ∧
      ¬ MWG.MechanismDesign.Dictatorial (Θ := fun _ : Fin 2 => ℝ) tradeUtility
        (fixedPriceRule p) := by
  have hno : fixedPriceRule p ![p + 1, p + 1] = none := by simp [fixedPriceRule]
  have hno' : fixedPriceRule p ![p - 1, p - 1] = none := by simp [fixedPriceRule]
  have hyes : fixedPriceRule p ![p, p] = some p := by simp [fixedPriceRule]
  have hdict : ¬ ∃ i : Fin 2, ∀ θ : Fin 2 → ℝ, ∀ y ∈ Set.range (fixedPriceRule p),
      tradeUtility i y (θ i) ≤ tradeUtility i (fixedPriceRule p θ) (θ i) := by
    rintro ⟨i, hi⟩
    fin_cases i
    · have := hi ![p - 1, p - 1] (some p) ⟨_, hyes⟩
      rw [hno'] at this
      simp [tradeUtility] at this
      linarith
    · have := hi ![p + 1, p + 1] (some p) ⟨_, hyes⟩
      rw [hno] at this
      simp [tradeUtility] at this
      linarith
  refine ⟨fun i θ v => ?_, ?_, hdict, fun ⟨i, hi⟩ => hdict ⟨i, fun θ y _ => hi θ y⟩⟩
  · fin_cases i <;>
      simp only [fixedPriceRule, tradeUtility, Fin.zero_eta, Fin.mk_one, Function.update_self,
        ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, ↓reduceIte] <;>
      split_ifs with h1 h2 h2 <;> simp only [Option.elim_some, Option.elim_none, le_refl] <;>
      by_contra hc <;> push Not at hc
    · exact h2 ⟨by linarith, h1.2⟩
    · linarith [h2.1]
    · exact h2 ⟨h1.1, by linarith⟩
    · linarith [h2.2]
  · ext x
    constructor
    · rintro ⟨θ, rfl⟩
      unfold fixedPriceRule
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, hno⟩
      · exact ⟨_, hyes⟩

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The compromise problem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (pp. 151-152), the model
of Börgers and Postl.

Two agents choose among `a`, `b`, `c`. Agent 1 has utility 1 from `a`, `θ₁` from the compromise `b`
and 0 from `c`; agent 2 has utility 1 from `c`, `θ₂` from `b` and 0 from `a`. The types are
independent with a common density that is positive on `[0, 1]`.

* `CompromiseTypes` (the density), `CompromiseMechanism` (probabilities `qa, qb, qc` that depend on
  the two reports), `utilityOne`, `utilityTwo` (interim expected utility of a type and a report),
  `IsBIC`.
* `claim_8_4_welfare`, `claim_8_4_efficient`: the sum of utilities is `1 + (θ₁ + θ₂ - 1) qb`; a
  lottery maximises it exactly if `qb = 1` when `θ₁ + θ₂ > 1` and `qb = 0` when `θ₁ + θ₂ < 1`. The
  split of the rest between `a` and `c` does not matter.
* `claim_8_4_first_best`: a mechanism maximises expected welfare exactly if it picks the compromise
  when `θ₁ + θ₂ ≥ 1` and not otherwise, up to probability zero.
* `claim_8_4_public_good`: the equivalence with a public goods model with liquidity constraints.
* `thresholdMechanism_isBIC`: an incentive-compatible mechanism that is not constant.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The distribution of a type in the compromise problem (Börgers, p. 151): a density that is
positive on `[0, 1]`. -/
structure CompromiseTypes where
  /-- The density. -/
  density : ℝ → ℝ
  measurable_density : Measurable density
  density_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < density θ
  integral_density : ∫ θ in Set.Icc (0 : ℝ) 1, density θ = 1

/-- The probability law of a type. -/
noncomputable def CompromiseTypes.law (F : CompromiseTypes) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity fun θ => ENNReal.ofReal (F.density θ)

/-- The uniform distribution. -/
noncomputable def uniformTypes : CompromiseTypes where
  density := fun _ => 1
  measurable_density := measurable_const
  density_pos := fun _ _ => one_pos
  integral_density := by simp

variable (F : CompromiseTypes)

theorem CompromiseTypes.isProbabilityMeasure : IsProbabilityMeasure F.law := by
  refine ⟨?_⟩
  have hint : Integrable F.density (volume.restrict (Set.Icc 0 1)) := by
    by_contra h
    have := F.integral_density
    rw [integral_undef h] at this
    exact zero_ne_one this
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Icc 0 1)] F.density :=
    (ae_restrict_mem measurableSet_Icc).mono fun θ hθ => (F.density_pos θ hθ).le
  rw [CompromiseTypes.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint h0, F.integral_density, ENNReal.ofReal_one]

theorem CompromiseTypes.law_ac_restrict : F.law ≪ volume.restrict (Set.Icc 0 1) :=
  withDensity_absolutelyContinuous _ _

theorem CompromiseTypes.law_ac : F.law ≪ volume :=
  F.law_ac_restrict.trans Measure.restrict_le_self.absolutelyContinuous

/-- Types lie in `[0, 1]`. -/
theorem CompromiseTypes.ae_mem : ∀ᵐ θ ∂F.law, θ ∈ Set.Icc (0 : ℝ) 1 :=
  F.law_ac_restrict.ae_le (ae_restrict_mem measurableSet_Icc)

/-- Sets of types of probability zero are Lebesgue null sets in `[0, 1]`. -/
theorem CompromiseTypes.restrict_ac : volume.restrict (Set.Icc 0 1) ≪ F.law := by
  refine withDensity_absolutelyContinuous'
    (F.measurable_density.ennreal_ofReal).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact (ENNReal.ofReal_pos.2 (F.density_pos θ hθ)).ne'

/-- Single types have probability zero. -/
theorem CompromiseTypes.law_singleton (x : ℝ) : F.law {x} = 0 :=
  F.law_ac Real.volume_singleton

/-- Intervals in `[0, 1]` have positive probability. -/
theorem CompromiseTypes.law_Ioo_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    0 < F.law (Set.Ioo x y) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := F.restrict_ac h
  have hsub : Set.Ioo x y ⊆ Set.Icc 0 1 := fun z hz => ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hsub,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- A direct mechanism of the compromise problem (Börgers, p. 151): for all reports in `[0, 1]`, the
probabilities of the three alternatives. -/
structure CompromiseMechanism where
  /-- The probability of agent 1's favourite. -/
  qa : ℝ → ℝ → ℝ
  /-- The probability of the compromise. -/
  qb : ℝ → ℝ → ℝ
  /-- The probability of agent 2's favourite. -/
  qc : ℝ → ℝ → ℝ
  measurable_qa : Measurable (Function.uncurry qa)
  measurable_qb : Measurable (Function.uncurry qb)
  measurable_qc : Measurable (Function.uncurry qc)
  qa_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qa x y
  qb_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qb x y
  qc_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qc x y
  sum_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, qa x y + qb x y + qc x y = 1

/-- Exchange the roles of the two agents and of their favourites. -/
def CompromiseMechanism.swap (M : CompromiseMechanism) : CompromiseMechanism where
  qa := fun x y => M.qc y x
  qb := fun x y => M.qb y x
  qc := fun x y => M.qa y x
  measurable_qa := M.measurable_qc.comp measurable_swap
  measurable_qb := M.measurable_qb.comp measurable_swap
  measurable_qc := M.measurable_qa.comp measurable_swap
  qa_nonneg := fun x hx y hy => M.qc_nonneg y hy x hx
  qb_nonneg := fun x hx y hy => M.qb_nonneg y hy x hx
  qc_nonneg := fun x hx y hy => M.qa_nonneg y hy x hx
  sum_one := fun x hx y hy => by have := M.sum_one y hy x hx; linarith

/-- The interim expected utility of agent 1 with type `θ` and report `r`, if agent 2 is
truthful. -/
noncomputable def utilityOne (M : CompromiseMechanism) (θ r : ℝ) : ℝ :=
  ∫ s, (M.qa r s + θ * M.qb r s) ∂F.law

/-- The interim expected utility of agent 2 with type `θ` and report `r`, if agent 1 is
truthful. -/
noncomputable def utilityTwo (M : CompromiseMechanism) (θ r : ℝ) : ℝ :=
  ∫ s, (M.qc s r + θ * M.qb s r) ∂F.law

/-- Bayesian incentive compatibility in the compromise problem (Börgers, p. 151). -/
def IsBIC (M : CompromiseMechanism) : Prop :=
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, utilityOne F M θ r ≤ utilityOne F M θ θ) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, utilityTwo F M θ r ≤ utilityTwo F M θ θ

theorem utilityOne_swap (M : CompromiseMechanism) (θ r : ℝ) :
    utilityOne F M.swap θ r = utilityTwo F M θ r := rfl

/-- The first-best probability of the compromise (Börgers, p. 152): 1 if `θ₁ + θ₂ ≥ 1`, otherwise
0. -/
noncomputable def firstBestB (x y : ℝ) : ℝ := if 1 ≤ x + y then 1 else 0

theorem firstBestB_comm (x y : ℝ) : firstBestB x y = firstBestB y x := by
  rw [firstBestB, firstBestB, add_comm]

theorem firstBestB_mem (x y : ℝ) : 0 ≤ firstBestB x y ∧ firstBestB x y ≤ 1 := by
  unfold firstBestB
  split_ifs <;> norm_num

theorem measurable_firstBestB : Measurable (Function.uncurry firstBestB) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    measurable_const measurable_const

/-- **Welfare** (Börgers, p. 152). For probabilities that add up to one, the sum of the two
agents' utilities is `1 + (θ₁ + θ₂ - 1) qb`: 1 from `a` and from `c`, and `θ₁ + θ₂` from the
compromise. -/
theorem claim_8_4_welfare {x y qa qb qc : ℝ} (h : qa + qb + qc = 1) :
    (qa + x * qb) + (qc + y * qb) = 1 + (x + y - 1) * qb := by
  linear_combination h

/-- **Efficiency** (Börgers, p. 152). A lottery maximises the sum of utilities if and only if the
compromise has probability 1 when `θ₁ + θ₂ > 1` and probability 0 when `θ₁ + θ₂ < 1`. -/
theorem claim_8_4_efficient {x y qa qb qc : ℝ} (ha : 0 ≤ qa) (hb : 0 ≤ qb) (hc : 0 ≤ qc)
    (h : qa + qb + qc = 1) :
    (∀ qa' qb' qc' : ℝ, 0 ≤ qa' → 0 ≤ qb' → 0 ≤ qc' → qa' + qb' + qc' = 1 →
      (qa' + x * qb') + (qc' + y * qb') ≤ (qa + x * qb) + (qc + y * qb)) ↔
      (1 < x + y → qb = 1) ∧ (x + y < 1 → qb = 0) := by
  constructor
  · intro hmax
    have h1 := hmax 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    have h2 := hmax 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
    rw [claim_8_4_welfare h] at h1 h2
    constructor <;> intro hxy <;> apply le_antisymm <;> nlinarith
  · rintro ⟨h1, h2⟩ qa' qb' qc' ha' hb' hc' h'
    rw [claim_8_4_welfare h, claim_8_4_welfare h']
    rcases lt_trichotomy (x + y) 1 with hxy | hxy | hxy
    · rw [h2 hxy]; nlinarith
    · simp [hxy]
    · rw [h1 hxy]; nlinarith

/-- **The compromise as a public good** (Börgers, p. 152). Start from the lottery that gives `a` the
probability `α` and `c` the probability `1 - α`. A lottery `(qa, qb, qc)` corresponds to a quantity
`qb` of the public good, produced at cost `qb`, and contributions `t₁ = α - qa` and
`t₂ = 1 - α - qc`. The probabilities are feasible exactly if the contributions pay for the public
good and are at most `α` and `1 - α` (the liquidity constraints), and the utilities are
quasi-linear in the contributions. -/
theorem claim_8_4_public_good (α qa qb qc t₁ t₂ : ℝ) (h₁ : t₁ = α - qa) (h₂ : t₂ = 1 - α - qc) :
    ((0 ≤ qa ∧ 0 ≤ qb ∧ 0 ≤ qc ∧ qa + qb + qc = 1) ↔
      (0 ≤ qb ∧ t₁ + t₂ = qb ∧ t₁ ≤ α ∧ t₂ ≤ 1 - α)) ∧
    (∀ θ, qa + θ * qb = α + (θ * qb - t₁)) ∧ ∀ θ, qc + θ * qb = 1 - α + (θ * qb - t₂) := by
  subst h₁ h₂
  refine ⟨⟨fun h => ⟨h.2.1, ?_, ?_, ?_⟩, fun h => ⟨?_, h.1, ?_, ?_⟩⟩, fun θ => ?_, fun θ => ?_⟩
  all_goals first | linarith [h.1, h.2.2.1, h.2.2.2] | ring

/-- Both types lie in `[0, 1]`. -/
theorem CompromiseTypes.ae_mem_prod :
    ∀ᵐ p ∂F.law.prod F.law, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have := F.isProbabilityMeasure
  exact (Measure.quasiMeasurePreserving_fst.ae F.ae_mem).and
    (Measure.quasiMeasurePreserving_snd.ae F.ae_mem)

/-- A measurable function of the types that is bounded on `[0, 1]²` is integrable. -/
theorem CompromiseTypes.integrable_prod {g : ℝ × ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g (x, y)| ≤ C) :
    Integrable g (F.law.prod F.law) := by
  have := F.isProbabilityMeasure
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem_prod] with p hp
  exact h p.1 hp.1 p.2 hp.2

/-- A measurable function of one type that is bounded on `[0, 1]` is integrable. -/
theorem CompromiseTypes.integrable_law {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C) : Integrable g F.law := by
  have := F.isProbabilityMeasure
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem] with x hx
  exact h x hx

theorem CompromiseMechanism.le_one (M : CompromiseMechanism) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    M.qa x y ≤ 1 ∧ M.qb x y ≤ 1 ∧ M.qc x y ≤ 1 := by
  have h1 := M.qa_nonneg x hx y hy
  have h2 := M.qb_nonneg x hx y hy
  have h3 := M.qc_nonneg x hx y hy
  have h4 := M.sum_one x hx y hy
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem CompromiseMechanism.integrable_qa (M : CompromiseMechanism) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun s => M.qa r s) F.law :=
  F.integrable_law (M.measurable_qa.comp measurable_prodMk_left) 1 fun s hs =>
    abs_le.2 ⟨by linarith [M.qa_nonneg r hr s hs], (M.le_one hr hs).1⟩

theorem CompromiseMechanism.integrable_qb (M : CompromiseMechanism) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun s => M.qb r s) F.law :=
  F.integrable_law (M.measurable_qb.comp measurable_prodMk_left) 1 fun s hs =>
    abs_le.2 ⟨by linarith [M.qb_nonneg r hr s hs], (M.le_one hr hs).2.1⟩

theorem utilityOne_eq (M : CompromiseMechanism) {θ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne F M θ r = θ * (∫ s, M.qb r s ∂F.law) + ∫ s, M.qa r s ∂F.law := by
  unfold utilityOne
  rw [integral_add (M.integrable_qa F hr) ((M.integrable_qb F hr).const_mul θ),
    integral_const_mul, add_comm]

/-- The sum of the agents' expected utilities under truth telling, when `(θ₁, θ₂)` is drawn. -/
noncomputable def expectedWelfare (M : CompromiseMechanism) : ℝ :=
  ∫ θ, utilityOne F M θ θ ∂F.law + ∫ θ, utilityTwo F M θ θ ∂F.law

theorem integrable_welfareOne (M : CompromiseMechanism) :
    Integrable (fun p : ℝ × ℝ => M.qa p.1 p.2 + p.1 * M.qb p.1 p.2) (F.law.prod F.law) := by
  refine F.integrable_prod (M.measurable_qa.add (measurable_fst.mul M.measurable_qb)) 1
    fun x hx y hy => abs_le.2 ⟨?_, ?_⟩
  · have h1 := M.qa_nonneg x hx y hy
    have h2 := mul_nonneg hx.1 (M.qb_nonneg x hx y hy)
    dsimp only; linarith
  · have h1 := M.sum_one x hx y hy
    have h2 := M.qc_nonneg x hx y hy
    have h3 := mul_le_mul_of_nonneg_right hx.2 (M.qb_nonneg x hx y hy)
    dsimp only; linarith

theorem integrable_welfareTwo (M : CompromiseMechanism) :
    Integrable (fun p : ℝ × ℝ => M.qc p.1 p.2 + p.2 * M.qb p.1 p.2) (F.law.prod F.law) := by
  have := F.isProbabilityMeasure
  exact (integrable_welfareOne F M.swap).swap

theorem integral_utilityOne (M : CompromiseMechanism) : ∫ θ, utilityOne F M θ θ ∂F.law =
    ∫ p : ℝ × ℝ, (M.qa p.1 p.2 + p.1 * M.qb p.1 p.2) ∂F.law.prod F.law := by
  have := F.isProbabilityMeasure
  exact (integral_prod _ (integrable_welfareOne F M)).symm

theorem integral_utilityTwo (M : CompromiseMechanism) : ∫ θ, utilityTwo F M θ θ ∂F.law =
    ∫ p : ℝ × ℝ, (M.qc p.1 p.2 + p.2 * M.qb p.1 p.2) ∂F.law.prod F.law := by
  have := F.isProbabilityMeasure
  exact (integral_prod_symm _ (integrable_welfareTwo F M)).symm

/-- Expected welfare is the expected value of `1 + (θ₁ + θ₂ - 1) qb`. -/
theorem expectedWelfare_eq (M : CompromiseMechanism) : expectedWelfare F M =
    ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := by
  rw [expectedWelfare, integral_utilityOne, integral_utilityTwo,
    ← integral_add (integrable_welfareOne F M) (integrable_welfareTwo F M)]
  refine integral_congr_ae ?_
  filter_upwards [F.ae_mem_prod] with p hp
  exact claim_8_4_welfare (M.sum_one _ hp.1 _ hp.2)

/-- The types add up to exactly 1 with probability zero. -/
theorem CompromiseTypes.ae_sum_ne_one : ∀ᵐ p ∂F.law.prod F.law, p.1 + p.2 ≠ 1 := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 1} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have h : F.law.prod F.law {p : ℝ × ℝ | p.1 + p.2 = 1} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    refine measure_mono_null (fun y hy => ?_) (F.law_singleton (1 - x))
    have : x + y = 1 := hy
    exact Set.mem_singleton_iff.2 (by linarith)
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- The first-best value of expected welfare. -/
noncomputable def firstBestWelfare : ℝ :=
  ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * firstBestB p.1 p.2) ∂F.law.prod F.law

theorem firstBest_gap {x y q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ (x + y - 1) * firstBestB x y - (x + y - 1) * q ∧
      (x + y ≠ 1 → (x + y - 1) * firstBestB x y - (x + y - 1) * q = 0 → q = firstBestB x y) := by
  unfold firstBestB
  split_ifs with h
  · refine ⟨by nlinarith, fun hne he => ?_⟩
    have : (x + y - 1) * (1 - q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hne
    · linarith
  · push Not at h
    refine ⟨by nlinarith, fun hne he => ?_⟩
    have : (x + y - 1) * q = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hne
    · exact h'

/-- **The first best** (Börgers, p. 152). No mechanism has a higher expected sum of utilities than
`firstBestWelfare`, and a mechanism attains it if and only if, with probability one, it picks the
compromise with probability 1 when `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise. -/
theorem claim_8_4_first_best (M : CompromiseMechanism) :
    expectedWelfare F M ≤ firstBestWelfare F ∧
      (expectedWelfare F M = firstBestWelfare F ↔
        ∀ᵐ p ∂F.law.prod F.law, M.qb p.1 p.2 = firstBestB p.1 p.2) := by
  have hbound : ∀ q : ℝ → ℝ → ℝ, Measurable (Function.uncurry q) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q x y ∧ q x y ≤ 1) →
      Integrable (fun p : ℝ × ℝ => 1 + (p.1 + p.2 - 1) * q p.1 p.2) (F.law.prod F.law) := by
    intro q hq h
    refine F.integrable_prod (measurable_const.add
      (((measurable_fst.add measurable_snd).sub measurable_const).mul hq)) 2
      fun x hx y hy => abs_le.2 ⟨?_, ?_⟩
    · have := h x hx y hy
      dsimp only; nlinarith [hx.1, hx.2, hy.1, hy.2, mul_nonneg hx.1 this.1, mul_nonneg hy.1 this.1]
    · have := h x hx y hy
      have h1 := mul_le_mul_of_nonneg_right hx.2 this.1
      have h2 := mul_le_mul_of_nonneg_right hy.2 this.1
      dsimp only; nlinarith
  have hM := hbound M.qb M.measurable_qb fun x hx y hy =>
    ⟨M.qb_nonneg x hx y hy, (M.le_one hx hy).2.1⟩
  have hF := hbound firstBestB measurable_firstBestB fun x _ y _ => firstBestB_mem x y
  have hgap : ∀ᵐ p ∂F.law.prod F.law, 0 ≤ (p.1 + p.2 - 1) * firstBestB p.1 p.2 -
      (p.1 + p.2 - 1) * M.qb p.1 p.2 := by
    filter_upwards [F.ae_mem_prod] with p hp
    exact (firstBest_gap (M.qb_nonneg _ hp.1 _ hp.2) (M.le_one hp.1 hp.2).2.1).1
  have hle : ∀ᵐ p ∂F.law.prod F.law, 1 + (p.1 + p.2 - 1) * M.qb p.1 p.2 ≤
      1 + (p.1 + p.2 - 1) * firstBestB p.1 p.2 := hgap.mono fun p hp => by linarith
  rw [expectedWelfare_eq, firstBestWelfare]
  refine ⟨integral_mono_ae hM hF hle, ?_⟩
  rw [integral_eq_iff_of_ae_le hM hF hle]
  constructor
  · intro h
    filter_upwards [h, F.ae_mem_prod, F.ae_sum_ne_one] with p h1 h2 h3
    exact (firstBest_gap (M.qb_nonneg _ h2.1 _ h2.2) (M.le_one h2.1 h2.2).2.1).2 h3 (by linarith)
  · intro h
    filter_upwards [h] with p hp
    rw [hp]

/-- The rule that picks the compromise if both agents have types of at least 1/2, and otherwise `a`
or `c` with equal probability. -/
noncomputable def thresholdMechanism : CompromiseMechanism where
  qa := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 0 else 1 / 2
  qb := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 1 else 0
  qc := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 0 else 1 / 2
  measurable_qa := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  measurable_qb := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  measurable_qc := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  qa_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  qb_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  qc_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  sum_one := fun x _ y _ => by split_ifs <;> norm_num

/-- There are Bayesian incentive-compatible mechanisms that pick the compromise for some types and
not for others, for every distribution of types. -/
theorem thresholdMechanism_isBIC : IsBIC F thresholdMechanism := by
  have := F.isProbabilityMeasure
  have key : ∀ θ r : ℝ, utilityOne F thresholdMechanism θ r ≤
      utilityOne F thresholdMechanism θ θ := by
    intro θ r
    have hi : ∀ r, Integrable (fun s => thresholdMechanism.qa r s + θ * thresholdMechanism.qb r s)
        F.law := fun r => by
      refine Integrable.of_bound (((thresholdMechanism.measurable_qa.comp
        measurable_prodMk_left).add ((thresholdMechanism.measurable_qb.comp
        measurable_prodMk_left).const_mul θ)).aestronglyMeasurable) (1 + |θ|)
        (Filter.Eventually.of_forall fun s => ?_)
      simp only [thresholdMechanism, Real.norm_eq_abs]
      split_ifs
      · simp only [zero_add, mul_one]; linarith [abs_nonneg θ]
      · simp only [mul_zero, add_zero]; rw [abs_of_pos] <;> linarith [abs_nonneg θ]
    refine integral_mono (hi r) (hi θ) fun s => ?_
    simp only [thresholdMechanism]
    by_cases h1 : 1 / 2 ≤ r <;> by_cases h2 : 1 / 2 ≤ θ <;> by_cases h3 : 1 / 2 ≤ s <;>
      simp only [h1, h2, h3, and_true, and_false, ↓reduceIte] <;> linarith
  refine ⟨fun θ _ r _ => key θ r, fun θ _ r _ => ?_⟩
  have e : thresholdMechanism.swap = thresholdMechanism := by
    simp only [CompromiseMechanism.swap, thresholdMechanism, and_comm]
  rw [← utilityOne_swap, ← utilityOne_swap, e]
  exact key θ r

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first best is not incentive-compatible in the compromise problem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (p. 152) and Problem
8.6(e) (p. 154). The book cites Börgers and Postl for the impossibility result and gives no proof.

* `claim_8_4_impossibility`: no Bayesian incentive-compatible mechanism picks the compromise with
  probability 1 when `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise, for any density that is
  positive on `[0, 1]`, and even if the rule is only required up to probability zero.
* `claim_8_4_impossibility_welfare`: every Bayesian incentive-compatible mechanism has an expected
  sum of utilities strictly below the first-best value.
* `problem_8_e`: the special case in which `a` and `c` have equal probability when the compromise is
  not chosen. `problem_8_e_high`, `problem_8_e_low`: every type in `(1/2, 1)` gains by reporting 1
  and every type in `(0, 1/2)` by reporting 0.

**Proof of the impossibility.** By incentive compatibility the utility `U(θ)` of an agent satisfies
`U(1) - U(θ) = ∫ Q` over `[θ, 1]`, where `Q` is the interim probability of the compromise. For the
first best, `Q(r)` is the probability that the other type `s` is at least `1 - r`, so the integral
is the expected value of `min (1 - θ) s`. Moreover `U(1) ≥ 1`, because type 1 is indifferent between
`a` and the compromise and gets the latter for sure by reporting a type close to 1. Adding the two
agents' expected utilities, they need at least `1 + E|θ₁ + θ₂ - 1|`, while the first best generates
only `1 + E max(θ₁ + θ₂ - 1, 0)`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

variable (F : CompromiseTypes)

/-- For a type `s` of the other agent, the length of the set of reports in `[θ, 1]` for which the
first best is the compromise. -/
theorem firstBest_length {θ s : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in Set.Ioc θ 1, firstBestB r s = min (1 - θ) s := by
  have e : (fun r => firstBestB r s) = (Set.Ici (1 - s)).indicator 1 := by
    funext r
    unfold firstBestB
    by_cases h : 1 ≤ r + s
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith))]; simp [h]
    · rw [Set.indicator_of_notMem fun h' => h (by linarith [Set.mem_Ici.1 h'])]; simp [h]
  rw [e, integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici]
  rcases le_or_gt (1 - s) θ with h | h
  · have : Set.Ici (1 - s) ∩ Set.Ioc θ 1 = Set.Ioc θ 1 :=
      Set.inter_eq_right.2 fun r hr => h.trans hr.1.le
    rw [this, Real.volume_real_Ioc_of_le hθ.2, min_eq_left (by linarith)]
  · have : Set.Ici (1 - s) ∩ Set.Ioc θ 1 = Set.Icc (1 - s) 1 := by
      ext r
      exact ⟨fun hr => ⟨hr.1, hr.2.2⟩, fun hr => ⟨hr.1, h.trans_le hr.1, hr.2⟩⟩
    rw [this, Real.volume_real_Icc_of_le (by linarith [hs.1]), min_eq_right (by linarith)]
    ring

/-- The integral over `[θ, 1]` of the first-best interim probability of the compromise. -/
theorem firstBest_interim_integral {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in Set.Ioc θ 1, (∫ s, firstBestB r s ∂F.law) = ∫ s, min (1 - θ) s ∂F.law := by
  have := F.isProbabilityMeasure
  have hint : Integrable (Function.uncurry firstBestB)
      ((volume.restrict (Set.Ioc θ 1)).prod F.law) :=
    Integrable.of_bound measurable_firstBestB.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_le]
        have := firstBestB_mem p.1 p.2
        exact ⟨by simp only [Function.uncurry]; linarith, this.2⟩)
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [F.ae_mem] with s hs
  exact firstBest_length hθ hs

/-- The compromise is picked as in the first best, up to probability zero. -/
def ImplementsFirstBest (M : CompromiseMechanism) : Prop :=
  ∀ᵐ p ∂F.law.prod F.law, M.qb p.1 p.2 = firstBestB p.1 p.2

variable {F}

theorem ImplementsFirstBest.swap {M : CompromiseMechanism} (h : ImplementsFirstBest F M) :
    ImplementsFirstBest F M.swap := by
  have := F.isProbabilityMeasure
  have h1 := (Measure.measurePreserving_swap (μ := F.law) (ν := F.law)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with p hp
  rw [firstBestB_comm]
  exact hp

/-- The envelope formula for agent 1, with the interim probability of the compromise in the first
best. -/
theorem utilityOne_envelope {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne F M 1 1 - utilityOne F M θ θ = ∫ s, min (1 - θ) s ∂F.law := by
  have := F.isProbabilityMeasure
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlin : MWG.MechanismDesign.LinearIC (fun r => ∫ s, M.qb r s ∂F.law)
      (fun r => ∫ s, M.qa r s ∂F.law) 0 1 := fun θ hθ r hr => by
    have := hic θ hθ r hr
    rwa [utilityOne_eq F M hr, utilityOne_eq F M hθ] at this
  obtain ⟨hmono, henv⟩ := MWG.MechanismDesign.linearIC_iff.1 hlin
  have hii : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun r => ∫ s, M.qb r s ∂F.law) volume x y := fun x hx y hy =>
    (hmono.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [utilityOne_eq F M h1, utilityOne_eq F M hθ, henv 1 h1, henv θ hθ, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hii 0 h0 1 h1) (hii 0 h0 θ hθ),
    intervalIntegral.integral_of_le hθ.2, ← firstBest_interim_integral F hθ]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ r ∂F.law, (∫ s, M.qb r s ∂F.law) = ∫ s, firstBestB r s ∂F.law :=
    (Measure.ae_ae_of_ae_prod hfb).mono fun r hr => integral_congr_ae hr
  have hsub : Set.Ioc θ 1 ⊆ Set.Icc 0 1 := fun r hr => ⟨hθ.1.trans hr.1.le, hr.2⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub (F.restrict_ac.ae_le h2)

/-- A type 1 agent gets utility at least 1 in the first best. -/
theorem utilityOne_top {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) : 1 ≤ utilityOne F M 1 1 := by
  have := F.isProbabilityMeasure
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- compare type 1 with type `1 - δ`, where `δ = 1 / (n + 1)`
  have hstep : ∀ n : ℕ, ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law ≤ utilityOne F M 1 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
    have hδ0 : 0 < δ := inv_pos.2 hn
    have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hθ : 1 - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h2 := utilityOne_envelope hic hfb hθ
    -- the utility of type `1 - δ` is at least `(1 - δ)` times that of type 1
    have h3 := hic (1 - δ) hθ 1 h1
    rw [utilityOne_eq F M h1] at h3
    have h4 := utilityOne_eq F M (θ := 1) h1
    have h5 : 0 ≤ ∫ s, M.qa 1 s ∂F.law := integral_nonneg_of_ae
      (F.ae_mem.mono fun s hs => M.qa_nonneg 1 h1 s hs)
    have h6 : ∫ s, min (1 - (1 - δ)) s ∂F.law ≤ δ * utilityOne F M 1 1 := by
      rw [← h2]
      nlinarith
    have h7 : ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law =
        ((n : ℝ) + 1) * ∫ s, min (1 - (1 - δ)) s ∂F.law := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      rw [mul_min_of_nonneg _ _ hn.le, sub_sub_cancel, hδ, mul_inv_cancel₀ hn.ne']
    rw [h7]
    calc ((n : ℝ) + 1) * ∫ s, min (1 - (1 - δ)) s ∂F.law
        ≤ ((n : ℝ) + 1) * (δ * utilityOne F M 1 1) := mul_le_mul_of_nonneg_left h6 hn.le
      _ = utilityOne F M 1 1 := by rw [← mul_assoc, hδ, mul_inv_cancel₀ hn.ne', one_mul]
  have hlim : Filter.Tendsto (fun n : ℕ => ∫ s, min 1 (((n : ℝ) + 1) * s) ∂F.law) Filter.atTop
      (nhds (∫ _, (1 : ℝ) ∂F.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (measurable_const.min (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [F.ae_mem] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) hs.1))]
      exact min_le_left _ _
    · have h0 : ∀ᵐ s ∂F.law, s ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (F.law_singleton 0)
      filter_upwards [F.ae_mem, h0] with s hs hs0
      have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      refine (min_eq_left ?_).symm
      have h2 : 1 / s < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        linarith
      exact ((div_lt_iff₀ hpos).1 h2).le
  rw [integral_const, probReal_univ, one_smul] at hlim
  exact le_of_tendsto' hlim hstep

/-- The utility that incentive compatibility guarantees to agent 1 in the first best. -/
theorem utilityOne_lower {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∫ s, min (1 - θ) s ∂F.law ≤ utilityOne F M θ θ := by
  have h1 := utilityOne_envelope hic hfb hθ
  have h2 := utilityOne_top hic hfb
  linarith

theorem integrable_min : Integrable (fun p : ℝ × ℝ => min (1 - p.1) p.2) (F.law.prod F.law) := by
  refine F.integrable_prod ((measurable_const.sub measurable_fst).min measurable_snd) 1
    fun x hx y hy => ?_
  rw [abs_of_nonneg (le_min (by linarith [hx.2]) hy.1)]
  exact (min_le_right _ _).trans hy.2

/-- The lower bound for the expected utility of agent 1. -/
theorem integral_utilityOne_lower {M : CompromiseMechanism}
    (hic : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne F M θ r ≤ utilityOne F M θ θ)
    (hfb : ImplementsFirstBest F M) :
    1 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law ≤ ∫ θ, utilityOne F M θ θ ∂F.law := by
  have := F.isProbabilityMeasure
  have hi := (integrable_min (F := F)).integral_prod_left
  have e : 1 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law =
      ∫ θ, (1 - ∫ s, min (1 - θ) s ∂F.law) ∂F.law := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_prod _ integrable_min]
  rw [e]
  refine integral_mono_ae ((integrable_const _).sub hi)
    (integrable_welfareOne F M).integral_prod_left ?_
  filter_upwards [F.ae_mem] with θ hθ
  exact utilityOne_lower hic hfb hθ

/-- **The impossibility result of Börgers and Postl** (Börgers, p. 152). For every density that is
positive on `[0, 1]`, no Bayesian incentive-compatible mechanism implements the first best: none
picks the compromise with probability 1 if `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise, not even
up to a set of type pairs of probability zero. -/
theorem claim_8_4_impossibility (F : CompromiseTypes) (M : CompromiseMechanism)
    (hic : IsBIC F M) : ¬ ImplementsFirstBest F M := by
  intro hfb
  have := F.isProbabilityMeasure
  -- the expected utilities the two agents must get
  have h1 := integral_utilityOne_lower hic.1 hfb
  have h2 := integral_utilityOne_lower (M := M.swap) hic.2 hfb.swap
  -- the expected utility there is
  have h3 : ∫ θ, utilityOne F M θ θ ∂F.law + ∫ θ, utilityOne F M.swap θ θ ∂F.law =
      ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := expectedWelfare_eq F M
  have hs : ∫ p : ℝ × ℝ, min (1 - p.2) p.1 ∂F.law.prod F.law =
      ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law :=
    integral_prod_swap fun p : ℝ × ℝ => min (1 - p.1) p.2
  have hsi : Integrable (fun p : ℝ × ℝ => min (1 - p.2) p.1) (F.law.prod F.law) :=
    (integrable_min (F := F)).swap
  have hW : Integrable (fun p : ℝ × ℝ => 1 + (p.1 + p.2 - 1) * M.qb p.1 p.2)
      (F.law.prod F.law) := by
    refine ((integrable_welfareOne F M).add (integrable_welfareTwo F M)).congr ?_
    filter_upwards [F.ae_mem_prod] with p hp
    exact claim_8_4_welfare (M.sum_one _ hp.1 _ hp.2)
  -- the difference is `max (1 - θ₁ - θ₂) 0` and has a nonpositive expected value
  let D : ℝ × ℝ → ℝ := fun p => 2 - min (1 - p.1) p.2 - min (1 - p.2) p.1 -
    (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2)
  have hDi : Integrable D (F.law.prod F.law) :=
    (((integrable_const _).sub integrable_min).sub hsi).sub hW
  have hDint : ∫ p, D p ∂F.law.prod F.law ≤ 0 := by
    have : ∫ p, D p ∂F.law.prod F.law = 2 - ∫ p : ℝ × ℝ, min (1 - p.1) p.2 ∂F.law.prod F.law -
        ∫ p : ℝ × ℝ, min (1 - p.2) p.1 ∂F.law.prod F.law -
        ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := by
      have hc : Integrable (fun _ : ℝ × ℝ => (2 : ℝ)) (F.law.prod F.law) := integrable_const _
      have hm := hc.sub (integrable_min (F := F))
      have e1 := integral_sub (hm.sub hsi) hW
      have e2 := integral_sub hm hsi
      have e3 := integral_sub hc (integrable_min (F := F))
      simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at e1 e2 e3
      rw [← e3, ← e2, ← e1]
    rw [this, hs]
    linarith
  have hDval : ∀ᵐ p ∂F.law.prod F.law, D p = max (1 - p.1 - p.2) 0 := by
    filter_upwards [hfb] with p hp
    simp only [D, hp, firstBestB]
    split_ifs with h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · push Not at h
      rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hD0 : 0 ≤ᵐ[F.law.prod F.law] D := hDval.mono fun p hp => by
    rw [hp]; exact le_max_right _ _
  have hDz := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1
    (le_antisymm hDint (integral_nonneg_of_ae hD0))
  -- so `θ₁ + θ₂ ≥ 1` with probability one, but both types are below 1/2 with positive probability
  have hnull : F.law.prod F.law (Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 (1 / 2)) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 (hDz.and hDval))
    rintro ⟨h4, h5⟩
    have h6 := le_max_left (1 - p.1 - p.2) 0
    rw [← h5, h4] at h6
    have h7 := hp.1.2
    have h8 := hp.2.2
    simp only [Pi.zero_apply] at h6
    linarith
  rw [Measure.prod_prod] at hnull
  have hpos := F.law_Ioo_pos (x := 0) (y := 1 / 2) le_rfl (by norm_num) (by norm_num)
  exact (mul_eq_zero.1 hnull).elim hpos.ne' hpos.ne'

/-- **The impossibility result in terms of welfare** (Börgers, p. 152). The expected sum of the
utilities of any Bayesian incentive-compatible mechanism is strictly below the first-best value. -/
theorem claim_8_4_impossibility_welfare (F : CompromiseTypes) (M : CompromiseMechanism)
    (hic : IsBIC F M) : expectedWelfare F M < firstBestWelfare F := by
  obtain ⟨h1, h2⟩ := claim_8_4_first_best F M
  exact lt_of_le_of_ne h1 fun h => claim_8_4_impossibility F M hic (h2.1 h)

/-- The rule of Problem 8.6(e): the compromise whenever `θ₁ + θ₂ ≥ 1`, and otherwise `a` or `c` with
equal probability. -/
noncomputable def equalSplitMechanism : CompromiseMechanism where
  qa := fun x y => (1 - firstBestB x y) / 2
  qb := firstBestB
  qc := fun x y => (1 - firstBestB x y) / 2
  measurable_qa := by
    have h : Measurable fun p : ℝ × ℝ => (1 - Function.uncurry firstBestB p) / 2 :=
      (measurable_const.sub measurable_firstBestB).div_const 2
    exact h
  measurable_qb := measurable_firstBestB
  measurable_qc := by
    have h : Measurable fun p : ℝ × ℝ => (1 - Function.uncurry firstBestB p) / 2 :=
      (measurable_const.sub measurable_firstBestB).div_const 2
    exact h
  qa_nonneg := fun x _ y _ => by linarith [(firstBestB_mem x y).2]
  qb_nonneg := fun x _ y _ => (firstBestB_mem x y).1
  qc_nonneg := fun x _ y _ => by linarith [(firstBestB_mem x y).2]
  sum_one := fun x _ y _ => by ring

/-- In the rule of Problem 8.6(e), the expected utility of type `θ` with report `r` is
`1/2 + (θ - 1/2) G(r)`, where `G(r)` is the probability that the compromise is chosen. -/
theorem equalSplit_utility (F : CompromiseTypes) (θ r : ℝ) :
    utilityOne F equalSplitMechanism θ r =
      1 / 2 + (θ - 1 / 2) * F.law.real {s | 1 ≤ r + s} := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {s : ℝ | 1 ≤ r + s} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have e : ∀ s, equalSplitMechanism.qa r s + θ * equalSplitMechanism.qb r s =
      1 / 2 + (θ - 1 / 2) * ({s | 1 ≤ r + s} : Set ℝ).indicator 1 s := by
    intro s
    simp only [equalSplitMechanism, firstBestB, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply]
    split_ifs <;> ring
  have hi : Integrable (({s | 1 ≤ r + s} : Set ℝ).indicator (1 : ℝ → ℝ)) F.law :=
    (integrable_const (1 : ℝ)).indicator hm
  unfold utilityOne
  simp only [e]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_indicator_one hm]

/-- For a report `r < 1` the compromise is not certain. -/
theorem compromise_prob_lt (F : CompromiseTypes) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    F.law.real {s | 1 ≤ r + s} < 1 := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {s : ℝ | 1 ≤ r + s} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have h1 := probReal_add_probReal_compl (μ := F.law) hm
  have h2 : 0 < F.law.real {s | 1 ≤ r + s}ᶜ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    refine ((F.law_Ioo_pos (x := 0) (y := 1 - r) le_rfl (by linarith) (by linarith)).trans_le
      (measure_mono fun s hs => ?_)).ne'
    have := hs.2
    exact fun h => by have h' : 1 ≤ r + s := h; linarith
  linarith

/-- For a report `r > 0` the compromise has positive probability. -/
theorem compromise_prob_pos (F : CompromiseTypes) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    0 < F.law.real {s | 1 ≤ r + s} := by
  have := F.isProbabilityMeasure
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  refine ((F.law_Ioo_pos (x := 1 - r) (y := 1) (by linarith) (by linarith) le_rfl).trans_le
    (measure_mono fun s hs => ?_)).ne'
  have := hs.1
  change 1 ≤ r + s
  linarith

/-- **Problem 8.6(e)** (Börgers, p. 154), high types. In the rule that picks the compromise when it
is efficient, and `a` or `c` with equal probability otherwise, every type in `(1/2, 1)` gains by
reporting 1. -/
theorem problem_8_e_high (F : CompromiseTypes) {θ : ℝ} (h : 1 / 2 < θ) (h1 : θ < 1) :
    utilityOne F equalSplitMechanism θ θ < utilityOne F equalSplitMechanism θ 1 := by
  have := F.isProbabilityMeasure
  rw [equalSplit_utility, equalSplit_utility]
  have hone : F.law.real {s : ℝ | 1 ≤ 1 + s} = 1 := by
    have : F.law {s : ℝ | 1 ≤ 1 + s} = 1 := by
      refine (measure_congr (Filter.eventuallyEqSet_univ.2 ?_)).trans measure_univ
      exact F.ae_mem.mono fun s hs => by
        linarith [hs.1]
    rw [measureReal_def, this, ENNReal.toReal_one]
  rw [hone]
  have := compromise_prob_lt F (by linarith) h1
  nlinarith

/-- **Problem 8.6(e)** (Börgers, p. 154), low types: every type in `(0, 1/2)` gains by reporting
0. -/
theorem problem_8_e_low (F : CompromiseTypes) {θ : ℝ} (h0 : 0 < θ) (h : θ < 1 / 2) :
    utilityOne F equalSplitMechanism θ θ < utilityOne F equalSplitMechanism θ 0 := by
  rw [equalSplit_utility, equalSplit_utility]
  have hzero : F.law.real {s : ℝ | 1 ≤ 0 + s} = 0 := by
    have : F.law {s : ℝ | 1 ≤ 0 + s} = 0 := by
      have h2 : ∀ᵐ s ∂F.law, s ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (F.law_singleton 1)
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [F.ae_mem, h2] with s hs hs1 hs2
      have : 1 ≤ 0 + s := hs2
      exact hs1 (le_antisymm hs.2 (by linarith))
    rw [measureReal_def, this, ENNReal.toReal_zero]
  rw [hzero]
  have := compromise_prob_pos F h0 (by linarith)
  nlinarith

/-- **Problem 8.6(e)** (Börgers, p. 154). The rule that picks the compromise whenever it is
efficient, and otherwise `a` and `c` with equal probability, is not Bayesian incentive-compatible,
for any density that is positive on `[0, 1]`. -/
theorem problem_8_e (F : CompromiseTypes) : ¬ IsBIC F equalSplitMechanism := fun h =>
  (problem_8_e_high F (θ := 3 / 4) (by norm_num) (by norm_num)).not_ge
    (h.1 (3 / 4) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩)

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An incentive-compatible mechanism that is certain to compromise exactly when it is efficient

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (p. 152).

The book describes the first best as "choice of the compromise with probability 1 if and only if
`θ₁ + θ₂ ≥ 1`". Read literally this only says that the probability is below 1 when
`θ₁ + θ₂ < 1`; the first best also requires that it is 0 there (`claim_8_4_efficient`). The
difference matters. With uniformly distributed types the mechanism `softMechanism`,

`qb = min (θ₁ + θ₂) 1`, `qa = max (1 - θ₁ - θ₂) 0 * (1 + θ₁ - θ₂) / 2`,
`qc = max (1 - θ₁ - θ₂) 0 * (1 + θ₂ - θ₁) / 2`,

is Bayesian incentive-compatible (`softMechanism_isBIC`) and picks the compromise with probability
1 if and only if `θ₁ + θ₂ ≥ 1` (`claim_8_4_impossibility_printed_false`). The correct impossibility
result is `claim_8_4_impossibility`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- A mechanism that compromises with probability `min (θ₁ + θ₂) 1`. -/
noncomputable def softMechanism : CompromiseMechanism where
  qa := fun x y => max (1 - x - y) 0 * (1 + x - y) / 2
  qb := fun x y => min (x + y) 1
  qc := fun x y => max (1 - x - y) 0 * (1 + y - x) / 2
  measurable_qa := by unfold Function.uncurry; fun_prop
  measurable_qb := by unfold Function.uncurry; fun_prop
  measurable_qc := by unfold Function.uncurry; fun_prop
  qa_nonneg := fun x hx y hy =>
    div_nonneg (mul_nonneg (le_max_right _ _) (by linarith [hx.1, hy.2])) zero_le_two
  qb_nonneg := fun x hx y hy => le_min (add_nonneg hx.1 hy.1) zero_le_one
  qc_nonneg := fun x hx y hy =>
    div_nonneg (mul_nonneg (le_max_right _ _) (by linarith [hx.2, hy.1])) zero_le_two
  sum_one := fun x _ y _ => by
    rcases le_total (x + y) 1 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem uniformTypes_law : uniformTypes.law = volume.restrict (Set.Icc 0 1) := by
  simp [CompromiseTypes.law, uniformTypes]

/-- The interim expected utility in `softMechanism` with uniformly distributed types. -/
theorem softMechanism_utility {θ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne uniformTypes softMechanism θ r =
      (1 - r) ^ 2 * (1 + 2 * r) / 6 + θ * (1 - (1 - r) ^ 2 / 2) := by
  let g : ℝ → ℝ := fun s => max (1 - r - s) 0 * (1 + r - s) / 2 + θ * min (r + s) 1
  have hg : Continuous g := by fun_prop
  have h0 : utilityOne uniformTypes softMechanism θ r = ∫ s in (0 : ℝ)..1, g s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, utilityOne,
      uniformTypes_law]
    rfl
  -- below `1 - r` the compromise is uncertain
  have h1 : ∫ s in (0 : ℝ)..(1 - r), g s =
      (1 - r) ^ 2 * (1 + 2 * r) / 6 + θ * (r * (1 - r) + (1 - r) ^ 2 / 2) := by
    have e : ∫ s in (0 : ℝ)..(1 - r), g s =
        ∫ s in (0 : ℝ)..(1 - r), ((1 - r - s) * (1 + r - s) / 2 + θ * (r + s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.2])] at hs
      simp only [g]
      rw [max_eq_left (by linarith [hs.2]), min_eq_left (by linarith [hs.2])]
    have hd : ∀ s ∈ Set.uIcc 0 (1 - r), HasDerivAt
        (fun s => ((1 - r ^ 2) * s - s ^ 2 + s ^ 3 / 3) / 2 + θ * (r * s + s ^ 2 / 2))
        ((1 - r - s) * (1 + r - s) / 2 + θ * (r + s)) s := by
      intro s _
      have d0 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id' s
      have d1 := d0.const_mul (1 - r ^ 2)
      have d2 := hasDerivAt_pow 2 s
      have d3 := (hasDerivAt_pow 3 s).div_const 3
      have d4 := (d0.const_mul r).add ((hasDerivAt_pow 2 s).div_const 2)
      refine ((((d1.sub d2).add d3).div_const 2).add (d4.const_mul θ)).congr_deriv ?_
      norm_num
      ring
    have hc : Continuous fun s : ℝ => (1 - r - s) * (1 + r - s) / 2 + θ * (r + s) := by fun_prop
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  -- above `1 - r` it is certain
  have h2 : ∫ s in (1 - r)..1, g s = θ * r := by
    have e : ∫ s in (1 - r)..1, g s = ∫ _ in (1 - r)..1, θ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.1])] at hs
      simp only [g]
      rw [max_eq_right (by linarith [hs.1]), min_eq_right (by linarith [hs.1])]
      ring
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 - r))
    (hg.intervalIntegrable (1 - r) 1), h1, h2]
  ring

theorem softMechanism_swap : softMechanism.swap = softMechanism := by
  have h : ∀ x y : ℝ, 1 - y - x = 1 - x - y := fun x y => by ring
  simp only [CompromiseMechanism.swap, softMechanism, h, add_comm]

/-- With uniformly distributed types `softMechanism` is Bayesian incentive-compatible: a type `θ`
that reports `r` loses `(θ - r)² (3 - θ - 2 r) / 6`. -/
theorem softMechanism_isBIC : IsBIC uniformTypes softMechanism := by
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne uniformTypes softMechanism θ r ≤ utilityOne uniformTypes softMechanism θ θ := by
    intro θ hθ r hr
    rw [softMechanism_utility hr, softMechanism_utility hθ]
    have h1 : 0 ≤ (θ - r) ^ 2 * (3 - θ - 2 * r) :=
      mul_nonneg (sq_nonneg _) (by linarith [hθ.2, hr.2])
    linear_combination h1 / 6
  refine ⟨key, fun θ hθ r hr => ?_⟩
  rw [← utilityOne_swap, ← utilityOne_swap, softMechanism_swap]
  exact key θ hθ r hr

/-- **The literal reading of the impossibility claim is false** (Börgers, p. 152). With uniformly
distributed types there is a Bayesian incentive-compatible mechanism that picks the compromise with
probability 1 if and only if `θ₁ + θ₂ ≥ 1`. (It is not the first best: if `θ₁ + θ₂ < 1`, it still
compromises with positive probability.) -/
theorem claim_8_4_impossibility_printed_false :
    ∃ (F : CompromiseTypes) (M : CompromiseMechanism), IsBIC F M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, M.qb x y = 1 ↔ 1 ≤ x + y := by
  refine ⟨uniformTypes, softMechanism, softMechanism_isBIC, fun x _ y _ => ?_⟩
  exact min_eq_right_iff

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The example with a two-dimensional signal

Section 9.2 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 156-157). There are
two agents and two alternatives. Agent 1 observes `θ = (θ₁, θ₂)` in `[0, 1]²`, agent 2 has no
information. The utility of agent `i` is `θ i - t i` from the alternative `a` and `1/2 - t i` from
`b`. A direct mechanism is a probability `q θ` of `a` and a payment `t θ` of agent 1.

* `claim_9_2_first_best`: the first best rules maximize the sum of the utilities.
* `claim_9_2_constant_payment`, `claim_9_2_two_reports`, `equation_9_1`, `claim_9_2_impossible`: the
  argument of the book that no first best rule can be made incentive-compatible.
* `claim_9_2_impossible_ae`: a rule that agrees with a first best rule almost surely is not
  incentive-compatible either.
* `claim_9_2_implementable`: a rule is part of an incentive-compatible mechanism if and only if it
  is increasing in `θ₁`, whatever `θ₂` is. `claim_9_2_dimension`: for all but countably many `θ₁`
  such a rule does not depend on `θ₂`, and the utility of agent 1 never does. The two-dimensional
  signal is reduced to its first component.

Only agent 1 has information. Therefore Bayesian, ex post and dominant strategy incentive
compatibility are the same condition here.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The set `[0, 1]²` of signals of agent 1 (Börgers, p. 156). -/
def interdependentSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The utility of agent 1 with the signal `θ` if he reports `θ'` (Börgers, p. 156): `q` is the
probability of the alternative `a` and `t` his payment. -/
noncomputable def interdependentExamplePayoff (q t : ℝ × ℝ → ℝ) (θ θ' : ℝ × ℝ) : ℝ :=
  q θ' * θ.1 + (1 - q θ') * (1 / 2) - t θ'

/-- A decision rule gives a probability for every signal (Börgers, p. 156). -/
def IsInterdependentExampleRule (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, q θ ∈ Set.Icc (0 : ℝ) 1

/-- Incentive compatibility (Börgers, p. 157): for every signal agent 1 finds it in his interest to
report it truthfully. -/
def IsInterdependentExampleIC (q t : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare,
    interdependentExamplePayoff q t θ θ' ≤ interdependentExamplePayoff q t θ θ

/-- A first best rule (Börgers, p. 157): `a` is chosen if `θ₁ + θ₂ > 1`, and `b` if
`θ₁ + θ₂ < 1`. -/
def IsInterdependentExampleFirstBest (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ interdependentSquare, (1 < θ.1 + θ.2 → q θ = 1) ∧ (θ.1 + θ.2 < 1 → q θ = 0)

/-- The sum of the utilities of the two agents (Börgers, p. 157), if `a` is chosen with probability
`p`. Payments are not counted. -/
noncomputable def interdependentExampleWelfare (p : ℝ) (θ : ℝ × ℝ) : ℝ :=
  p * (θ.1 + θ.2) + (1 - p) * (1 / 2 + 1 / 2)

/-- The first best rules are the rules which maximize the sum of the utilities for every signal
(Börgers, p. 157). -/
theorem claim_9_2_first_best {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleRule q) :
    IsInterdependentExampleFirstBest q ↔ ∀ θ ∈ interdependentSquare, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      interdependentExampleWelfare p θ ≤ interdependentExampleWelfare (q θ) θ := by
  unfold interdependentExampleWelfare
  constructor
  · intro h θ hθ p hp
    have h0 := hq θ hθ
    rcases lt_trichotomy 1 (θ.1 + θ.2) with h1 | h1 | h1
    · rw [(h θ hθ).1 h1]
      nlinarith [hp.2]
    · rw [← h1]
      linarith
    · rw [(h θ hθ).2 h1]
      nlinarith [hp.1]
  · intro h θ hθ
    have h0 := hq θ hθ
    constructor
    · intro h1
      have h2 := h θ hθ 1 ⟨zero_le_one, le_rfl⟩
      refine le_antisymm h0.2 ?_
      by_contra h3
      nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 h1)]
    · intro h1
      have h2 := h θ hθ 0 ⟨le_rfl, zero_le_one⟩
      refine le_antisymm ?_ h0.1
      by_contra h3
      nlinarith [mul_pos (not_le.1 h3) (sub_pos.2 h1)]

/-- First step (Börgers, p. 157, and note 1, the taxation principle): in an incentive-compatible
mechanism the payment depends on the report only through the probability of `a`. -/
theorem claim_9_2_constant_payment {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t)
    {θ θ' : ℝ × ℝ} (hθ : θ ∈ interdependentSquare) (hθ' : θ' ∈ interdependentSquare)
    (hq : q θ = q θ') : t θ = t θ' := by
  have h1 := h θ hθ θ' hθ'
  have h2 := h θ' hθ' θ hθ
  unfold interdependentExamplePayoff at h1 h2
  rw [hq] at h1 h2
  linarith

/-- Second step (Börgers, p. 157): for every `θ₁` in `(0, 1)` agent 1 can choose a report `θ₂` for
which a first best rule chooses `b`, and one for which it chooses `a`. -/
theorem claim_9_2_two_reports {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = 0) ∧ ∃ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = 1 := by
  have hx' := Set.Ioo_subset_Icc_self hx
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨0, h0, (hq (x, 0) ⟨hx', h0⟩).2 ?_⟩, ⟨1, h1, (hq (x, 1) ⟨hx', h1⟩).1 ?_⟩⟩
  · change x + 0 < 1
    linarith [hx.2]
  · change 1 < x + 1
    linarith [hx.1]

/-- **Display (9.1)** (Börgers, p. 157): if a first best rule were incentive-compatible, there would
be payments `ta` and `tb` for the two alternatives such that agent 1 is indifferent between the
alternatives for every `θ₁` in `(0, 1)`. -/
theorem equation_9_1 {q t : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q)
    (h : IsInterdependentExampleIC q t) :
    ∃ ta tb : ℝ, (∀ θ ∈ interdependentSquare, q θ = 1 → t θ = ta) ∧
      (∀ θ ∈ interdependentSquare, q θ = 0 → t θ = tb) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, x - ta = 1 / 2 - tb ∧ ta - tb = x - 1 / 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have q1 : q (1, 1) = 1 := (hq (1, 1) ⟨h1, h1⟩).1 (by norm_num)
  have q0 : q (0, 0) = 0 := (hq (0, 0) ⟨h0, h0⟩).2 (by norm_num)
  have ha : ∀ θ ∈ interdependentSquare, q θ = 1 → t θ = t (1, 1) := fun θ hθ hθ1 =>
    claim_9_2_constant_payment h hθ ⟨h1, h1⟩ (hθ1.trans q1.symm)
  have hb : ∀ θ ∈ interdependentSquare, q θ = 0 → t θ = t (0, 0) := fun θ hθ hθ1 =>
    claim_9_2_constant_payment h hθ ⟨h0, h0⟩ (hθ1.trans q0.symm)
  refine ⟨t (1, 1), t (0, 0), ha, hb, fun x hx => ?_⟩
  obtain ⟨⟨y, hy, hqy⟩, ⟨z, hz, hqz⟩⟩ := claim_9_2_two_reports hq hx
  have hx' := Set.Ioo_subset_Icc_self hx
  have e1 := h (x, y) ⟨hx', hy⟩ (x, z) ⟨hx', hz⟩
  have e2 := h (x, z) ⟨hx', hz⟩ (x, y) ⟨hx', hy⟩
  unfold interdependentExamplePayoff at e1 e2
  rw [hqy, hqz, ha _ ⟨hx', hz⟩ hqz, hb _ ⟨hx', hy⟩ hqy] at e1 e2
  constructor <;> linarith

/-- **The first best cannot be implemented** (Börgers, p. 157): no payments make a first best rule
incentive-compatible in the example of Section 9.2. -/
theorem claim_9_2_impossible {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleFirstBest q)
    (t : ℝ × ℝ → ℝ) : ¬ IsInterdependentExampleIC q t := by
  intro h
  obtain ⟨ta, tb, -, -, h1⟩ := equation_9_1 hq h
  have e1 := (h1 (1 / 4) ⟨by norm_num, by norm_num⟩).2
  have e2 := (h1 (3 / 4) ⟨by norm_num, by norm_num⟩).2
  linarith

/-- In an incentive-compatible mechanism the probability of `a` is increasing in `θ₁`, whatever the
second components are. -/
theorem claim_9_2_monotone {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t) :
    ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare, θ.1 < θ'.1 → q θ ≤ q θ' := by
  intro θ hθ θ' hθ' hlt
  have h1 := h θ hθ θ' hθ'
  have h2 := h θ' hθ' θ hθ
  unfold interdependentExamplePayoff at h1 h2
  by_contra h3
  nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 hlt)]

/-- The impossibility does not depend on what the rule does with probability zero: if the
distribution `P` of the signal gives positive probability to open sets that meet the interior of the
square, then a rule which agrees with a first best rule almost surely is not
incentive-compatible (Börgers, p. 157; the support of the distribution is the whole square). -/
theorem claim_9_2_impossible_ae {P : Measure (ℝ × ℝ)}
    (hP : ∀ U : Set (ℝ × ℝ), IsOpen U → (U ∩ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1).Nonempty → 0 < P U)
    {q q' t : ℝ × ℝ → ℝ} (hq' : IsInterdependentExampleFirstBest q') (hqq : q =ᵐ[P] q') :
    ¬ IsInterdependentExampleIC q t := by
  intro h
  have hN : P {θ | ¬ q θ = q' θ} = 0 := hqq
  have key : ∀ U : Set (ℝ × ℝ), IsOpen U → (U ∩ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1).Nonempty →
      ∃ θ ∈ U, q θ = q' θ := by
    intro U hU hne
    by_contra hcon
    have hsub : U ⊆ {θ | ¬ q θ = q' θ} := fun θ hθ he => hcon ⟨θ, hθ, he⟩
    exact absurd (measure_mono_null hsub hN) (hP U hU hne).ne'
  obtain ⟨θ, hθU, hθ⟩ := key (Set.Ioo (1 / 4) (1 / 2) ×ˢ Set.Ioo (3 / 4) 1)
    (isOpen_Ioo.prod isOpen_Ioo) ⟨(3 / 8, 7 / 8), by norm_num, by norm_num⟩
  obtain ⟨θ', hθU', hθ'⟩ := key (Set.Ioo (1 / 2) (3 / 4) ×ˢ Set.Ioo 0 (1 / 4))
    (isOpen_Ioo.prod isOpen_Ioo) ⟨(5 / 8, 1 / 8), by norm_num, by norm_num⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hθU
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hθU'
  have hS : θ ∈ interdependentSquare :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS' : θ' ∈ interdependentSquare :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h1 := claim_9_2_monotone h θ hS θ' hS' (by linarith)
  rw [hθ, hθ', (hq' θ hS).1 (by linarith), (hq' θ' hS').2 (by linarith)] at h1
  linarith

/-- **What incentive compatibility allows in the example** (Börgers, pp. 156-157): a decision rule
is part of an incentive-compatible mechanism if and only if the probability of `a` is increasing in
`θ₁`, for all values of the second component. -/
theorem claim_9_2_implementable {q : ℝ × ℝ → ℝ} (hq : IsInterdependentExampleRule q) :
    (∃ t, IsInterdependentExampleIC q t) ↔
      ∀ θ ∈ interdependentSquare, ∀ θ' ∈ interdependentSquare, θ.1 < θ'.1 → q θ ≤ q θ' := by
  refine ⟨fun ⟨t, h⟩ => claim_9_2_monotone h, fun hm => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the one-dimensional rule for `θ₂ = 0`
  have hmono : Monotone fun x : Set.Icc (0 : ℝ) 1 => q (x.1, 0) := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hm (x.1, 0) ⟨x.2, h0⟩ (y.1, 0) ⟨y.2, h0⟩ hlt
  obtain ⟨T, hT⟩ := (IncentiveCompatibility.claim_5_6_linear_implementable (Θ := Set.Icc (0 : ℝ) 1)
    (f := fun p : ℝ => p) (q := fun x => q (x.1, 0))).2 hmono
  let V : Set.Icc (0 : ℝ) 1 → ℝ := fun x => x.1 * q (x.1, 0) - T x
  have hV : ∀ x y : Set.Icc (0 : ℝ) 1, V y + q (y.1, 0) * (x.1 - y.1) ≤ V x := by
    intro x y
    have := hT x y
    simp only [IncentiveCompatibility.scaledUtility] at this
    simp only [V]
    linarith
  -- the probability for any `θ₂` is a subgradient of the indirect utility
  have key : ∀ (x y : Set.Icc (0 : ℝ) 1) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
      V y + q (y.1, z) * (x.1 - y.1) ≤ V x := by
    intro x y z hz
    have hyz := hq (y.1, z) ⟨y.2, hz⟩
    have hy0 := hq (y.1, 0) ⟨y.2, h0⟩
    by_contra hcon
    rw [not_le] at hcon
    let d := V y + q (y.1, z) * (x.1 - y.1) - V x
    have hd : 0 < d := sub_pos.2 hcon
    rcases lt_trichotomy y.1 x.1 with hlt | heq | hlt
    · let e := min (d / 2) ((x.1 - y.1) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ d / 2 := min_le_left _ _
      have he2 : e ≤ (x.1 - y.1) / 2 := min_le_right _ _
      let w : Set.Icc (0 : ℝ) 1 := ⟨y.1 + e, by linarith [y.2.1], by linarith [x.2.2]⟩
      have hw : w.1 = y.1 + e := rfl
      have e1 := hV x w
      have e2 := hV w y
      have e3 := hm (y.1, z) ⟨y.2, hz⟩ (w.1, 0) ⟨w.2, h0⟩ (by linarith)
      rw [hw] at e1 e2
      rw [hw] at e3
      have e4 : q (y.1, z) * (x.1 - (y.1 + e)) ≤ q (y.1 + e, 0) * (x.1 - (y.1 + e)) :=
        mul_le_mul_of_nonneg_right e3 (by linarith)
      have e5 : d ≤ (q (y.1, z) - q (y.1, 0)) * e := by
        simp only [d]
        linarith
      nlinarith [hyz.2, hy0.1]
    · have := hV x y
      rw [heq, sub_self, mul_zero] at hcon this
      linarith
    · let e := min (d / 2) ((y.1 - x.1) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have he1 : e ≤ d / 2 := min_le_left _ _
      have he2 : e ≤ (y.1 - x.1) / 2 := min_le_right _ _
      let w : Set.Icc (0 : ℝ) 1 := ⟨y.1 - e, by linarith [x.2.1], by linarith [y.2.2]⟩
      have hw : w.1 = y.1 - e := rfl
      have e1 := hV x w
      have e2 := hV w y
      have e3 := hm (w.1, 0) ⟨w.2, h0⟩ (y.1, z) ⟨y.2, hz⟩ (by linarith)
      rw [hw] at e1 e2
      rw [hw] at e3
      have e4 : q (y.1 - e, 0) * (y.1 - e - x.1) ≤ q (y.1, z) * (y.1 - e - x.1) :=
        mul_le_mul_of_nonneg_right e3 (by linarith)
      have e5 : d ≤ (q (y.1, 0) - q (y.1, z)) * e := by
        simp only [d]
        linarith
      nlinarith [hy0.2, hyz.1]
  refine ⟨fun θ => q θ * (θ.1 - 1 / 2) + 1 / 2 - V (Set.projIcc 0 1 zero_le_one θ.1),
    fun θ hθ θ' hθ' => ?_⟩
  have e1 := key ⟨θ.1, hθ.1⟩ ⟨θ'.1, hθ'.1⟩ θ'.2 hθ'.2
  have p1 : Set.projIcc (0 : ℝ) 1 zero_le_one θ.1 = ⟨θ.1, hθ.1⟩ := Set.projIcc_of_mem _ hθ.1
  have p2 : Set.projIcc (0 : ℝ) 1 zero_le_one θ'.1 = ⟨θ'.1, hθ'.1⟩ := Set.projIcc_of_mem _ hθ'.1
  unfold interdependentExamplePayoff
  beta_reduce
  rw [p1, p2]
  simp only [Prod.mk.eta] at e1
  linarith

/-- **Reduction of the signal to one dimension** (Börgers, p. 157: no instrument elicits a component
of the signal which has no implications for the payoff of the agent). In an incentive-compatible
mechanism the utility of agent 1 does not depend on `θ₂`, and the decision does not depend on `θ₂`
except for countably many values of `θ₁`, for which agent 1 is indifferent. -/
theorem claim_9_2_dimension {q t : ℝ × ℝ → ℝ} (h : IsInterdependentExampleIC q t) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
      interdependentExamplePayoff q t (x, y) (x, y) =
        interdependentExamplePayoff q t (x, y') (x, y') ∧
      interdependentExamplePayoff q t (x, y) (x, y') =
        interdependentExamplePayoff q t (x, y) (x, y)) ∧
    ∃ C : Set ℝ, C.Countable ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1 \ C, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ y' ∈ Set.Icc (0 : ℝ) 1, q (x, y) = q (x, y') := by
  have hm := claim_9_2_monotone h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · intro x hx y hy y' hy'
    have h1 := h (x, y) ⟨hx, hy⟩ (x, y') ⟨hx, hy'⟩
    have h2 := h (x, y') ⟨hx, hy'⟩ (x, y) ⟨hx, hy⟩
    unfold interdependentExamplePayoff at h1 h2 ⊢
    constructor <;> linarith
  · have hf : MonotoneOn (fun x => q (x, 0)) (Set.Icc 0 1) := by
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hm (x, 0) ⟨hx, h0⟩ (y, 0) ⟨hy, h0⟩ hlt
    refine ⟨{x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt (fun x => q (x, 0)) (Set.Ioo 0 1) x} ∪
      {0, 1}, (hf.mono Set.Ioo_subset_Icc_self).countable_not_continuousWithinAt.union
        (Set.toFinite _).countable, ?_⟩
    rintro x ⟨hx, hxC⟩
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => hxC (Or.inr (Or.inl e.symm))
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => hxC (Or.inr (Or.inr e))
    have hc : ContinuousAt (fun x => q (x, 0)) x := by
      by_contra hc
      exact hxC (Or.inl ⟨⟨hx0, hx1⟩, fun h' => hc (h'.continuousAt (Ioo_mem_nhds hx0 hx1))⟩)
    have key : ∀ y ∈ Set.Icc (0 : ℝ) 1, q (x, y) = q (x, 0) := by
      intro y hy
      apply le_antisymm
      · refine ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto
          (fun x => q (x, 0)) (nhdsWithin x (Set.Ioi x)) _) ?_
        filter_upwards [Ioo_mem_nhdsGT hx1] with z hz
        exact hm (x, y) ⟨hx, hy⟩ (z, 0) ⟨⟨hx0.le.trans hz.1.le, hz.2.le⟩, h0⟩ hz.1
      · refine le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto
          (fun x => q (x, 0)) (nhdsWithin x (Set.Iio x)) _) ?_
        filter_upwards [Ioo_mem_nhdsLT hx0] with z hz
        exact hm (z, 0) ⟨⟨hz.1.le, hz.2.le.trans hx1.le⟩, h0⟩ (x, y) ⟨hx, hy⟩ hz.2
    exact fun y hy y' hy' => (key y hy).trans (key y' hy').symm

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-best mechanism of the example

Problem 9.6(a) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163): the direct
mechanism which maximizes expected welfare among all incentive-compatible direct mechanisms in the
example of Section 9.2. Welfare is the expected sum of the utilities, not counting payments.

The optimal mechanism is a price for the alternative `a`. For a price `c - 1/2` agent 1 buys `a` if
`θ₁ > c`; he is indifferent if `θ₁ = c`, and then the decision can be the first best one
(`interdependentPriceRule`).

* `problem_9_a`: for every distribution of the signal on the square, also with atoms or dependent
  components, some price rule with `c` in `[0, 1]` maximizes expected welfare among all measurable
  incentive-compatible mechanisms.
* `problem_9_a_independent`: if `θ₁` and `θ₂` are independent and the distribution of `θ₁` has no
  atoms, then `c = 1 - E θ₂` is optimal, and every optimal rule agrees with this one almost surely.
* `problem_9_a_uniform`: for the uniform distribution no payments are needed. Agent 1 chooses his
  preferred alternative, and expected welfare is `9/8`; `problem_9_a_uniform_first_best`: the first
  best gives `7/6`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The gain in the sum of the utilities if `a` is chosen instead of `b`. -/
def interdependentGain (θ : ℝ × ℝ) : ℝ := θ.1 + θ.2 - 1

/-- The rule for the price `c - 1/2` of the alternative `a`: agent 1 gets `a` if `θ₁ > c`, and in
the case of indifference `θ₁ = c` the first best alternative is chosen. -/
noncomputable def interdependentPriceRule (c : ℝ) (θ : ℝ × ℝ) : ℝ :=
  if c < θ.1 then 1 else if θ.1 = c ∧ 1 < θ.1 + θ.2 then 1 else 0

/-- Expected welfare of the rule `q` if the signal has the distribution `P`. -/
noncomputable def interdependentExpectedWelfare (P : Measure (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ, interdependentExampleWelfare (q θ) θ ∂P

theorem interdependentPriceRule_mem (c : ℝ) (θ : ℝ × ℝ) :
    interdependentPriceRule c θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold interdependentPriceRule
  split_ifs <;> constructor <;> norm_num

theorem interdependentPriceRule_measurable (c : ℝ) : Measurable (interdependentPriceRule c) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

/-- The price rule with the price `c - 1/2` for `a` is incentive-compatible. -/
theorem interdependentPriceRule_ic (c : ℝ) :
    IsInterdependentExampleIC (interdependentPriceRule c)
      (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) := by
  intro θ _ θ' _
  have e : ∀ θ' : ℝ × ℝ, interdependentExamplePayoff (interdependentPriceRule c)
      (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) θ θ' =
        interdependentPriceRule c θ' * (θ.1 - c) + 1 / 2 := by
    intro θ'
    unfold interdependentExamplePayoff
    ring
  rw [e, e]
  have h := interdependentPriceRule_mem c θ'
  have h1 : interdependentPriceRule c θ' * (θ.1 - c) ≤
      interdependentPriceRule c θ * (θ.1 - c) := by
    rcases lt_trichotomy c θ.1 with hc | hc | hc
    · have : interdependentPriceRule c θ = 1 := by
        unfold interdependentPriceRule
        simp only [hc, ↓reduceIte]
      rw [this]
      exact mul_le_mul_of_nonneg_right h.2 (by linarith)
    · rw [← hc, sub_self, mul_zero, mul_zero]
    · have : interdependentPriceRule c θ = 0 := by
        unfold interdependentPriceRule
        simp only [hc.asymm, hc.ne, false_and, ↓reduceIte]
      rw [this, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h.1 (by linarith)
  linarith

theorem interdependentGain_abs_le {θ : ℝ × ℝ} (hθ : θ ∈ interdependentSquare) :
    |interdependentGain θ| ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
  unfold interdependentGain
  rw [abs_le]
  constructor <;> linarith

theorem interdependentGain_measurable : Measurable interdependentGain :=
  (measurable_fst.add measurable_snd).sub_const 1

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]

theorem interdependentGain_integrable (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) {q : ℝ × ℝ → ℝ}
    (hqm : Measurable q) (hq : IsInterdependentExampleRule q) :
    Integrable (fun θ => q θ * interdependentGain θ) P := by
  refine Integrable.of_bound (hqm.mul interdependentGain_measurable).aestronglyMeasurable 1 ?_
  filter_upwards [hP] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq θ hθ).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq θ hθ).2).trans (interdependentGain_abs_le hθ)

/-- Expected welfare is one plus the expected gain. -/
theorem interdependentExpectedWelfare_eq (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) {q : ℝ × ℝ → ℝ}
    (hqm : Measurable q) (hq : IsInterdependentExampleRule q) :
    interdependentExpectedWelfare P q = 1 + ∫ θ, q θ * interdependentGain θ ∂P := by
  have e : ∀ θ, interdependentExampleWelfare (q θ) θ = 1 + q θ * interdependentGain θ := by
    intro θ
    unfold interdependentExampleWelfare interdependentGain
    ring
  unfold interdependentExpectedWelfare
  simp only [e]
  rw [integral_add (integrable_const _) (interdependentGain_integrable hP hqm hq)]
  simp

/-- Among the prices there is a best one: the expected gain of the price rules attains its maximum
over `[0, 1]`. -/
theorem interdependentPriceRule_exists_max (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ d ∈ Set.Icc (0 : ℝ) 1,
      ∫ θ, interdependentPriceRule d θ * interdependentGain θ ∂P ≤
        ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P := by
  let G : ℝ → ℝ := fun c => ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P
  have hint : ∀ c, Integrable (fun θ => interdependentPriceRule c θ * interdependentGain θ) P :=
    fun c => interdependentGain_integrable hP (interdependentPriceRule_measurable c)
      fun θ _ => interdependentPriceRule_mem c θ
  have h1 : ∀ c, ∀ θ ∈ interdependentSquare,
      interdependentPriceRule c θ * interdependentGain θ ≤ 1 := fun c θ hθ =>
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (interdependentPriceRule_mem c θ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (interdependentPriceRule_mem c θ).2).trans
        (interdependentGain_abs_le hθ))
  have husc : UpperSemicontinuousOn G (Set.Icc 0 1) := by
    refine UpperSemicontinuous.upperSemicontinuousOn (fun c y hy => ?_) _
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨u, hu, hu'⟩ := Filter.exists_seq_forall_of_frequently hcon
    -- Fatou's lemma for the nonnegative functions `1 - gain`
    let F : ℝ → ℝ × ℝ → ENNReal := fun c θ =>
      ENNReal.ofReal (1 - interdependentPriceRule c θ * interdependentGain θ)
    have hF : ∀ c, ∫⁻ θ, F c θ ∂P = ENNReal.ofReal (1 - G c) := by
      intro c
      have h2 : Integrable (fun θ => 1 - interdependentPriceRule c θ * interdependentGain θ) P :=
        (integrable_const (1 : ℝ)).sub (hint c)
      have h3 := ofReal_integral_eq_lintegral_ofReal h2 (by
        filter_upwards [hP] with θ hθ
        exact sub_nonneg.2 (h1 c θ hθ))
      rw [integral_sub (integrable_const _) (hint c), integral_const, probReal_univ,
        one_smul] at h3
      exact h3.symm
    have hFm : ∀ c, Measurable (F c) := fun c =>
      ENNReal.measurable_ofReal.comp (measurable_const.sub
        ((interdependentPriceRule_measurable c).mul interdependentGain_measurable))
    have hpt : ∀ θ, F c θ ≤ Filter.liminf (fun n => F (u n) θ) Filter.atTop := by
      intro θ
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      have key : ∀ᶠ d in nhds c, interdependentPriceRule d θ * interdependentGain θ ≤
          interdependentPriceRule c θ * interdependentGain θ := by
        rcases lt_trichotomy c θ.1 with hc | hc | hc
        · filter_upwards [gt_mem_nhds hc] with d hd
          unfold interdependentPriceRule
          simp only [hc, hd, ↓reduceIte, le_refl]
        · refine Filter.Eventually.of_forall fun d => ?_
          have hd := interdependentPriceRule_mem d θ
          rcases le_or_gt (interdependentGain θ) 0 with hg | hg
          · have : interdependentPriceRule c θ = 0 := by
              unfold interdependentPriceRule interdependentGain at *
              have h2 : ¬ 1 < θ.1 + θ.2 := by linarith
              simp only [hc, lt_irrefl, h2, and_false, ↓reduceIte]
            rw [this, zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos hd.1 hg
          · have : interdependentPriceRule c θ = 1 := by
              unfold interdependentPriceRule interdependentGain at *
              have h2 : 1 < θ.1 + θ.2 := by linarith
              simp only [hc, lt_irrefl, h2, and_self, ↓reduceIte]
            rw [this]
            exact mul_le_mul_of_nonneg_right hd.2 hg.le
        · filter_upwards [lt_mem_nhds hc] with d hd
          unfold interdependentPriceRule
          simp only [hc.asymm, hd.asymm, hc.ne, hd.ne, false_and, ↓reduceIte, le_refl]
      filter_upwards [hu.eventually key] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (1 - G c) ≤ ENNReal.ofReal (1 - y) := by
      calc ENNReal.ofReal (1 - G c) = ∫⁻ θ, F c θ ∂P := (hF c).symm
        _ ≤ ∫⁻ θ, Filter.liminf (fun n => F (u n) θ) Filter.atTop ∂P := lintegral_mono hpt
        _ ≤ Filter.liminf (fun n => ∫⁻ θ, F (u n) θ ∂P) Filter.atTop :=
          lintegral_liminf_le fun n => hFm (u n)
        _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (1 - y)) Filter.atTop := by
          refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
          rw [hF]
          exact ENNReal.ofReal_le_ofReal (by linarith [not_lt.1 (hu' n)])
        _ = ENNReal.ofReal (1 - y) := Filter.liminf_const _
    have h3 : G c ≤ 1 := by
      calc G c ≤ ∫ _, (1 : ℝ) ∂P := by
            refine integral_mono_ae (hint c) (integrable_const _) ?_
            filter_upwards [hP] with θ hθ
            exact h1 c θ hθ
        _ = 1 := by simp
    have hy' : G c < y := hy
    rcases le_or_gt y 1 with h4 | h4
    · rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
      linarith
    · -- no price rule has a gain above one
      have h5 : G (u 0) ≤ 1 := by
        calc G (u 0) ≤ ∫ _, (1 : ℝ) ∂P := by
              refine integral_mono_ae (hint _) (integrable_const _) ?_
              filter_upwards [hP] with θ hθ
              exact h1 _ θ hθ
          _ = 1 := by simp
      linarith [not_lt.1 (hu' 0)]
  obtain ⟨c, hc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) isCompact_Icc husc
  exact ⟨c, hc, fun d hd => hmax hd⟩

/-- **Problem 9.6(a)** (Börgers, p. 163), for an arbitrary distribution `P` of the signal on the
square. There is a price `c - 1/2` for the alternative `a`, with `c` in `[0, 1]`, such that the
price rule maximizes expected welfare among all measurable decision rules which are part of an
incentive-compatible mechanism. -/
theorem problem_9_a (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      IsInterdependentExampleIC (interdependentPriceRule c)
        (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t → interdependentExpectedWelfare P q ≤
          interdependentExpectedWelfare P (interdependentPriceRule c) := by
  obtain ⟨c, hc, hmax⟩ := interdependentPriceRule_exists_max hP
  refine ⟨c, hc, interdependentPriceRule_ic c, fun q t hqm hq hIC => ?_⟩
  rw [interdependentExpectedWelfare_eq hP hqm hq, interdependentExpectedWelfare_eq hP
    (interdependentPriceRule_measurable c) fun θ _ => interdependentPriceRule_mem c θ]
  refine add_le_add le_rfl ?_
  have hm := claim_9_2_monotone hIC
  -- every upper level set of the rule is dominated by a price rule
  have hlevel : ∀ s : ℝ, 0 ≤ s → ∃ d ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ interdependentSquare,
      {θ | s < q θ}.indicator interdependentGain θ ≤
        interdependentPriceRule d θ * interdependentGain θ := by
    intro s _
    let S : Set ℝ := insert 1 {x | ∃ θ ∈ interdependentSquare, θ.1 = x ∧ s < q θ}
    have hS0 : ∀ x ∈ S, 0 ≤ x := by
      rintro x (rfl | ⟨θ, hθ, rfl, -⟩)
      · exact zero_le_one
      · exact hθ.1.1
    have hSb : BddBelow S := ⟨0, hS0⟩
    refine ⟨sInf S, ⟨le_csInf ⟨1, Set.mem_insert _ _⟩ hS0, csInf_le hSb (Set.mem_insert _ _)⟩,
      fun θ hθ => ?_⟩
    rcases lt_trichotomy (sInf S) θ.1 with hd | hd | hd
    · obtain ⟨x, hx, hxθ⟩ := exists_lt_of_csInf_lt ⟨1, Set.mem_insert _ _⟩ hd
      have h1 : s < q θ := by
        rcases hx with rfl | ⟨θ', hθ', rfl, hs'⟩
        · exact absurd hxθ (not_lt.2 hθ.1.2)
        · exact hs'.trans_le (hm θ' hθ' θ hθ hxθ)
      rw [Set.indicator_of_mem (by exact h1)]
      unfold interdependentPriceRule
      simp only [hd, ↓reduceIte, one_mul, le_refl]
    · by_cases hg : 0 < interdependentGain θ
      · have : interdependentPriceRule (sInf S) θ = 1 := by
          unfold interdependentPriceRule
          unfold interdependentGain at hg
          have h2 : 1 < θ.1 + θ.2 := by linarith
          simp only [hd, lt_irrefl, h2, and_self, ↓reduceIte]
        rw [this, one_mul]
        exact Set.indicator_le_self' (fun _ _ => hg.le) θ
      · have : interdependentPriceRule (sInf S) θ = 0 := by
          unfold interdependentPriceRule
          unfold interdependentGain at hg
          have h2 : ¬ 1 < θ.1 + θ.2 := by linarith
          simp only [hd, lt_irrefl, h2, and_false, ↓reduceIte]
        rw [this, zero_mul]
        by_cases h1 : θ ∈ {θ | s < q θ}
        · rw [Set.indicator_of_mem h1]
          exact not_lt.1 hg
        · rw [Set.indicator_of_notMem h1]
    · have h1 : θ ∉ {θ | s < q θ} := fun h1 =>
        absurd (csInf_le hSb (Set.mem_insert_of_mem _ ⟨θ, hθ, rfl, h1⟩)) (not_le.2 hd)
      rw [Set.indicator_of_notMem h1]
      unfold interdependentPriceRule
      simp only [hd.asymm, hd.ne, false_and, ↓reduceIte, zero_mul, le_refl]
  -- the gain is the integral of the gains of the level sets
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hνp : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let H : ℝ × ℝ → ℝ → ℝ := fun θ s => {θ | s < q θ}.indicator interdependentGain θ
  have hHm : Measurable (Function.uncurry H) := by
    have : Function.uncurry H = {p : (ℝ × ℝ) × ℝ | p.2 < q p.1}.indicator
        (fun p => interdependentGain p.1) := by
      funext p
      simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
    rw [this]
    exact (interdependentGain_measurable.comp measurable_fst).indicator
      (measurableSet_lt measurable_snd (hqm.comp measurable_fst))
  have hHi : Integrable (Function.uncurry H) (P.prod ν) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable 1 ?_
    have : ∀ᵐ p ∂P.prod ν, p.1 ∈ interdependentSquare :=
      Measure.quasiMeasurePreserving_fst.ae hP
    filter_upwards [this] with p hp
    change ‖{θ | p.2 < q θ}.indicator interdependentGain p.1‖ ≤ 1
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact interdependentGain_abs_le hp
  have e1 : ∫ θ, q θ * interdependentGain θ ∂P = ∫ θ, ∫ s, H θ s ∂ν ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hP] with θ hθ
    have hqθ := hq θ hθ
    have e2 : ∀ s, H θ s = (Set.Iio (q θ)).indicator (fun _ => interdependentGain θ) s := by
      intro s
      simp only [H, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio]
    simp only [e2]
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
    congr 1
    have e3 : Set.Iio (q θ) ∩ Set.Ioc 0 1 =ᵐ[volume] Set.Ioc 0 (q θ) := by
      have h1 : Set.Iio (q θ) ∩ Set.Ioc 0 1 = Set.Ioo 0 (q θ) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hqθ.2⟩⟩
      rw [h1]
      exact Ioo_ae_eq_Ioc
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, measure_congr e3,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hqθ.1]
  rw [e1, integral_integral_swap hHi]
  calc ∫ s, ∫ θ, H θ s ∂P ∂ν
      ≤ ∫ _, ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P ∂ν := by
        refine integral_mono_ae hHi.integral_prod_right (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hHi.prod_left_ae] with s hs hsi
        obtain ⟨d, hd, hle⟩ := hlevel s hs.1.le
        refine le_trans (integral_mono_ae hsi (interdependentGain_integrable hP
          (interdependentPriceRule_measurable d) fun θ _ => interdependentPriceRule_mem d θ) ?_)
          (hmax d hd)
        filter_upwards [hP] with θ hθ
        exact hle θ hθ
    _ = ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P := by simp

/-- **Problem 9.6(a)** (Börgers, p. 163) for independent components: `θ₁` has the distribution `P₁`
without atoms and `θ₂` the distribution `P₂` with mean `m`. The optimal mechanism chooses `a` if
`θ₁ > 1 - m`, for the payment `1/2 - m` of agent 1, and every optimal incentive-compatible rule
agrees with this rule almost surely. -/
theorem problem_9_a_independent {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [NullSingletonClass P₁] (h₁ : ∀ᵐ x ∂P₁, x ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : ∀ᵐ y ∂P₂, y ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ y, y ∂P₂ = m) :
    let r : ℝ × ℝ → ℝ := fun θ => if 1 - m < θ.1 then 1 else 0
    IsInterdependentExampleIC r (fun θ => (1 / 2 - m) * r θ) ∧
      interdependentExpectedWelfare (P₁.prod P₂) r = 1 + ∫ x, max 0 (x + m - 1) ∂P₁ ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t →
          interdependentExpectedWelfare (P₁.prod P₂) q ≤
            interdependentExpectedWelfare (P₁.prod P₂) r ∧
          (interdependentExpectedWelfare (P₁.prod P₂) q =
            interdependentExpectedWelfare (P₁.prod P₂) r → q =ᵐ[P₁.prod P₂] r) := by
  intro r
  have hP : ∀ᵐ θ ∂P₁.prod P₂, θ ∈ interdependentSquare := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂] with θ h h'
    exact ⟨h, h'⟩
  have hrm : Measurable r :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      measurable_const
  have hr : IsInterdependentExampleRule r := by
    intro θ _
    simp only [r]
    split_ifs <;> constructor <;> norm_num
  have hrIC : IsInterdependentExampleIC r (fun θ => (1 / 2 - m) * r θ) := by
    intro θ _ θ' _
    unfold interdependentExamplePayoff
    simp only [r]
    split_ifs <;> linarith
  have hint₂ : Integrable (fun y : ℝ => y) P₂ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [h₂] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  -- the gain of a rule which depends on the first component only
  have hgain : ∀ f : ℝ → ℝ, Integrable (fun θ : ℝ × ℝ => f θ.1 * interdependentGain θ)
      (P₁.prod P₂) → ∫ θ, f θ.1 * interdependentGain θ ∂P₁.prod P₂ =
        ∫ x, f x * (x + m - 1) ∂P₁ := by
    intro f hf
    rw [integral_prod _ hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [interdependentGain]
    rw [integral_const_mul]
    congr 1
    have e : ∀ y : ℝ, x + y - 1 = (x - 1) + y := fun y => by ring
    simp only [e]
    rw [integral_add (integrable_const _) hint₂, hm, integral_const, probReal_univ, one_smul]
  have hpos : Integrable (fun x => max 0 (x + m - 1)) P₁ := by
    refine Integrable.of_bound (by fun_prop) (1 + |m|) ?_
    filter_upwards [h₁] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ?_
    linarith [hx.2, le_abs_self m]
  have hrW : interdependentExpectedWelfare (P₁.prod P₂) r = 1 + ∫ x, max 0 (x + m - 1) ∂P₁ := by
    rw [interdependentExpectedWelfare_eq hP hrm hr]
    congr 1
    refine (hgain (fun x => if 1 - m < x then 1 else 0)
      (interdependentGain_integrable hP hrm hr)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    split_ifs with h
    · rw [one_mul, max_eq_right (by linarith)]
    · rw [zero_mul, max_eq_left (by linarith)]
  refine ⟨hrIC, hrW, fun q t hqm hq hIC => ?_⟩
  obtain ⟨C, hC, hCq⟩ := (claim_9_2_dimension hIC).2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hae : q =ᵐ[P₁.prod P₂] fun θ => q (θ.1, 0) := by
    filter_upwards [hP, Measure.quasiMeasurePreserving_fst.ae (hC.ae_notMem P₁)] with θ hθ hθC
    exact hCq θ.1 ⟨hθ.1, hθC⟩ θ.2 hθ.2 0 h0
  have hqm' : Measurable fun x : ℝ => q (x, 0) := hqm.comp (measurable_id.prodMk measurable_const)
  have hqI : Integrable (fun θ : ℝ × ℝ => q (θ.1, 0) * interdependentGain θ) (P₁.prod P₂) :=
    (interdependentGain_integrable hP hqm hq).congr (by
      filter_upwards [hae] with θ hθ
      rw [hθ])
  have hqW : interdependentExpectedWelfare (P₁.prod P₂) q =
      1 + ∫ x, q (x, 0) * (x + m - 1) ∂P₁ := by
    rw [interdependentExpectedWelfare_eq hP hqm hq, ← hgain _ hqI]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with θ hθ
    rw [← hθ]
  have hqb : ∀ᵐ x ∂P₁, 0 ≤ max 0 (x + m - 1) - q (x, 0) * (x + m - 1) := by
    filter_upwards [h₁] with x hx
    have h := hq (x, 0) ⟨hx, h0⟩
    rcases le_total 0 (x + m - 1) with h' | h'
    · rw [max_eq_right h']
      nlinarith [h.2]
    · rw [max_eq_left h']
      nlinarith [h.1]
  have hqI' : Integrable (fun x => q (x, 0) * (x + m - 1)) P₁ := by
    refine Integrable.of_bound (hqm'.mul (by fun_prop)).aestronglyMeasurable (1 + |m|) ?_
    filter_upwards [h₁] with x hx
    have h := hq (x, 0) ⟨hx, h0⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
    have h3 : |x + m - 1| ≤ 1 + |m| := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, le_abs_self m, neg_abs_le m]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans h3
  have hdiff : ∫ x, (max 0 (x + m - 1) - q (x, 0) * (x + m - 1)) ∂P₁ =
      ∫ x, max 0 (x + m - 1) ∂P₁ - ∫ x, q (x, 0) * (x + m - 1) ∂P₁ := integral_sub hpos hqI'
  constructor
  · rw [hqW, hrW]
    have := integral_nonneg_of_ae hqb
    linarith
  · intro heq
    rw [hqW, hrW] at heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hqb (hpos.sub hqI')).1 (by
      rw [hdiff]
      linarith)
    have hx : ∀ᵐ x ∂P₁, q (x, 0) = if 1 - m < x then 1 else 0 := by
      filter_upwards [hz, (Set.countable_singleton (1 - m)).ae_notMem P₁] with x hx hne
      have hne' : x ≠ 1 - m := hne
      have hx' : max 0 (x + m - 1) - q (x, 0) * (x + m - 1) = 0 := hx
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [max_eq_left (by linarith)] at hx'
        simp only [h.asymm, ↓reduceIte]
        have : q (x, 0) * (x + m - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      · rw [max_eq_right (by linarith)] at hx'
        simp only [h, ↓reduceIte]
        have : (1 - q (x, 0)) * (x + m - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
    filter_upwards [hae, Measure.quasiMeasurePreserving_fst.ae hx] with θ h h'
    rw [h]
    exact h'

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def interdependentUnitUniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem interdependentUnitUniform_prob : IsProbabilityMeasure interdependentUnitUniform :=
  ⟨by simp [interdependentUnitUniform]⟩

theorem interdependentUnitUniform_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂interdependentUnitUniform = ∫ x in (0 : ℝ)..1, f x := by
  rw [interdependentUnitUniform, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- **Problem 9.6(a)** (Börgers, p. 163) for the uniform distribution on the square: the optimal
mechanism has no payments, `a` is chosen if `θ₁ > 1/2`, which is the choice agent 1 makes himself.
Expected welfare is `9/8`, and every optimal rule agrees with this one almost surely. -/
theorem problem_9_a_uniform :
    let P := interdependentUnitUniform.prod interdependentUnitUniform
    let r : ℝ × ℝ → ℝ := fun θ => if 1 / 2 < θ.1 then 1 else 0
    IsInterdependentExampleIC r (fun _ => 0) ∧ interdependentExpectedWelfare P r = 9 / 8 ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t → interdependentExpectedWelfare P q ≤ 9 / 8 ∧
          (interdependentExpectedWelfare P q = 9 / 8 → q =ᵐ[P] r) := by
  intro P r
  have := interdependentUnitUniform_prob
  have : NullSingletonClass interdependentUnitUniform := by
    unfold interdependentUnitUniform
    infer_instance
  have hmem : ∀ᵐ x ∂interdependentUnitUniform, x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hmean : ∫ y, y ∂interdependentUnitUniform = 1 / 2 := by
    rw [interdependentUnitUniform_integral, integral_id]
    norm_num
  have key := problem_9_a_independent hmem hmem hmean
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e2 : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
  simp only [e1, e2, zero_mul] at key
  have hval : ∫ x, max 0 (x + 1 / 2 - 1) ∂interdependentUnitUniform = 1 / 8 := by
    rw [interdependentUnitUniform_integral]
    have hc : Continuous fun x : ℝ => max 0 (x + 1 / 2 - 1) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), max 0 (x + 1 / 2 - 1) =
        ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact max_eq_left (by linarith [hx.2])
    have h2 : ∫ x in (1 / 2 : ℝ)..1, max 0 (x + 1 / 2 - 1) =
        ∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [max_eq_right (by linarith [hx.1])]
      ring
    rw [h1, h2, intervalIntegral.integral_zero, intervalIntegral.integral_sub
      intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const]
    norm_num
  obtain ⟨k1, k2, k3⟩ := key
  rw [hval] at k2
  have k2' : interdependentExpectedWelfare P r = 9 / 8 := k2.trans (by norm_num)
  refine ⟨k1, k2', fun q t hqm hq hIC => ?_⟩
  have h := k3 q t hqm hq hIC
  rw [← k2']
  exact h

/-- For the uniform distribution the first best rules have the expected welfare `7/6`, which is more
than the maximum `9/8` for incentive-compatible mechanisms (Börgers, pp. 157 and 163). -/
theorem problem_9_a_uniform_first_best {q : ℝ × ℝ → ℝ}
    (hq : IsInterdependentExampleFirstBest q) :
    interdependentExpectedWelfare (interdependentUnitUniform.prod interdependentUnitUniform) q =
      7 / 6 := by
  have := interdependentUnitUniform_prob
  have hmem : ∀ᵐ x ∂interdependentUnitUniform, x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hP : ∀ᵐ θ ∂interdependentUnitUniform.prod interdependentUnitUniform,
      θ ∈ interdependentSquare := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with θ h h'
    exact ⟨h, h'⟩
  have e : interdependentExpectedWelfare
      (interdependentUnitUniform.prod interdependentUnitUniform) q =
        ∫ θ : ℝ × ℝ, max 1 (θ.1 + θ.2)
          ∂interdependentUnitUniform.prod interdependentUnitUniform := by
    refine integral_congr_ae ?_
    filter_upwards [hP] with θ hθ
    unfold interdependentExampleWelfare
    rcases lt_trichotomy 1 (θ.1 + θ.2) with h | h | h
    · rw [(hq θ hθ).1 h, max_eq_right h.le]
      ring
    · rw [← h, max_self]
      ring
    · rw [(hq θ hθ).2 h, max_eq_left h.le]
      ring
  have hint : Integrable (fun θ : ℝ × ℝ => max 1 (θ.1 + θ.2))
      (interdependentUnitUniform.prod interdependentUnitUniform) := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards [hP] with θ hθ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact max_le (by norm_num) (by linarith)
  rw [e, integral_prod _ hint]
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫ y, max 1 (x + y) ∂interdependentUnitUniform = 1 + x ^ 2 / 2 := by
    intro x hx
    rw [interdependentUnitUniform_integral]
    have hc : Continuous fun y : ℝ => max 1 (x + y) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - x)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ y in (0 : ℝ)..(1 - x), max 1 (x + y) = ∫ _ in (0 : ℝ)..(1 - x), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith [hx.2])] at hy
      exact max_eq_left (by linarith [hy.2])
    have h2 : ∫ y in (1 - x)..1, max 1 (x + y) = ∫ y in (1 - x)..1, (x + y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
      exact max_eq_right (by linarith [hy.1])
    rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_add
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  calc ∫ x, ∫ y, max 1 (x + y) ∂interdependentUnitUniform ∂interdependentUnitUniform
      = ∫ x, (1 + x ^ 2 / 2) ∂interdependentUnitUniform := by
        refine integral_congr_ae ?_
        filter_upwards [hmem] with x hx
        exact hin x hx
    _ = 7 / 6 := by
        rw [interdependentUnitUniform_integral, intervalIntegral.integral_add
          intervalIntegrable_const ((continuous_pow 2).div_const 2 |>.intervalIntegrable _ _),
          intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
        norm_num

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two linear agents with the same allocation

Tools for Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 158-161). The types are the points of the cube `[0, 1]^A`, and an allocation `Q x k` is the
probability of the alternative `k` for the type `x`. An agent with weights `c` has utility
`∑ k, c k * Q y k * x k - T y` if the type is `x` and the report is `y`.

The proof of Proposition 9.1 in the book differentiates the indirect utilities twice. Here it is
replaced by an argument with first derivatives only. Along a coordinate direction an indirect
utility is differentiable at all but countably many points (`interdependent_line_deriv`). If the
same allocation is incentive-compatible for two agents with weights `c` and `s`, a combination of
the two indirect utilities does not depend on one coordinate `b`, and therefore its derivative in
another direction `a` does not depend on this coordinate either (`interdependent_gradient`).
The result is that `Q x a` does not change with `x b`, except for countably many values of `x a`,
whenever `c a * s b ≠ c b * s a` (`interdependent_independence`). No regularity of `Q` is assumed.
-/

namespace Borgers.VotingInterdependence

open Function

/-- The signal space `[0, 1]^K` of one agent (Börgers, p. 158). The components of the signal are
indexed by the alternatives. -/
def interdependentCube (A : Type*) : Set (A → ℝ) := {x | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1}

variable {A : Type*}

theorem interdependentCube_convex : Convex ℝ (interdependentCube A) := by
  intro x hx y hy a b ha hb hab k
  exact convex_Icc (0 : ℝ) 1 (hx k) (hy k) ha hb hab

theorem interdependentCube_update [DecidableEq A] {x : A → ℝ} (hx : x ∈ interdependentCube A)
    (a : A) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : update x a r ∈ interdependentCube A := by
  intro k
  rcases eq_or_ne k a with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]
    exact hx k

/-- If `p s` is a subgradient of `f` at every `s` in `[0, 1]`, then `f` is continuous on `[0, 1]`
and has the derivative `p s` at all but countably many `s`. -/
theorem interdependent_line_deriv {f p : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, f s + p s * (r - s) ≤ f r) :
    ContinuousOn f (Set.Icc 0 1) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt f (p s) s := by
  have hI : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 :=
    fun h => Set.Ioo_subset_Icc_self h
  have hmono : MonotoneOn p (Set.Icc 0 1) := by
    intro s hs r hr hsr
    rcases hsr.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1 := h s hs r hr
    have h2 := h r hr s hs
    by_contra h3
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h3)) (sub_pos.2 hlt)]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |p s| ≤ |p 0| + |p 1| := by
      intro s hs
      have e1 := hmono h0 hs hs.1
      have e2 := hmono hs h1 hs.2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (p 0), abs_nonneg (p 1)]
      · linarith [le_abs_self (p 1), abs_nonneg (p 0)]
    refine (LipschitzOnWith.of_dist_le_mul (K := (|p 0| + |p 1|).toNNReal)
      fun s hs r hr => ?_).continuousOn
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have e1 := h s hs r hr
    have e2 := h r hr s hs
    have e3 : |p s * (r - s)| ≤ (|p 0| + |p 1|) * |s - r| := by
      rw [abs_mul, abs_sub_comm r s]
      exact mul_le_mul_of_nonneg_right (hb s hs) (abs_nonneg _)
    have e4 : |p r * (s - r)| ≤ (|p 0| + |p 1|) * |s - r| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb r hr) (abs_nonneg _)
    rw [abs_le] at e3 e4 ⊢
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  · have hm : MonotoneOn p (Set.Ioo 0 1) := hmono.mono Set.Ioo_subset_Icc_self
    refine ⟨{x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt p (Set.Ioo 0 1) x},
      hm.countable_not_continuousWithinAt, ?_⟩
    rintro s ⟨hs, hsC⟩
    have hc : ContinuousAt p s := by
      by_contra hc
      exact hsC ⟨hs, fun h' => hc (h'.continuousAt (Ioo_mem_nhds hs.1 hs.2))⟩
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h2 := (Metric.continuousAt_iff.1 hc) ε hε
    obtain ⟨δ, hδ, h2⟩ := h2
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, Metric.ball_mem_nhds s hδ] with r hr hrδ
    have e1 := h s (hI hs) r (hI hr)
    have e2 := h r (hI hr) s (hI hs)
    have e3 := (h2 hrδ).le
    rw [Real.dist_eq] at e3
    have e4 : |(p r - p s) * (r - s)| ≤ ε * |r - s| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right e3 (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    rw [abs_le] at e4
    rw [abs_le]
    constructor
    · have : 0 ≤ ε * |r - s| := by positivity
      linarith
    · linarith [e4.2]

variable [Fintype A] [DecidableEq A]

/-- The indirect utility of an agent with weights `c` when the allocation is `Q` and the payment
is `T`. -/
def interdependentIndirect (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) (x : A → ℝ) : ℝ :=
  ∑ k, c k * Q x k * x k - T x

/-- Truthful reports are optimal for every type in the cube for an agent with weights `c`, the
allocation `Q` and the payment `T`. -/
def IsInterdependentTruthful (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) : Prop :=
  ∀ x ∈ interdependentCube A, ∀ y ∈ interdependentCube A,
    ∑ k, c k * Q y k * x k - T y ≤ interdependentIndirect c Q T x

omit [DecidableEq A] in
/-- Truthfulness on the cube is incentive compatibility for linear utility as in Chapter 5. -/
theorem interdependentTruthful_iff (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (T : (A → ℝ) → ℝ) :
    IsInterdependentTruthful c Q T ↔ IncentiveCompatibility.IsIncentiveCompatible
      (IncentiveCompatibility.linearUtility (interdependentCube A))
      (fun y k => c k * Q y k) (fun y => T y) :=
  ⟨fun h x y => h x x.2 y y.2, fun h x hx y hy => h ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- Along the coordinate `a` the number `c a * Q x a` is a subgradient of the indirect utility. -/
theorem interdependent_line_subgradient {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : x ∈ interdependentCube A) (a : A) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      interdependentIndirect c Q T (update x a s) + c a * Q (update x a s) a * (r - s) ≤
        interdependentIndirect c Q T (update x a r) := by
  intro s hs r hr
  have h1 := h _ (interdependentCube_update hx a hr) _ (interdependentCube_update hx a hs)
  have h2 : ∑ k, c k * Q (update x a s) k * update x a r k =
      ∑ k, c k * Q (update x a s) k * update x a s k + c a * Q (update x a s) a * (r - s) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single a (fun k _ hk => by rw [update_of_ne hk, update_of_ne hk, sub_self])
        (fun h => absurd (Finset.mem_univ a) h), update_self, update_self]
    ring
  rw [h2] at h1
  unfold interdependentIndirect at h1 ⊢
  linarith

/-- Two agents with weights `c` and `s` for whom the same allocation `Q` is incentive-compatible. If
`l * c b = m * s b`, then `(l * c a - m * s a) * Q x a` does not change with the coordinate `b` of
`x`, except for countably many values of the coordinate `a`. -/
theorem interdependent_gradient {c s : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T T' : (A → ℝ) → ℝ}
    (hc : IsInterdependentTruthful c Q T) (hs : IsInterdependentTruthful s Q T') {a b : A}
    (hab : a ≠ b) {l m : ℝ} (hlm : l * c b = m * s b) {x : A → ℝ}
    (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      (l * c a - m * s a) * Q (update (update x b β) a σ) a =
        (l * c a - m * s a) * Q (update (update x b β') a σ) a := by
  let V : (A → ℝ) → ℝ := fun z =>
    l * interdependentIndirect c Q T z - m * interdependentIndirect s Q T' z
  have hV : ∀ z ∈ interdependentCube A, ∀ e : A,
      ContinuousOn (fun r => V (update z e r)) (Set.Icc 0 1) ∧ ∃ C : Set ℝ, C.Countable ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt (fun r => V (update z e r))
          ((l * c e - m * s e) * Q (update z e r) e) r := by
    intro z hz e
    obtain ⟨h1, C1, hC1, h2⟩ := interdependent_line_deriv (interdependent_line_subgradient hc hz e)
    obtain ⟨h3, C2, hC2, h4⟩ := interdependent_line_deriv (interdependent_line_subgradient hs hz e)
    refine ⟨(h1.const_mul l).sub (h3.const_mul m), C1 ∪ C2, hC1.union hC2, fun r hr => ?_⟩
    have h5 := ((h2 r ⟨hr.1, fun h => hr.2 (Or.inl h)⟩).const_mul l).sub
      ((h4 r ⟨hr.1, fun h => hr.2 (Or.inr h)⟩).const_mul m)
    have e6 : (l * c e - m * s e) * Q (update z e r) e =
        l * (c e * Q (update z e r) e) - m * (s e * Q (update z e r) e) := by ring
    rw [e6]
    exact h5
  have hconst : ∀ z ∈ interdependentCube A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      V (update z b r) = V (update z b 0) := by
    intro z hz r hr
    obtain ⟨h1, C, hC, h2⟩ := hV z hz b
    have h3 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun r => V (update z b r)) (fun _ => (0 : ℝ)) hr.1 hC
      (h1.mono (Set.Icc_subset_Icc le_rfl hr.2))
      (fun y hy => by
        have := h2 y ⟨⟨hy.1.1, hy.1.2.trans_le hr.2⟩, hy.2⟩
        rwa [hlm, sub_self, zero_mul] at this)
      (intervalIntegrable_const)
    rw [intervalIntegral.integral_zero] at h3
    linarith
  obtain ⟨-, C1, hC1, h1⟩ := hV _ (interdependentCube_update hx b hβ) a
  obtain ⟨-, C2, hC2, h2⟩ := hV _ (interdependentCube_update hx b hβ') a
  refine ⟨C1 ∪ C2, hC1.union hC2, fun σ hσ => ?_⟩
  have h3 := h1 σ ⟨hσ.1, fun h => hσ.2 (Or.inl h)⟩
  have h4 := h2 σ ⟨hσ.1, fun h => hσ.2 (Or.inr h)⟩
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hσ.1.1 hσ.1.2] with r hr
  have hz := interdependentCube_update hx a (Set.Ioo_subset_Icc_self hr)
  rw [update_comm hab.symm, update_comm hab.symm, hconst _ hz β hβ, hconst _ hz β' hβ']

/-- **The engine of Proposition 9.1.** If the same allocation is incentive-compatible for an agent
with weights `c` and for an agent with weights `s`, and `c a * s b ≠ c b * s a`, then the
probability of `a` does not change with the component `b` of the type, except for countably many
values of the component `a`. -/
theorem interdependent_independence {c s : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T T' : (A → ℝ) → ℝ}
    (hc : IsInterdependentTruthful c Q T) (hs : IsInterdependentTruthful s Q T') {a b : A}
    (hcs : c a * s b ≠ c b * s a) {x : A → ℝ}
    (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      Q (update (update x b β) a σ) a = Q (update (update x b β') a σ) a := by
  have hab : a ≠ b := by
    rintro rfl
    exact hcs rfl
  obtain ⟨C, hC, h⟩ := interdependent_gradient hc hs hab (l := s b) (m := c b)
    (mul_comm _ _) hx hβ hβ'
  refine ⟨C, hC, fun σ hσ => mul_left_cancel₀ ?_ (h σ hσ)⟩
  intro h0
  exact hcs (by linarith)

omit [Fintype A] in
/-- If the probability of `a` does not change with the component `b` in the sense of
`interdependent_independence`, then at every type at which it is differentiable its derivative with
respect to the component `b` is zero. -/
theorem interdependent_deriv_zero [Finite A] {Q : (A → ℝ) → A → ℝ} {a b : A} (hab : a ≠ b)
    (h : ∀ x ∈ interdependentCube A, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ β' ∈ Set.Icc (0 : ℝ) 1,
      ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
        Q (update (update x b β) a σ) a = Q (update (update x b β') a σ) a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {L : (A → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun y => Q y a) L (interdependentCube A) x) :
    L (Pi.single b 1) = 0 := by
  have := Fintype.ofFinite A
  by_contra hD
  have hD' : 0 < |L (Pi.single b 1)| := abs_pos.2 hD
  have h1 := (Asymptotics.isLittleO_iff.1 (hasFDerivWithinAt_iff_isLittleO.1 hL))
    (show 0 < |L (Pi.single b 1)| / 4 by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  -- a second value of the component `b`
  obtain ⟨h0, hh0, hhδ, hhI⟩ : ∃ e : ℝ, e ≠ 0 ∧ |e| < δ ∧ x b + e ∈ Set.Icc (0 : ℝ) 1 := by
    have hb := hx b
    have hm : 0 < min (δ / 2) (1 / 2) := by positivity
    have m1 := min_le_left (δ / 2) (1 / 2)
    have m2 := min_le_right (δ / 2) (1 / 2)
    rcases le_total (x b) (1 / 2) with hb' | hb'
    · refine ⟨min (δ / 2) (1 / 2), hm.ne', ?_, ?_, ?_⟩
      · rw [abs_of_pos hm]
        linarith
      · linarith [hb.1]
      · linarith
    · refine ⟨-min (δ / 2) (1 / 2), neg_ne_zero.2 hm.ne', ?_, ?_, ?_⟩
      · rw [abs_neg, abs_of_pos hm]
        linarith
      · linarith
      · linarith [hb.2]
  have hpos : 0 < |h0| := abs_pos.2 hh0
  obtain ⟨C, hC, hE⟩ := h x hx (x b + h0) hhI (x b) (hx b)
  -- a value of the component `a` close to `x a` outside the exceptional set
  obtain ⟨σ, hσI, hσC, hσx⟩ : ∃ σ ∈ Set.Ioo (0 : ℝ) 1, σ ∉ C ∧ |σ - x a| ≤ |h0| := by
    have ha := hx a
    have hlt : max 0 (x a - |h0|) < min 1 (x a + |h0|) := by
      refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [ha.1, ha.2]
    have hnc : ¬ (Set.Ioo (max 0 (x a - |h0|)) (min 1 (x a + |h0|)) ⊆ C) :=
      fun h' => not_le.2 hlt (Cardinal.Real.Ioo_countable_iff.1 (hC.mono h'))
    obtain ⟨σ, hσ, hσC⟩ := Set.not_subset.1 hnc
    refine ⟨σ, ⟨(le_max_left _ _).trans_lt hσ.1, hσ.2.trans_le (min_le_left _ _)⟩, hσC, ?_⟩
    rw [abs_le]
    constructor
    · linarith [(le_max_right 0 (x a - |h0|)).trans_lt hσ.1]
    · linarith [hσ.2.trans_le (min_le_right 1 (x a + |h0|))]
  have hE1 := hE σ ⟨hσI, hσC⟩
  rw [update_eq_self] at hE1
  let y := update (update x b (x b + h0)) a σ
  let z := update x a σ
  have hσ' := Set.Ioo_subset_Icc_self hσI
  have hy : y ∈ interdependentCube A :=
    interdependentCube_update (interdependentCube_update hx b hhI) a hσ'
  have hz : z ∈ interdependentCube A := interdependentCube_update hx a hσ'
  have hyx : ‖y - x‖ ≤ |h0| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [Real.norm_eq_abs, Pi.sub_apply]
    rcases eq_or_ne k a with rfl | hk
    · simpa only [y, update_self] using hσx
    rcases eq_or_ne k b with rfl | hk'
    · simp only [y, update_of_ne hk, update_self, add_sub_cancel_left, le_refl]
    · simp only [y, update_of_ne hk, update_of_ne hk', sub_self, abs_zero, abs_nonneg]
  have hzx : ‖z - x‖ ≤ |h0| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [Real.norm_eq_abs, Pi.sub_apply]
    rcases eq_or_ne k a with rfl | hk
    · simpa only [z, update_self] using hσx
    · simp only [z, update_of_ne hk, sub_self, abs_zero, abs_nonneg]
  have hyz : y - x - (z - x) = h0 • (Pi.single b 1 : A → ℝ) := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k a with rfl | hk
    · simp [y, z, hab]
    rcases eq_or_ne k b with rfl | hk'
    · simp [y, z, hk]
    · simp [y, z, hk, hk']
  have e1 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hyx.trans_lt hhδ, hy⟩
  have e2 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hzx.trans_lt hhδ, hz⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at e1 e2
  have e3 : L (y - x) - L (z - x) = h0 * L (Pi.single b 1) := by
    rw [← map_sub, hyz, map_smul, smul_eq_mul]
  have e4 : |h0 * L (Pi.single b 1)| ≤ |L (Pi.single b 1)| / 4 * (|h0| + |h0|) := by
    have e5 : h0 * L (Pi.single b 1) =
        (Q z a - Q x a - L (z - x)) - (Q y a - Q x a - L (y - x)) := by
      rw [← e3, show Q y a = Q z a from hE1]
      ring
    rw [e5]
    refine (abs_sub _ _).trans ?_
    have e6 := mul_le_mul_of_nonneg_left hyx (show 0 ≤ |L (Pi.single b 1)| / 4 by positivity)
    have e7 := mul_le_mul_of_nonneg_left hzx (show 0 ≤ |L (Pi.single b 1)| / 4 by positivity)
    linarith
  rw [abs_mul] at e4
  nlinarith [mul_pos hpos hD']

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The model with interdependent values

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-159): finitely
many agents `i : I` and alternatives `k : A`. Agent `j` observes the signal `θ j` in `[0, 1]^A`, and
the signals of different agents are independent with distributions `μ j`. The utility of agent `i`
from the alternative `k` is `∑ j, α j k i * θ j k`, where `α j k i` is the book's weight of the
signal of agent `j` in the utility of agent `i` (display (9.2)).

* The definitions: `interdependentValue`, `IsInterdependentRule`, `IsInterdependentTransfer`, the
  interim probabilities `interdependentProb`, the interim utility `interdependentInterim`, Bayesian
  incentive compatibility `IsInterdependentBIC` and `IsInterdependentFirstBest`.
* `interdependentInterim_eq` and `interdependentBIC_iff`: at the interim stage every agent `i` has
  linear utility with the weights `α i k i` of his own signal.
* `interdependentFirstBest_truthful`: a first best rule, without transfers, is incentive-compatible
  for an agent whose utility is social welfare. This is the second half of the proof of
  Proposition 9.1 (p. 161).
* `exists_interdependentFirstBest`: a deterministic measurable first best rule exists.

**Conventions.** Mechanisms are functions on all of `(I → A → ℝ)`; only their values at profiles in
the cube matter. The book does not mention measurability: decision rules are measurable, and
transfers have interim expected values.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*}

/-- **Display (9.2)** (Börgers, p. 158): the utility of agent `i` from the alternative `k`, before
transfers, if the signals are `θ`. The number `α j k i` is the weight of component `k` of the signal
of agent `j`. -/
def interdependentValue [Fintype I] (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ j, α j k i * θ j k

/-- The weight of component `k` of the signal of agent `i` in the social welfare function
(Börgers, p. 160). -/
def interdependentWeight [Fintype I] (α : I → A → I → ℝ) (i : I) (k : A) : ℝ := ∑ j, α i k j

/-- Social welfare, the sum of all utilities, from the alternative `k` (Börgers, p. 158). -/
def interdependentWelfare [Fintype I] (α : I → A → I → ℝ) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ i, interdependentValue α i k θ

theorem interdependentWelfare_eq [Fintype I] (α : I → A → I → ℝ) (k : A) (θ : I → A → ℝ) :
    interdependentWelfare α k θ = ∑ j, interdependentWeight α j k * θ j k := by
  unfold interdependentWelfare interdependentValue interdependentWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- A profile of signals in the cube `[0, 1]^{NK}`. The book prints `[0, 1]^{IK}`, although `I` is
the set of agents. -/
def IsInterdependentProfile (θ : I → A → ℝ) : Prop := ∀ i, θ i ∈ interdependentCube A

theorem interdependentProfile_update [DecidableEq I] {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) (i : I) {y : A → ℝ} (hy : y ∈ interdependentCube A) :
    IsInterdependentProfile (update θ i y) := by
  intro j
  rcases eq_or_ne j i with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]
    exact hθ j

/-- A decision rule (Börgers, p. 158) is a measurable function which assigns a probability
distribution over the alternatives to every profile of signals. -/
structure IsInterdependentRule [Fintype A] (q : (I → A → ℝ) → A → ℝ) : Prop where
  measurable : Measurable q
  nonneg : ∀ θ, IsInterdependentProfile θ → ∀ k, 0 ≤ q θ k
  sum_one : ∀ θ, IsInterdependentProfile θ → ∑ k, q θ k = 1

theorem IsInterdependentRule.le_one [Fintype A] {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) {θ : I → A → ℝ} (hθ : IsInterdependentProfile θ) (k : A) :
    q θ k ≤ 1 :=
  (Finset.single_le_sum (fun l _ => hq.nonneg θ hθ l) (Finset.mem_univ k)).trans_eq
    (hq.sum_one θ hθ)

/-- A decision rule is **first best** (Börgers, p. 158) if for every profile of signals it gives
positive probability only to alternatives that maximize the sum of the utilities. -/
def IsInterdependentFirstBest [Fintype I] (α : I → A → I → ℝ) (q : (I → A → ℝ) → A → ℝ) : Prop :=
  ∀ θ, IsInterdependentProfile θ → ∀ k, 0 < q θ k →
    ∀ l, interdependentWelfare α l θ ≤ interdependentWelfare α k θ

variable [Fintype I] [DecidableEq I]

/-- The interim probability `Q^i_k` (Börgers, p. 159): the probability of the alternative `k` if
agent `i` reports `y` and the others are truthful. -/
noncomputable def interdependentProb (μ : I → Measure (A → ℝ)) (q : (I → A → ℝ) → A → ℝ) (i : I)
    (y : A → ℝ) (k : A) : ℝ := ∫ θ, q (update θ i y) k ∂Measure.pi μ

/-- The transfers have interim expected values `T^i` (Börgers, p. 159), for every report. -/
def IsInterdependentTransfer (μ : I → Measure (A → ℝ)) (t : I → (I → A → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ interdependentCube A, Integrable (fun θ => t i (update θ i y)) (Measure.pi μ)

variable [Fintype A]

/-- The interim expected utility of agent `i` if his signal is `x`, he reports `y`, and the others
are truthful (Börgers, p. 159). -/
noncomputable def interdependentInterim (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) (i : I) (x y : A → ℝ) : ℝ :=
  ∫ θ, (∑ k, q (update θ i y) k * interdependentValue α i k (update θ i x) -
    t i (update θ i y)) ∂Measure.pi μ

/-- **Bayesian incentive compatibility** (Börgers, p. 159): no agent `i` with a signal `x` gains in
expectation by reporting another signal `y`. -/
def IsInterdependentBIC (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ x ∈ interdependentCube A, ∀ y ∈ interdependentCube A,
    interdependentInterim μ α q t i x y ≤ interdependentInterim μ α q t i x x

/-- The part of the utility of agent `i` from the alternative `k` which comes from the signals of
the other agents. -/
def interdependentOthers (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, α j k i * θ j k

omit [Fintype A] in
theorem interdependentValue_update (α : I → A → I → ℝ) (i : I) (k : A) (θ : I → A → ℝ)
    (x : A → ℝ) : interdependentValue α i k (update θ i x) =
      α i k i * x k + interdependentOthers α i k θ := by
  unfold interdependentValue interdependentOthers
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The effective payment of agent `i` for the report `y`: the interim expected transfer minus the
expected utility from the signals of the others. -/
noncomputable def interdependentPayment (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ)
    (q : (I → A → ℝ) → A → ℝ) (t : I → (I → A → ℝ) → ℝ) (i : I) (y : A → ℝ) : ℝ :=
  ∫ θ, t i (update θ i y) ∂Measure.pi μ -
    ∑ k, ∫ θ, q (update θ i y) k * interdependentOthers α i k θ ∂Measure.pi μ

variable {μ : I → Measure (A → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]

omit [DecidableEq I] [Fintype A] in
/-- Almost every profile lies in the cube if almost every signal of every agent does. -/
theorem interdependentProfile_ae (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) :
    ∀ᵐ θ ∂Measure.pi μ, IsInterdependentProfile θ :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (hμ i)

omit [Fintype I] [DecidableEq I] [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentSignal_measurable (j : I) (k : A) :
    Measurable fun θ : I → A → ℝ => θ j k :=
  (measurable_pi_apply k).comp (measurable_pi_apply j)

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentRule_measurable {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (i : I) (y : A → ℝ) (k : A) : Measurable fun θ : I → A → ℝ => q (update θ i y) k :=
  (measurable_pi_iff.1 hq.measurable k).comp (measurable_pi_iff.2 fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne h]
      exact measurable_pi_apply j)

theorem interdependentProb_integrable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (i : I) {y : A → ℝ}
    (hy : y ∈ interdependentCube A) (k : A) :
    Integrable (fun θ => q (update θ i y) k) (Measure.pi μ) := by
  refine Integrable.of_bound (interdependentRule_measurable hq i y k).aestronglyMeasurable 1 ?_
  filter_upwards [interdependentProfile_ae hμ] with θ hθ
  have hθ' := interdependentProfile_update hθ i hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.nonneg _ hθ' k)]
  exact hq.le_one hθ' k

omit [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentOthers_measurable (α : I → A → I → ℝ) (i : I) (k : A) :
    Measurable (interdependentOthers α i k) :=
  Finset.measurable_sum _ fun j _ =>
    (interdependentSignal_measurable j k).const_mul _

omit [Fintype A] [∀ i, IsProbabilityMeasure (μ i)] in
theorem interdependentOthers_abs_le (α : I → A → I → ℝ) (i : I) (k : A) {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) :
    |interdependentOthers α i k θ| ≤ ∑ j ∈ Finset.univ.erase i, |α j k i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hθ j k).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hθ j k).2

theorem interdependentOthers_integrable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (α : I → A → I → ℝ) (i : I)
    {y : A → ℝ} (hy : y ∈ interdependentCube A) (k : A) :
    Integrable (fun θ => q (update θ i y) k * interdependentOthers α i k θ) (Measure.pi μ) := by
  refine Integrable.of_bound ((interdependentRule_measurable hq i y k).mul
    (interdependentOthers_measurable α i k)).aestronglyMeasurable
    (∑ j ∈ Finset.univ.erase i, |α j k i|) ?_
  filter_upwards [interdependentProfile_ae hμ] with θ hθ
  have hθ' := interdependentProfile_update hθ i hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg _ hθ' k)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.le_one hθ' k)).trans
    (interdependentOthers_abs_le α i k hθ)

/-- The interim expected utility is linear in the own signal, with the slopes
`α i k i * Q^i_k y` (Börgers, p. 160, before (9.7), and p. 162). -/
theorem interdependentInterim_eq (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) (i : I) (x : A → ℝ)
    {y : A → ℝ} (hy : y ∈ interdependentCube A) :
    interdependentInterim μ α q t i x y =
      ∑ k, α i k i * interdependentProb μ q i y k * x k - interdependentPayment μ α q t i y := by
  have h1 : ∀ k, Integrable (fun θ => α i k i * x k * q (update θ i y) k) (Measure.pi μ) :=
    fun k => (interdependentProb_integrable hμ hq i hy k).const_mul _
  have h2 := interdependentOthers_integrable hμ hq α i hy
  have e : ∀ θ : I → A → ℝ, ∑ k, q (update θ i y) k * interdependentValue α i k (update θ i x) -
      t i (update θ i y) = (∑ k, α i k i * x k * q (update θ i y) k +
        ∑ k, q (update θ i y) k * interdependentOthers α i k θ) - t i (update θ i y) := by
    intro θ
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [interdependentValue_update]
    ring
  have hF : Integrable (fun θ => ∑ k, α i k i * x k * q (update θ i y) k) (Measure.pi μ) :=
    integrable_finsetSum _ fun k _ => h1 k
  have hG : Integrable (fun θ => ∑ k, q (update θ i y) k * interdependentOthers α i k θ)
      (Measure.pi μ) := integrable_finsetSum _ fun k _ => h2 k
  have hFG : Integrable (fun θ => ∑ k, α i k i * x k * q (update θ i y) k +
      ∑ k, q (update θ i y) k * interdependentOthers α i k θ) (Measure.pi μ) := hF.add hG
  unfold interdependentInterim interdependentPayment
  simp only [e]
  rw [integral_sub hFG (ht i y hy), integral_add hF hG,
    integral_finsetSum _ fun k _ => h1 k, integral_finsetSum _ fun k _ => h2 k]
  have e2 : ∑ k, ∫ θ, α i k i * x k * q (update θ i y) k ∂Measure.pi μ =
      ∑ k, α i k i * interdependentProb μ q i y k * x k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    unfold interdependentProb
    ring
  rw [e2]
  ring

/-- Bayesian incentive compatibility is truthfulness of every agent `i` as an agent with the linear
utility given by the weights `α i k i` and the interim probabilities. -/
theorem interdependentBIC_iff (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    IsInterdependentBIC μ α q t ↔ ∀ i, IsInterdependentTruthful (fun k => α i k i)
      (interdependentProb μ q i) (interdependentPayment μ α q t i) := by
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  rw [interdependentInterim_eq hμ hq ht i x hy, interdependentInterim_eq hμ hq ht i x hx]
  exact Iff.rfl

omit [DecidableEq I] in
/-- A first best rule gives at least the welfare of every lottery over the alternatives. -/
theorem interdependentFirstBest_le {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {θ : I → A → ℝ}
    (hθ : IsInterdependentProfile θ) {p : A → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    ∑ k, p k * interdependentWelfare α k θ ≤ ∑ k, q θ k * interdependentWelfare α k θ := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < q θ k := by
    by_contra h
    have h1 : ∑ k, q θ k ≤ 0 := Finset.sum_nonpos fun k _ => not_lt.1 fun hk => h ⟨k, hk⟩
    linarith [hq.sum_one θ hθ]
  have h1 : ∑ k, p k * interdependentWelfare α k θ ≤ interdependentWelfare α k₀ θ := by
    calc ∑ k, p k * interdependentWelfare α k θ
        ≤ ∑ k, p k * interdependentWelfare α k₀ θ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hf θ hθ k₀ hk₀ k) (hp k)
      _ = interdependentWelfare α k₀ θ := by rw [← Finset.sum_mul, hp1, one_mul]
  have h2 : ∑ k, q θ k * interdependentWelfare α k θ = interdependentWelfare α k₀ θ := by
    calc ∑ k, q θ k * interdependentWelfare α k θ
        = ∑ k, q θ k * interdependentWelfare α k₀ θ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rcases (hq.nonneg θ hθ k).eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul]
          · rw [le_antisymm (hf θ hθ k₀ hk₀ k) (hf θ hθ k h k₀)]
      _ = interdependentWelfare α k₀ θ := by rw [← Finset.sum_mul, hq.sum_one θ hθ, one_mul]
  rw [h2]
  exact h1

/-- Proof of Proposition 9.1 (Börgers, p. 161): if the utility of an agent were social welfare, a
first best rule without transfers would be incentive-compatible for him. Hence the interim
probabilities of a first best rule are truthful for the weights of the welfare function. -/
theorem interdependentFirstBest_truthful (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (hf : IsInterdependentFirstBest α q) (i : I) :
    ∃ T, IsInterdependentTruthful (interdependentWeight α i) (interdependentProb μ q i) T := by
  let α' : I → A → I → ℝ := fun j k _ => interdependentWeight α j k
  have hval : ∀ i k θ, interdependentValue α' i k θ = interdependentWelfare α k θ :=
    fun i k θ => (interdependentWelfare_eq α k θ).symm
  have ht : IsInterdependentTransfer μ (fun (_ : I) (_ : I → A → ℝ) => (0 : ℝ)) :=
    fun i y _ => integrable_zero _ _ _
  have hBIC : IsInterdependentBIC μ α' q (fun _ _ => 0) := by
    intro j x hx y hy
    have hint' : ∀ y ∈ interdependentCube A, Integrable (fun θ =>
        ∑ k, q (update θ j y) k * interdependentValue α' j k (update θ j x) - 0)
          (Measure.pi μ) := by
      intro y hy
      have e : ∀ θ : I → A → ℝ,
          ∑ k, q (update θ j y) k * interdependentValue α' j k (update θ j x) - 0 =
            ∑ k, (α' j k j * x k * q (update θ j y) k +
              q (update θ j y) k * interdependentOthers α' j k θ) := by
        intro θ
        rw [sub_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [interdependentValue_update]
        ring
      simp only [e]
      exact integrable_finsetSum _ fun k _ =>
        ((interdependentProb_integrable hμ hq j hy k).const_mul _).add
          (interdependentOthers_integrable hμ hq α' j hy k)
    refine integral_mono_ae (hint' y hy) (hint' x hx) ?_
    filter_upwards [interdependentProfile_ae hμ] with θ hθ
    have hy' := interdependentProfile_update hθ j hy
    simp only [hval, sub_zero]
    exact interdependentFirstBest_le hq hf (interdependentProfile_update hθ j hx)
      (hq.nonneg _ hy') (hq.sum_one _ hy')
  exact ⟨_, (interdependentBIC_iff hμ hq ht).1 hBIC i⟩

omit [Fintype A] [DecidableEq I] in
theorem interdependentWelfare_measurable (α : I → A → I → ℝ) (k : A) :
    Measurable (interdependentWelfare α k) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun j _ =>
    (interdependentSignal_measurable j k).const_mul _

omit [DecidableEq I] in
/-- There is a measurable first best rule which is deterministic: a maximizer of social welfare is
chosen, the first one in some enumeration of the alternatives. -/
theorem exists_interdependentFirstBest [Nonempty A] (α : I → A → I → ℝ) :
    ∃ q : (I → A → ℝ) → A → ℝ, IsInterdependentRule q ∧ IsInterdependentFirstBest α q ∧
      ∀ θ k, q θ k = 0 ∨ q θ k = 1 := by
  classical
  let e := Fintype.equivFin A
  let W := interdependentWelfare α
  let P : A → Set (I → A → ℝ) := fun k =>
    (⋂ l, {θ | W l θ ≤ W k θ}) ∩ ⋂ l, ⋂ _ : e l < e k, {θ | W l θ < W k θ}
  have hPk : ∀ k θ, θ ∈ P k ↔ (∀ l, W l θ ≤ W k θ) ∧ ∀ l, e l < e k → W l θ < W k θ := by
    intro k θ
    simp only [P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hP : ∀ k, MeasurableSet (P k) := fun k =>
    (MeasurableSet.iInter fun l => measurableSet_le (interdependentWelfare_measurable α l)
      (interdependentWelfare_measurable α k)).inter (MeasurableSet.iInter fun l =>
        MeasurableSet.iInter fun _ => measurableSet_lt (interdependentWelfare_measurable α l)
          (interdependentWelfare_measurable α k))
  have huniq : ∀ θ, ∃! k, θ ∈ P k := by
    intro θ
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k => W k θ) Finset.univ_nonempty
    let S := Finset.univ.filter fun k => ∀ l, W l θ ≤ W k θ
    have hS : S.Nonempty := ⟨m, by simpa [S] using fun l => hm l (Finset.mem_univ l)⟩
    obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image S e hS
    have hk1 : ∀ l, W l θ ≤ W k θ := by simpa [S] using hk
    refine ⟨k, (hPk k θ).2 ⟨hk1, fun l hl => ?_⟩, fun k' hk3 => ?_⟩
    · refine lt_of_le_of_ne (hk1 l) fun h => ?_
      have : l ∈ S := by simpa [S] using fun l' => (hk1 l').trans_eq h.symm
      exact absurd (hk' l this) (not_le.2 hl)
    · have hk2 := (hPk k' θ).1 hk3
      have hk'S : k' ∈ S := by simpa [S] using hk2.1
      rcases (hk' k' hk'S).eq_or_lt with h | h
      · exact (e.injective h).symm
      · exact absurd (hk2.2 k h) (not_lt.2 (hk1 k'))
  refine ⟨fun θ k => (P k).indicator (fun _ => 1) θ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun k => measurable_const.indicator (hP k)
  · exact fun θ _ k => Set.indicator_nonneg (fun _ _ => zero_le_one) θ
  · intro θ _
    obtain ⟨k, hk, hk'⟩ := huniq θ
    rw [Finset.sum_eq_single k (fun l _ hl => Set.indicator_of_notMem (fun h => hl (hk' l h)) _)
      (fun h => absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
  · intro θ _ k hk l
    by_cases h : θ ∈ P k
    · exact ((hPk k θ).1 h).1 l
    · change 0 < (P k).indicator (fun _ => (1 : ℝ)) θ at hk
      rw [Set.indicator_of_notMem h] at hk
      exact absurd hk (lt_irrefl _)
  · intro θ k
    by_cases h : θ ∈ P k
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Impossibility of first best mechanisms with interdependent values

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-161):
Proposition 9.1, due to Jehiel and Moldovanu.

The book assumes that the interim probabilities of every first best rule are differentiable with
derivatives that are never zero, and its proof adds the assumption that the interim utilities are
twice continuously differentiable. Here nothing is assumed about the interim utilities.

* `proposition_9_1_rigidity`: without any regularity assumption. If a first best rule is Bayesian
  incentive-compatible and the weights of agent `i` satisfy the second condition of the proposition
  for `a` and `b`, then the interim probability of `a` does not depend on his signal about `b`,
  except for countably many values of his signal about `a`.
* `proposition_9_1_local`: hence differentiability at one type, with a derivative that is not zero,
  excludes incentive compatibility. This is the weaker assumption mentioned on p. 160.
* `proposition_9_1`: the statement of the book. The denominators in its second condition are
  different from zero because of the first condition.
* `equation_9_7`, `equation_9_10`: the displays of the proof. For differentiable interim
  probabilities the equation (9.10), and in the same way (9.11), follows without the additional
  assumption, since the interim utility is differentiable with a differentiable gradient.

The signals are independent, with arbitrary distributions on the cube; densities are not needed in
this module. The weights are written `α j k i` for the weight of component `k` of the signal of
agent `j` in the utility of agent `i`.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A]

/-- **Display (9.7)** (Börgers, p. 160), the envelope theorem: in direction of the component `a` the
indirect utility of an agent with weights `c` has the derivative `c a * Q x a`, except for countably
many values of this component. -/
theorem equation_9_7 [DecidableEq A] {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : x ∈ interdependentCube A) (a : A) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ C,
      HasDerivAt (fun r => interdependentIndirect c Q T (update x a r))
        (c a * Q (update x a s) a) s :=
  (interdependent_line_deriv (interdependent_line_subgradient h hx a)).2

/-- The gradient `c k * Q x k` as a linear functional. -/
noncomputable def interdependentGradient (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (x : A → ℝ) :
    (A → ℝ) →L[ℝ] ℝ :=
  ∑ k, (c k * Q x k) • (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)

theorem interdependentGradient_apply (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (x z : A → ℝ) :
    interdependentGradient c Q x z = ∑ k, c k * Q x k * z k := by
  simp [interdependentGradient]

/-- If the interim probabilities are continuous at an interior type, the indirect utility is
differentiable there, with the gradient `c k * Q x k`. -/
theorem interdependentIndirect_hasFDerivAt {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : interdependentCube A ∈ nhds x)
    (hQ : ∀ k, ContinuousAt (fun y => Q y k) x) :
    HasFDerivAt (interdependentIndirect c Q T) (interdependentGradient c Q x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Filter.Tendsto (fun y => ∑ k, |c k * Q y k - c k * Q x k|) (nhds x) (nhds 0) := by
    have : ContinuousAt (fun y => ∑ k, |c k * Q y k - c k * Q x k|) x :=
      tendsto_finsetSum _ fun k _ => (((hQ k).const_mul (c k)).sub continuousAt_const).abs
    simpa [ContinuousAt] using this
  filter_upwards [hx, hlim.eventually (gt_mem_nhds hε)] with y hy hyε
  have hx' := mem_of_mem_nhds hx
  have h1 := h y hy x hx'
  have h2 := h x hx' y hy
  have e1 : ∑ k, c k * Q x k * (y - x) k = ∑ k, c k * Q x k * y k - ∑ k, c k * Q x k * x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, mul_sub]
  have e2 : ∑ k, c k * Q y k * (y - x) k = ∑ k, c k * Q y k * y k - ∑ k, c k * Q y k * x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, mul_sub]
  have e3 : ∑ k, c k * Q y k * (y - x) k - ∑ k, c k * Q x k * (y - x) k ≤ ε * ‖y - x‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k, (c k * Q y k * (y - x) k - c k * Q x k * (y - x) k)
        ≤ ∑ k, |c k * Q y k - c k * Q x k| * ‖y - x‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sub_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) k) (abs_nonneg _)
      _ = (∑ k, |c k * Q y k - c k * Q x k|) * ‖y - x‖ := by rw [Finset.sum_mul]
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hyε.le (norm_nonneg _)
  rw [interdependentGradient_apply, Real.norm_eq_abs, abs_le]
  unfold interdependentIndirect at h1 h2 ⊢
  have hn : 0 ≤ ε * ‖y - x‖ := by positivity
  constructor <;> linarith

/-- **Displays (9.8)-(9.10) and (9.11)** (Börgers, pp. 160-161): if the interim probabilities are
differentiable at the interior types, then at each of them the cross derivatives, multiplied by the
weights, are equal. For the weights of agent `i` this is (9.10), for those of the welfare function
(9.11). Twice continuous differentiability of the interim utility is not assumed. -/
theorem equation_9_10 [DecidableEq A] {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T)
    (hQ : ∀ x ∈ interior (interdependentCube A), ∀ k, DifferentiableAt ℝ (fun y => Q y k) x)
    {x : A → ℝ} (hx : x ∈ interior (interdependentCube A)) (a b : A) :
    c a * fderiv ℝ (fun y => Q y a) x (Pi.single b 1) =
      c b * fderiv ℝ (fun y => Q y b) x (Pi.single a 1) := by
  have h1 : ∀ᶠ y in nhds x,
      HasFDerivAt (interdependentIndirect c Q T) (interdependentGradient c Q y) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact interdependentIndirect_hasFDerivAt h (mem_interior_iff_mem_nhds.1 hy)
      fun k => (hQ y hy k).continuousAt
  have h2 : HasFDerivAt (interdependentGradient c Q) (∑ k, ((c k) •
      (fderiv ℝ (fun y => Q y k) x)).smulRight
        (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact ((hQ x hx k).hasFDerivAt.const_mul (c k)).smul_const
      (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)
  have h3 := second_derivative_symmetric_of_eventually h1 h2 (Pi.single b 1) (Pi.single a 1)
  simpa [Pi.single_apply] using h3

variable [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Proposition 9.1 without regularity assumptions** (Börgers, pp. 159-161). Suppose that a first
best rule is part of a Bayesian incentive-compatible mechanism, and that for agent `i` the relative
weight of his signals about `a` and `b` in his own utility differs from the relative weight in the
welfare function. Then the interim probability of `a` does not change with his signal about `b`,
except for countably many values of his signal about `a`. -/
theorem proposition_9_1_rigidity [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t)
    (hIC : IsInterdependentBIC μ α q t) {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      interdependentProb μ q i (update (update x b β) a σ) a =
        interdependentProb μ q i (update (update x b β') a σ) a := by
  obtain ⟨T, hT⟩ := interdependentFirstBest_truthful hμ hq hf i
  exact interdependent_independence ((interdependentBIC_iff hμ hq ht).1 hIC i) hT hw hx hβ hβ'

/-- **Proposition 9.1, local form** (Börgers, p. 160: the condition is needed for some type only).
Let `q` be a first best rule. If there are an agent `i`, two alternatives `a` and `b` for which the
relative weights differ, and one type `x` of agent `i` at which the interim probability of `a` is
differentiable with a derivative with respect to the signal about `b` that is not zero, then `q` is
not part of a Bayesian incentive-compatible mechanism. No smoothness of the interim utility and
nothing about other types is assumed. -/
theorem proposition_9_1_local [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {L : (A → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun y => interdependentProb μ q i y a) L (interdependentCube A) x)
    (hLb : L (Pi.single b 1) ≠ 0) {t : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) : ¬ IsInterdependentBIC μ α q t := by
  intro hIC
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  exact hLb (interdependent_deriv_zero hab (fun x hx β hβ β' hβ' =>
    proposition_9_1_rigidity hμ hq hf ht hIC hw hx hβ hβ') hx hL)

/-- If the weight of the signal about `b` in the welfare function is zero for agent `i`, then the
first condition of Proposition 9.1 fails. -/
theorem interdependentWeight_ne_zero [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ}
    (h1 : ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
      DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
        ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
          (interdependentCube A) x (Pi.single b 1) ≠ 0)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    (i : I) (b : A) : interdependentWeight α i b ≠ 0 := by
  intro hb
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  obtain ⟨T, hT⟩ := interdependentFirstBest_truthful hμ hq hf i
  have hall : ∀ a, interdependentWeight α i a = 0 := by
    intro a
    by_contra ha
    have hab : a ≠ b := by
      rintro rfl
      exact ha hb
    refine (h1 q hq hf i a).2 b 0 h0 (interdependent_deriv_zero hab (fun x hx β hβ β' hβ' => ?_) h0
      ((h1 q hq hf i a).1 0 h0).hasFDerivWithinAt)
    obtain ⟨C, hC, h⟩ := interdependent_gradient hT hT hab (l := 1) (m := 0)
      (by rw [hb, mul_zero, mul_zero]) hx hβ hβ'
    refine ⟨C, hC, fun σ hσ => mul_left_cancel₀ ?_ (h σ hσ)⟩
    rwa [one_mul, zero_mul, sub_zero]
  -- the first best rule which ignores the signal of agent `i`
  have hW : ∀ k (θ : I → A → ℝ),
      interdependentWelfare α k (update θ i 0) = interdependentWelfare α k θ := by
    intro k θ
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [hall, zero_mul, zero_mul]
    · rw [update_of_ne hj]
  have hq' : IsInterdependentRule (fun θ => q (update θ i 0)) :=
    ⟨measurable_pi_iff.2 fun k => interdependentRule_measurable hq i 0 k,
      fun θ hθ => hq.nonneg _ (interdependentProfile_update hθ i h0),
      fun θ hθ => hq.sum_one _ (interdependentProfile_update hθ i h0)⟩
  have hf' : IsInterdependentFirstBest α (fun θ => q (update θ i 0)) := by
    intro θ hθ k hk l
    have h := hf _ (interdependentProfile_update hθ i h0) k hk l
    rwa [hW, hW] at h
  refine (h1 _ hq' hf' i b).2 b 0 h0 ?_
  have e : (fun x => interdependentProb μ (fun θ => q (update θ i 0)) i x b) =
      fun _ => interdependentProb μ q i 0 b := by
    funext x
    simp only [interdependentProb, update_idem]
  rw [e, fderivWithin_const_apply]
  rfl

/-- **Proposition 9.1** (Börgers, pp. 159-160; Jehiel and Moldovanu). Assume that the interim
probabilities of every first best rule are differentiable on the cube and that their partial
derivatives are never zero. Assume also that there are an agent `i` and two alternatives `a` and `b`
such that the relative weight of his signals about them in his utility differs from their relative
weight in the welfare function. Then no first best direct mechanism is Bayesian
incentive-compatible.

The assumption in the proof of the book that interim utilities are twice continuously differentiable
is not needed. The first condition implies that the denominator on the right is not zero. -/
theorem proposition_9_1 [DecidableEq A] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ}
    (hα : ∀ j k i, α j k i ≠ 0)
    (h1 : ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
      DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
        ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
          (interdependentCube A) x (Pi.single b 1) ≠ 0)
    (h2 : ∃ (i : I) (a b : A), α i a i / α i b i ≠ (∑ j, α i a j) / ∑ j, α i b j)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  obtain ⟨i, a, b, hab⟩ := h2
  have hb := interdependentWeight_ne_zero hμ h1 hq hf i b
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  refine proposition_9_1_local hμ hq hf (i := i) (a := a) (b := b) ?_ h0
    ((h1 q hq hf i a).1 0 h0).hasFDerivWithinAt ((h1 q hq hf i a).2 b 0 h0) ht
  intro h
  refine hab ((div_eq_div_iff (hα i b i) hb).2 ?_)
  rw [mul_comm (∑ j, α i a j)]
  exact h

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The impossibility result in terms of the primitives, and for generic weights

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-161). The
first condition of Proposition 9.1 is about endogenous objects, the interim probabilities. In this
module it is replaced by conditions on the weights and the distributions.

* `IsInterdependentPrior`: the assumption of p. 158 on the signals, independent with densities which
  are positive everywhere on the cube.
* `proposition_9_1_primitive`: if for some interior profile of signals `a` and `b` are both optimal
  and all other alternatives are worse, and ties between `a` and a third alternative have
  probability zero, then the condition on the relative weights excludes first best mechanisms.
* `proposition_9_1_positive`: if all weights in the welfare function are positive, then the
  condition on the relative weights alone excludes them, for any number of agents and alternatives.
* `claim_9_3_generic`: the text on p. 160. Almost all weights, with respect to Lebesgue measure and
  hence for every distribution of the weights with a density, satisfy the condition on the relative
  weights, for all agents and all pairs of alternatives, if there are at least two agents.
* `claim_9_3_single_agent`: with one agent the condition fails for all weights.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

/-- If every section of a measurable set in direction of the coordinate `j` is a null set, then the
set is a null set of the product measure. -/
theorem interdependent_pi_null {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {N : Set (∀ i, X i)} (hN : MeasurableSet N) (j : ι)
    (h : ∀ θ, μ j {y | update θ j y ∈ N} = 0) : Measure.pi μ N = 0 := by
  have hm : Measurable (N.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hN
  have h1 := lintegral_eq_of_lmarginal_eq (μ := μ) {j} hm measurable_zero (by
    rw [lmarginal_singleton, lmarginal_singleton]
    funext θ
    have e : (fun y => N.indicator (fun _ => (1 : ENNReal)) (update θ j y)) =
        {y | update θ j y ∈ N}.indicator (fun _ => 1) := by
      funext y
      by_cases hy : update θ j y ∈ N
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by exact hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by exact hy)]
    have hm' : MeasurableSet {y | update θ j y ∈ N} := measurable_update θ hN
    have e2 : ∫⁻ y, {y | update θ j y ∈ N}.indicator (fun _ => (1 : ENNReal)) y ∂μ j = 0 := by
      rw [lintegral_indicator_const hm', h θ, mul_zero]
    rw [e]
    refine e2.trans ?_
    simp)
  simpa [lintegral_indicator_const hN] using h1

variable {I A : Type*} [Fintype A]

/-- The assumption on the signals (Börgers, p. 158): the signals of agent `i` have a density with
respect to Lebesgue measure which is positive everywhere on the cube and zero outside. -/
structure IsInterdependentPrior (μ : I → Measure (A → ℝ)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (μ i)
  density : ∀ i, ∃ f : (A → ℝ) → ENNReal, Measurable f ∧ (∀ x ∈ interdependentCube A, 0 < f x) ∧
    μ i = (volume.restrict (interdependentCube A)).withDensity f

omit [Fintype A] in
theorem interdependentCube_eq_pi :
    interdependentCube A = Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [interdependentCube, Set.mem_ofPred_eq, Set.mem_univ_pi]

omit [Fintype A] in
theorem interdependentCube_measurableSet [Countable A] : MeasurableSet (interdependentCube A) := by
  rw [interdependentCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem IsInterdependentPrior.ae_mem {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) : ∀ᵐ x ∂μ i, x ∈ interdependentCube A := by
  obtain ⟨f, -, -, hf⟩ := h.density i
  rw [hf]
  exact (withDensity_absolutelyContinuous _ f).ae_le
    (ae_restrict_mem interdependentCube_measurableSet)

theorem IsInterdependentPrior.null {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) {N : Set (A → ℝ)} (hN : volume N = 0) : μ i N = 0 := by
  obtain ⟨f, -, -, hf⟩ := h.density i
  rw [hf]
  exact withDensity_absolutelyContinuous _ f
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self hN)

/-- Open sets which contain a point of the interior of the cube have positive probability. -/
theorem IsInterdependentPrior.pos {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) {U : Set (A → ℝ)} (hU : IsOpen U) {x : A → ℝ} (hxU : x ∈ U)
    (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) : 0 < μ i U := by
  obtain ⟨f, hfm, hfpos, hf⟩ := h.density i
  rw [pos_iff_ne_zero, hf]
  intro h0
  rw [withDensity_apply_eq_zero hfm] at h0
  let O : Set (A → ℝ) := Set.univ.pi fun _ : A => Set.Ioo (0 : ℝ) 1
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hOc : O ⊆ interdependentCube A := fun y hy k => Set.Ioo_subset_Icc_self (hy k trivial)
  have h1 : 0 < volume (U ∩ O) := (hU.inter hO).measure_pos _ ⟨x, hxU, fun k _ => hx k⟩
  have h2 : volume (U ∩ O) ≤
      volume.restrict (interdependentCube A) ({y | f y ≠ 0} ∩ U) := by
    rw [Measure.restrict_apply' interdependentCube_measurableSet]
    exact measure_mono fun y hy => ⟨⟨(hfpos y (hOc hy.2)).ne', hy.1⟩, hOc hy.2⟩
  exact absurd (h1.trans_le h2) (by rw [h0]; exact lt_irrefl _)

/-- A hyperplane which is not parallel to the axes `a` and `k` is a null set. -/
theorem interdependent_hyperplane_null {u v C : ℝ} {a k : A} (hak : a ≠ k)
    (huv : u ≠ 0 ∨ v ≠ 0) : volume {y : A → ℝ | u * y a - v * y k = C} = 0 := by
  classical
  have hm : MeasurableSet {y : A → ℝ | u * y a - v * y k = C} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [volume_pi]
  rcases huv with hu | hv
  · refine interdependent_pi_null _ hm a fun θ => Set.Subsingleton.measure_zero ?_ _
    intro r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self, update_of_ne hak.symm] at hr hr'
    exact mul_left_cancel₀ hu (by linarith)
  · refine interdependent_pi_null _ hm k fun θ => Set.Subsingleton.measure_zero ?_ _
    intro r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self, update_of_ne hak] at hr hr'
    exact mul_left_cancel₀ hv (by linarith)

variable [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)} {α : I → A → I → ℝ}

/-- Ties between two alternatives have probability zero for given signals of agent `i`, if the
signal of another agent about one of the two has a weight in the welfare function. -/
theorem interdependent_tie_null (hμ : IsInterdependentPrior μ) {i j : I}
    (hij : j ≠ i) {a k : A} (hak : a ≠ k)
    (hw : interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0) (x : A → ℝ) :
    ∀ᵐ θ ∂Measure.pi μ, interdependentWelfare α a (update θ i x) ≠
      interdependentWelfare α k (update θ i x) := by
  classical
  have := hμ.prob
  have hupd : Measurable fun θ : I → A → ℝ => update θ i x := measurable_pi_iff.2 fun l => by
    rcases eq_or_ne l i with rfl | h
    · simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne h]
      exact measurable_pi_apply l
  have hm : MeasurableSet {θ : I → A → ℝ | interdependentWelfare α a (update θ i x) =
      interdependentWelfare α k (update θ i x)} :=
    measurableSet_eq_fun ((interdependentWelfare_measurable α a).comp hupd)
      ((interdependentWelfare_measurable α k).comp hupd)
  have key : Measure.pi μ {θ : I → A → ℝ | interdependentWelfare α a (update θ i x) =
      interdependentWelfare α k (update θ i x)} = 0 := by
    refine interdependent_pi_null μ hm j fun θ => hμ.null j ?_
    let R : A → ℝ := fun l =>
      ∑ m ∈ Finset.univ.erase j, interdependentWeight α m l * update θ i x m l
    have e : ∀ (l : A) (y : A → ℝ), interdependentWelfare α l (update (update θ j y) i x) =
        interdependentWeight α j l * y l + R l := by
      intro l y
      rw [interdependentWelfare_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        update_of_ne hij, update_self]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [update_comm hij, update_of_ne (Finset.ne_of_mem_erase hm)]
    refine measure_mono_null ?_ (interdependent_hyperplane_null (C := R k - R a) hak hw)
    intro y hy
    simp only [Set.mem_ofPred_eq, e] at hy ⊢
    linarith
  exact measure_eq_zero_iff_ae_notMem.1 key

/-- The core of `proposition_9_1_primitive`, for a signal about `b` which has a weight in the
welfare function. -/
theorem proposition_9_1_primitive_aux (hμ : IsInterdependentPrior μ)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A} (hab : a ≠ b)
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    (hb : interdependentWeight α i b ≠ 0) {ω : I → A → ℝ}
    (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b → ∃ j, j ≠ i ∧
      (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  classical
  intro hIC
  have := hμ.prob
  -- two signals of agent `i` about `b`, one makes `b` worse and the other one better than `a`
  obtain ⟨β, β', hβ, hβ', hsβ, hsβ'⟩ : ∃ β β' : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 ∧
      β' ∈ Set.Ioo (0 : ℝ) 1 ∧ interdependentWeight α i b * (β - ω i b) < 0 ∧
      0 < interdependentWeight α i b * (β' - ω i b) := by
    have h0 := hω i b
    rcases hb.lt_or_gt with h | h
    · refine ⟨(ω i b + 1) / 2, ω i b / 2, ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        ⟨by linarith [h0.1], by linarith [h0.2]⟩, mul_neg_of_neg_of_pos h (by linarith [h0.2]),
        mul_pos_of_neg_of_neg h (by linarith [h0.1])⟩
    · refine ⟨ω i b / 2, (ω i b + 1) / 2, ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        ⟨by linarith [h0.1], by linarith [h0.2]⟩, mul_neg_of_pos_of_neg h (by linarith [h0.1]),
        mul_pos h (by linarith [h0.2])⟩
  have hcont : ∀ k, Continuous (interdependentWelfare α k) := fun k =>
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply k).comp (continuous_apply j))
  let P : ℝ → ℝ × (I → A → ℝ) → I → A → ℝ := fun γ p =>
    update p.2 i (update (update (ω i) b γ) a p.1)
  have hP : ∀ γ, Continuous (P γ) := fun γ =>
    continuous_snd.update i (continuous_const.update a continuous_fst)
  have hPb : ∀ γ, P γ (ω i a, ω) = update ω i (update (ω i) b γ) := by
    intro γ
    change update ω i (update (update (ω i) b γ) a (ω i a)) = _
    congr 1
    rw [update_comm hab.symm, update_eq_self]
  have hWk : ∀ γ k, k ≠ b →
      interdependentWelfare α k (P γ (ω i a, ω)) = interdependentWelfare α k ω := by
    intro γ k hk
    rw [hPb, interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_of_ne hk]
    · rw [update_of_ne hj]
  have hWb : ∀ γ, interdependentWelfare α b (P γ (ω i a, ω)) =
      interdependentWelfare α b ω + interdependentWeight α i b * (γ - ω i b) := by
    intro γ
    rw [hPb, interdependentWelfare_eq, interdependentWelfare_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => interdependentWeight α j b * ω j b)
        (Finset.mem_univ i), update_self, update_self]
    have : ∑ j ∈ Finset.univ.erase i, interdependentWeight α j b *
        update ω i (update (ω i) b γ) j b =
        ∑ j ∈ Finset.univ.erase i, interdependentWeight α j b * ω j b :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    ring
  -- close to the tie the alternative `a` is the only optimal one for `β`, and `a` is not optimal
  -- for `β'`
  have h1 : ∀ᶠ p in nhds (ω i a, ω), ∀ k, k ≠ a →
      interdependentWelfare α k (P β p) < interdependentWelfare α a (P β p) := by
    rw [Filter.eventually_all]
    intro k
    rcases eq_or_ne k a with rfl | hk
    · exact Filter.Eventually.of_forall fun _ h => absurd rfl h
    have : interdependentWelfare α k (P β (ω i a, ω)) <
        interdependentWelfare α a (P β (ω i a, ω)) := by
      rw [hWk β a hab]
      rcases eq_or_ne k b with rfl | hkb
      · rw [hWb]
        linarith
      · rw [hWk β k hkb]
        exact htop k hk hkb
    exact ((((hcont k).comp (hP β)).tendsto _).eventually_lt
      (((hcont a).comp (hP β)).tendsto _) this).mono fun _ h _ => h
  have h2 : ∀ᶠ p in nhds (ω i a, ω),
      interdependentWelfare α a (P β' p) < interdependentWelfare α b (P β' p) := by
    refine (((hcont a).comp (hP β')).tendsto _).eventually_lt
      (((hcont b).comp (hP β')).tendsto _) ?_
    change interdependentWelfare α a (P β' (ω i a, ω)) <
      interdependentWelfare α b (P β' (ω i a, ω))
    rw [hWk β' a hab, hWb]
    linarith
  rw [nhds_prod_eq] at h1 h2
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.eventually_prod_iff.1 (h1.and h2)
  -- a signal about `a` outside the exceptional set
  have hωi : ω i ∈ interdependentCube A := fun k => Set.Ioo_subset_Icc_self (hω i k)
  obtain ⟨C, hC, hCE⟩ := proposition_9_1_rigidity hμ.ae_mem hq hf ht hIC hw hωi
    (Set.Ioo_subset_Icc_self hβ) (Set.Ioo_subset_Icc_self hβ')
  obtain ⟨σ, ⟨hσS, hσI⟩, hσC⟩ : ∃ σ, (S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1) ∧ σ ∉ C := by
    have hn : {σ | S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1} ∈ nhds (ω i a) :=
      Filter.inter_mem hS (Ioo_mem_nhds (hω i a).1 (hω i a).2)
    by_contra hcon
    have hsub : {σ | S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1} ⊆ C := fun σ hσ => by
      by_contra h'
      exact hcon ⟨σ, hσ, h'⟩
    obtain ⟨l, u, hlu, hlu'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
    exact not_le.2 (hlu.1.trans hlu.2)
      (Cardinal.Real.Ioo_countable_iff.1 (hC.mono (hlu'.trans hsub)))
  have hEq := hCE σ ⟨hσI, hσC⟩
  let y := update (update (ω i) b β) a σ
  let y' := update (update (ω i) b β') a σ
  have hy : y ∈ interdependentCube A := interdependentCube_update
    (interdependentCube_update hωi b (Set.Ioo_subset_Icc_self hβ)) a (Set.Ioo_subset_Icc_self hσI)
  have hy' : y' ∈ interdependentCube A := interdependentCube_update
    (interdependentCube_update hωi b (Set.Ioo_subset_Icc_self hβ')) a
      (Set.Ioo_subset_Icc_self hσI)
  -- the welfare of alternatives other than `b` is the same for both signals
  have hW1 : ∀ (θ : I → A → ℝ) k, k ≠ b →
      interdependentWelfare α k (update θ i y) = interdependentWelfare α k (update θ i y') := by
    intro θ k hk
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
      rcases eq_or_ne k a with rfl | hka
      · simp only [y, y', update_self]
      · simp only [y, y', update_of_ne hka, update_of_ne hk]
    · rw [update_of_ne hj, update_of_ne hj]
  have hW2 : ∀ θ : I → A → ℝ,
      interdependentWelfare α b (update θ i y) < interdependentWelfare α b (update θ i y') := by
    intro θ
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
        simp only [y, y', update_of_ne hab.symm, update_self]
        linarith
      · rw [update_of_ne hj, update_of_ne hj]
    · rw [update_self, update_self]
      simp only [y, y', update_of_ne hab.symm, update_self]
      linarith
  -- a uniquely optimal alternative is chosen with probability one
  have hone : ∀ θ, IsInterdependentProfile θ →
      (∀ k, k ≠ a → interdependentWelfare α k θ < interdependentWelfare α a θ) → q θ a = 1 := by
    intro θ hθ h
    rw [← hq.sum_one θ hθ]
    refine (Finset.sum_eq_single a (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ a) h).symm
    by_contra h0
    exact absurd (hf θ hθ k (lt_of_le_of_ne (hq.nonneg θ hθ k) (Ne.symm h0)) a) (not_le.2 (h k hk))
  have hint := interdependentProb_integrable hμ.ae_mem hq i hy a
  have hint' := interdependentProb_integrable hμ.ae_mem hq i hy' a
  have hnoties : ∀ᵐ θ ∂Measure.pi μ, ∀ k, k ≠ a → k ≠ b →
      interdependentWelfare α a (update θ i y) ≠ interdependentWelfare α k (update θ i y) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ≠ a ∧ k ≠ b
    · obtain ⟨j, hj, hjw⟩ := hgen k hk.1 hk.2
      filter_upwards [interdependent_tie_null hμ hj (Ne.symm hk.1) hjw y] with θ h _ _
      exact h
    · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ hk
  have hnn : 0 ≤ᵐ[Measure.pi μ] fun θ => q (update θ i y) a - q (update θ i y') a := by
    filter_upwards [interdependentProfile_ae hμ.ae_mem, hnoties] with θ hθ hnt
    have hθy := interdependentProfile_update hθ i hy
    have hθy' := interdependentProfile_update hθ i hy'
    rw [Pi.zero_apply, sub_nonneg]
    rcases (hq.nonneg _ hθy' a).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hq.nonneg _ hθy a
    · rw [hone _ hθy fun k hk => ?_]
      · exact hq.le_one hθy' a
      · rcases eq_or_ne k b with rfl | hkb
        · rw [hW1 θ a hab]
          exact (hW2 θ).trans_le (hf _ hθy' a h0 k)
        · refine lt_of_le_of_ne ?_ (hnt k hk hkb).symm
          rw [hW1 θ a hab, hW1 θ k hkb]
          exact hf _ hθy' a h0 k
  have hzero : ∫ θ, (q (update θ i y) a - q (update θ i y') a) ∂Measure.pi μ = 0 := by
    rw [integral_sub hint hint', sub_eq_zero]
    exact hEq
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hint.sub hint')).1 hzero
  -- but on a neighbourhood of the tie the difference is one
  obtain ⟨V', hV'V, hV'o, hωV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨U, hU, hUV⟩ := isOpen_pi_iff'.1 hV'o ω hωV'
  have hpos : 0 < Measure.pi μ (Set.univ.pi U) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ =>
      (hμ.pos j (hU j).1 (hU j).2 (hω j)).ne')
  have hnull : Measure.pi μ (Set.univ.pi U ∩ {θ | IsInterdependentProfile θ}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun θ h h' => ?_)
    obtain ⟨hθU, hθ⟩ := h'
    have h3 := hSV hσS (hV'V (hUV hθU))
    have h4 : q (update θ i y) a = 1 := hone _ (interdependentProfile_update hθ i hy) h3.1
    have h5 : q (update θ i y') a = 0 := by
      by_contra h0
      have hθy' := interdependentProfile_update hθ i hy'
      exact absurd (hf _ hθy' a (lt_of_le_of_ne (hq.nonneg _ hθy' a) (Ne.symm h0)) b)
        (not_le.2 h3.2)
    simp only [h4, h5, Pi.zero_apply] at h
    norm_num at h
  rw [measure_inter_conull (interdependentProfile_ae hμ.ae_mem)] at hnull
  exact hpos.ne' hnull

/-- **Proposition 9.1 in terms of the primitives** (Börgers, pp. 158-161). The signals are
independent with positive densities. Suppose that at some profile `ω` of signals in the interior of
the cube the alternatives `a` and `b` are both optimal and all others are worse, and that for every
third alternative `k` the signal of an agent other than `i` about `a` or `k`, and about `b` or `k`,
matters for welfare. If the relative weights of agent `i` for `a` and `b` differ from those of the
welfare function, then no first best direct mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_primitive (hμ : IsInterdependentPrior μ)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {ω : I → A → ℝ} (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b →
      (∃ j, j ≠ i ∧ (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0)) ∧
      ∃ j, j ≠ i ∧ (interdependentWeight α j b ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  by_cases hb : interdependentWeight α i b = 0
  · have ha : interdependentWeight α i a ≠ 0 := by
      intro ha
      rw [ha, hb, mul_zero, mul_zero] at hw
      exact hw rfl
    exact proposition_9_1_primitive_aux hμ hq hf hab.symm hw.symm ha hω htie.symm
      (fun k h1 h2 => (htop k h2 h1).trans_eq htie) (fun k h1 h2 => (hgen k h2 h1).2) ht
  · exact proposition_9_1_primitive_aux hμ hq hf hab hw hb hω htie htop
      (fun k h1 h2 => (hgen k h1 h2).1) ht

/-- **Proposition 9.1 for positive welfare weights** (Börgers, pp. 158-161). If every signal has a
positive weight in the welfare function, the condition on the relative weights alone implies that no
first best direct mechanism is Bayesian incentive-compatible. There is no assumption on interim
probabilities. -/
theorem proposition_9_1_positive (hμ : IsInterdependentPrior μ)
    (hs : ∀ j k, 0 < ∑ l, α j k l) {i : I} {a b : A}
    (hw : α i a i * ∑ j, α i b j ≠ α i b i * ∑ j, α i a j)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  classical
  have hs' : ∀ j k, 0 < interdependentWeight α j k := hs
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra h
    have h1 : ∀ j, j = i := fun j => not_not.1 fun h' => h ⟨j, h'⟩
    have h2 : ∀ k, ∑ j, α i k j = α i k i := fun k =>
      Finset.sum_eq_single i (fun j _ hj => absurd (h1 j) hj)
        fun h => absurd (Finset.mem_univ i) h
    rw [h2, h2, mul_comm] at hw
    exact hw rfl
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  let S : A → ℝ := fun k => ∑ j, interdependentWeight α j k
  have hS : ∀ k, 0 < S k := fun k => Finset.sum_pos (fun j _ => hs' j k) ⟨i, Finset.mem_univ i⟩
  -- the welfare level of `a` and `b` at the tie, and of the others
  have : Nonempty A := ⟨a⟩
  obtain ⟨m, hm⟩ := Finite.exists_min S
  let ω : I → A → ℝ := fun _ k => (if k = a ∨ k = b then S m / 2 else S m / 4) / S k
  have hW : ∀ k, interdependentWelfare α k ω = if k = a ∨ k = b then S m / 2 else S m / 4 := by
    intro k
    rw [interdependentWelfare_eq, ← Finset.sum_mul]
    exact mul_div_cancel₀ _ (hS k).ne'
  refine proposition_9_1_primitive hμ hq hf (i := i) (a := a) (b := b) (ω := ω) hw ?_ ?_ ?_ ?_ ht
  · intro _ k
    have h1 := hm k
    have h2 := hS m
    have h3 := hS k
    simp only [ω]
    constructor
    · split_ifs <;> positivity
    · rw [div_lt_one h3]
      split_ifs <;> linarith
  · rw [hW, hW]
    simp
  · intro k h1 h2
    rw [hW, hW]
    simp only [h1, h2, or_self, ↓reduceIte, true_or]
    linarith [hS m]
  · exact fun k _ _ => ⟨⟨j, hj, Or.inl (hs' j a).ne'⟩, ⟨j, hj, Or.inl (hs' j b).ne'⟩⟩

omit [Fintype A] [DecidableEq I] in
/-- With a single agent the condition of Proposition 9.1 on the relative weights fails for all
weights: his utility is social welfare. -/
theorem claim_9_3_single_agent [Subsingleton I] (α : I → A → I → ℝ) (i : I) (a b : A) :
    α i a i * interdependentWeight α i b = α i b i * interdependentWeight α i a := by
  have h2 : ∀ k, interdependentWeight α i k = α i k i := fun k =>
    Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim j i) hj)
      fun h => absurd (Finset.mem_univ i) h
  rw [h2, h2, mul_comm]

/-- A measurable set of weights is a null set if on every line in direction of the weight
`α i b j` it has at most one point. -/
theorem interdependent_weights_null [DecidableEq A] {N : Set (I → A → I → ℝ)}
    (hN : MeasurableSet N) (i : I) (b : A) (j : I) (h : ∀ α : I → A → I → ℝ, {r : ℝ |
      update α i (update (α i) b (update (α i b) j r)) ∈ N}.Subsingleton) : volume N = 0 := by
  rw [volume_pi]
  refine interdependent_pi_null _ hN i fun α => ?_
  rw [volume_pi]
  refine interdependent_pi_null _ (measurable_update α hN) b fun v => ?_
  rw [volume_pi]
  refine interdependent_pi_null _ (measurable_update v (measurable_update α hN)) j fun w => ?_
  refine Set.Subsingleton.measure_zero ?_ _
  have h1 := h (update α i (update v b w))
  simp only [update_self, update_idem] at h1
  exact h1

omit [DecidableEq I] in
/-- **The impossibility is generic** (Börgers, p. 160). With at least two agents almost all weights,
with respect to Lebesgue measure, are different from zero, have sums in the welfare function which
are different from zero, and satisfy the second condition of Proposition 9.1 for every agent and
every pair of alternatives. The same is therefore true with probability one if the weights are drawn
from a distribution with a density. -/
theorem claim_9_3_generic [Nontrivial I] :
    ∀ᵐ α : I → A → I → ℝ, (∀ j k i, α j k i ≠ 0) ∧ (∀ i k, ∑ j, α i k j ≠ 0) ∧
      ∀ i a b, a ≠ b → α i a i / α i b i ≠ (∑ j, α i a j) / ∑ j, α i b j := by
  classical
  have hmeas : ∀ (i : I) (k : A) (j : I), Measurable fun α : I → A → I → ℝ => α i k j :=
    fun i k j => (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
      (measurable_pi_apply i))
  have hsum : ∀ (i : I) (k : A), Measurable fun α : I → A → I → ℝ => ∑ j, α i k j :=
    fun i k => Finset.measurable_fun_sum _ fun j _ => hmeas i k j
  have e1 : ∀ (α : I → A → I → ℝ) (i : I) (k : A) (j : I) (r : ℝ),
      ∑ l, update α i (update (α i) k (update (α i k) j r)) i k l =
        r + ∑ l ∈ Finset.univ.erase j, α i k l := by
    intro α i k j r
    rw [update_self, update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl => update_of_ne (Finset.ne_of_mem_erase hl) _ _
  have h1 : ∀ᵐ α : I → A → I → ℝ, ∀ j k i, α j k i ≠ 0 := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun i => ?_
    refine measure_eq_zero_iff_ae_notMem.1 (interdependent_weights_null
      (N := {α | α j k i = 0}) (measurableSet_eq_fun (hmeas j k i) measurable_const) j k i ?_)
    intro α r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self] at hr hr'
    rw [hr, hr']
  have h2 : ∀ᵐ α : I → A → I → ℝ, ∀ i k, ∑ j, α i k j ≠ 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
    refine measure_eq_zero_iff_ae_notMem.1 (interdependent_weights_null
      (N := {α | ∑ j, α i k j = 0}) (measurableSet_eq_fun (hsum i k) measurable_const) i k i ?_)
    intro α r hr r' hr'
    simp only [Set.mem_ofPred_eq, e1] at hr hr'
    linarith
  have h3 : ∀ᵐ α : I → A → I → ℝ, ∀ i a b, a ≠ b →
      ¬ (α i a i ≠ 0 ∧ α i a i * ∑ j, α i b j = α i b i * ∑ j, α i a j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    obtain ⟨j, hj⟩ := exists_ne i
    have hm : MeasurableSet {α : I → A → I → ℝ |
        α i a i ≠ 0 ∧ α i a i * ∑ j, α i b j = α i b i * ∑ j, α i a j} :=
      (measurableSet_eq_fun (hmeas i a i) measurable_const).compl.inter
        (measurableSet_eq_fun ((hmeas i a i).mul (hsum i b)) ((hmeas i b i).mul (hsum i a)))
    refine (measure_eq_zero_iff_ae_notMem.1
      (interdependent_weights_null hm i b j ?_)).mono fun α h _ => h
    intro α r hr r' hr'
    have hr1 := hr.1
    have hr2 := hr.2
    have hr3 := hr'.2
    rw [e1] at hr2 hr3
    simp only [update_self, update_of_ne hab, update_of_ne hj.symm] at hr1 hr2 hr3
    exact add_right_cancel (mul_left_cancel₀ hr1 (hr2.trans hr3.symm))
  filter_upwards [h1, h2, h3] with α ha hb hc
  refine ⟨ha, hb, fun i a b hab h => hc i a b hab ⟨ha i a i, ?_⟩⟩
  rw [div_eq_div_iff (ha i b i) (hb i b)] at h
  rw [h, mul_comm]

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Instances of the impossibility result

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-160), with two
alternatives, uniformly distributed signals and explicit weights.

* `interdependentUniform_prior`: the uniform distribution on the cube satisfies the assumptions on
  the signals.
* `proposition_9_1_instance_two`: two agents. All assumptions of `proposition_9_1_positive` and of
  `proposition_9_1_local` hold, and a first best rule exists.
* `proposition_9_1_instance_three`: three agents. The first condition of Proposition 9.1, for all
  first best rules, all agents and all signals of the closed cube, holds as printed, and the second
  one as well.

If each signal has the weight 4 in the welfare function, the interim probability of the first
alternative is a function of the difference `x 0 - x 1` of the signals of an agent, and its
derivative is the probability of an interval (`interdependent_uniform_interim`).
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

/-- The uniform distribution on the cube `[0, 1]^A`. -/
noncomputable def interdependentUniform (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  volume.restrict (interdependentCube A)

theorem interdependentUniform_eq_pi (A : Type*) [Fintype A] :
    interdependentUniform A = Measure.pi fun _ : A => volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [interdependentUniform, interdependentCube_eq_pi, volume_pi, Measure.restrict_pi_pi]

theorem interdependentUniform_prob (A : Type*) [Fintype A] :
    IsProbabilityMeasure (interdependentUniform A) := by
  refine ⟨?_⟩
  rw [interdependentUniform_eq_pi, Measure.pi_univ]
  simp

/-- The assumptions on the signals are satisfied by the uniform distribution. -/
theorem interdependentUniform_prior (I A : Type*) [Fintype A] :
    IsInterdependentPrior fun _ : I => interdependentUniform A := by
  refine ⟨fun _ => interdependentUniform_prob A,
    fun _ => ⟨fun _ => 1, measurable_const, fun _ _ => one_pos, ?_⟩⟩
  · rw [show (fun _ : A → ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]
    rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The part of the welfare difference between the two alternatives which comes from agents other
than `i`, without the first signal of agent `j`. -/
def interdependentGap (i j : I) (θ : I → Fin 2 → ℝ) : ℝ :=
  ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) - θ j 0

theorem interdependentGap_continuous (i j : I) : Continuous (interdependentGap i j) := by
  unfold interdependentGap
  fun_prop

theorem interdependentGap_update {i j : I} (hij : j ≠ i) (θ : I → Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    interdependentGap i j (update θ j y) =
      ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1) - y 1 := by
  unfold interdependentGap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), update_self]
  have : ∑ m ∈ (Finset.univ.erase i).erase j, (update θ j y m 0 - update θ j y m 1) =
      ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1) :=
    Finset.sum_congr rfl fun m hm => by rw [update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [this]
  ring

/-- The gap has no atoms. -/
theorem interdependentGap_ae_ne {i j : I} (hij : j ≠ i) (c : ℝ) :
    ∀ᵐ θ ∂Measure.pi fun _ : I => interdependentUniform (Fin 2), interdependentGap i j θ ≠ c := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have h : Measure.pi (fun _ : I => interdependentUniform (Fin 2))
      {θ | interdependentGap i j θ = c} = 0 := by
    refine interdependent_pi_null _ (measurableSet_eq_fun
      (interdependentGap_continuous i j).measurable measurable_const) j fun θ => hμ.null j ?_
    refine measure_mono_null ?_ (interdependent_hyperplane_null (A := Fin 2) (u := 0) (v := 1)
      (C := c - ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1)) (a := 0) (k := 1)
      (by decide) (Or.inr one_ne_zero))
    intro y hy
    simp only [Set.mem_ofPred_eq, interdependentGap_update hij] at hy ⊢
    linarith
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- The probability that the first alternative has the higher welfare, if the own signals of agent
`i` differ by `r`: one of the other signals has been integrated out. -/
noncomputable def interdependentGapProb (i j : I) (r : ℝ) : ℝ :=
  ∫ θ, max 0 (min 1 (1 + r + interdependentGap i j θ))
    ∂Measure.pi fun _ : I => interdependentUniform (Fin 2)

theorem interdependentGapProb_eq {i j : I} (hij : j ≠ i) (r : ℝ) :
    (Measure.pi fun _ : I => interdependentUniform (Fin 2)).real
      {θ | 0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)} = interdependentGapProb i j r := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hcont : Continuous fun θ : I → Fin 2 → ℝ =>
      r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := by fun_prop
  have hN : MeasurableSet {θ : I → Fin 2 → ℝ |
      0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)} :=
    measurableSet_lt measurable_const hcont.measurable
  have hF : Measurable fun θ : I → Fin 2 → ℝ =>
      ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j θ))) := by
    have := (interdependentGap_continuous i j).measurable
    fun_prop
  have hI : Measurable ({θ : I → Fin 2 → ℝ |
      0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator fun _ => (1 : ENNReal)) :=
    measurable_const.indicator hN
  have key := lintegral_eq_of_lmarginal_eq
    (μ := fun _ : I => interdependentUniform (Fin 2)) {j} hI hF (by
      rw [lmarginal_singleton, lmarginal_singleton]
      funext θ
      rw [interdependentUniform_eq_pi]
      let c : ℝ := ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1)
      have e1 : ∀ y : Fin 2 → ℝ,
          r + ∑ m ∈ Finset.univ.erase i, (update θ j y m 0 - update θ j y m 1) =
            r + c + y 0 - y 1 := by
        intro y
        have := interdependentGap_update hij θ y
        unfold interdependentGap at this
        rw [update_self] at this
        linarith
      have e2 : ∀ y : Fin 2 → ℝ, 1 + r + interdependentGap i j (update θ j y) =
          1 + r + c - y 1 := by
        intro y
        rw [interdependentGap_update hij]
        ring
      have hI' : Measurable fun y : Fin 2 → ℝ => {θ : I → Fin 2 → ℝ |
          0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator
            (fun _ => (1 : ENNReal)) (update θ j y) := hI.comp (measurable_update θ)
      have hF' : Measurable fun y : Fin 2 → ℝ =>
          ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j (update θ j y)))) :=
        hF.comp (measurable_update θ)
      refine lintegral_eq_of_lmarginal_eq
        (μ := fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1)) {0} hI' hF' ?_
      rw [lmarginal_singleton, lmarginal_singleton]
      funext y
      have e3 : ∀ s : ℝ, {θ : I → Fin 2 → ℝ |
          0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator
            (fun _ => (1 : ENNReal)) (update θ j (update y 0 s)) =
          (Set.Ioi (y 1 - r - c)).indicator (fun _ => 1) s := by
        intro s
        have h1 : update y 0 s 0 = s := update_self _ _ _
        have h2 : update y 0 s 1 = y 1 := update_of_ne (by decide) _ _
        by_cases hs : y 1 - r - c < s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (y 1 - r - c) from hs),
            Set.indicator_of_mem]
          rw [Set.mem_ofPred_eq, e1, h1, h2]
          linarith
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (y 1 - r - c) from hs),
            Set.indicator_of_notMem]
          rw [Set.mem_ofPred_eq, e1, h1, h2]
          linarith
      have e4 : ∀ s : ℝ,
          ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j
            (update θ j (update y 0 s))))) = ENNReal.ofReal (max 0 (min 1 (1 + r + c - y 1))) := by
        intro s
        rw [e2, update_of_ne (by decide)]
      simp only [e3, e4]
      rw [lintegral_indicator_const measurableSet_Ioi, one_mul, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
        Measure.restrict_apply measurableSet_Ioi]
      have e5 : 1 + r + c - y 1 = 1 - (y 1 - r - c) := by ring
      rw [e5]
      generalize y 1 - r - c = d
      rcases le_or_gt 0 d with hd | hd
      · have : Set.Ioi d ∩ Set.Icc 0 1 = Set.Ioc d 1 := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd.trans h.1.le, h.2⟩⟩
        rw [this, Real.volume_Ioc, min_eq_right (by linarith)]
        rcases le_total 0 (1 - d) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · have : Set.Ioi d ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
          Set.inter_eq_right.2 fun s hs => hd.trans_le hs.1
        rw [this, Real.volume_Icc, min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero])
  rw [lintegral_indicator_const hN, one_mul] at key
  rw [measureReal_def, key, interdependentGapProb, integral_eq_lintegral_of_nonneg_ae
    (f := fun θ => max 0 (min 1 (1 + r + interdependentGap i j θ)))
    (Filter.Eventually.of_forall fun θ => le_max_left _ _)]
  have := (interdependentGap_continuous i j).measurable
  exact Measurable.aestronglyMeasurable (by fun_prop)

/-- If some interior profile has a gap in the interval `(-1 - r, -r)`, the probability
`interdependentGapProb` has a positive derivative at `r`. -/
theorem interdependentGapProb_hasDerivAt {i j : I} (hij : j ≠ i) {r : ℝ} {ω : I → Fin 2 → ℝ}
    (hω : ∀ m k, ω m k ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : interdependentGap i j ω ∈ Set.Ioo (-1 - r) (-r)) :
    ∃ g, 0 < g ∧ HasDerivAt (interdependentGapProb i j) g r := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  let P := Measure.pi fun _ : I => interdependentUniform (Fin 2)
  let S : Set (I → Fin 2 → ℝ) := interdependentGap i j ⁻¹' Set.Ioo (-1 - r) (-r)
  have hS : IsOpen S := isOpen_Ioo.preimage (interdependentGap_continuous i j)
  have hgm := (interdependentGap_continuous i j).measurable
  have hbd : ∀ z : ℝ, |max 0 (min 1 z)| ≤ 1 := fun z => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hint : ∀ r', Integrable (fun θ => max 0 (min 1 (1 + r' + interdependentGap i j θ))) P :=
    fun r' => Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun θ => hbd _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (𝕜 := ℝ) (x₀ := r)
    (F := fun r' θ => max 0 (min 1 (1 + r' + interdependentGap i j θ)))
    (F' := S.indicator fun _ => (1 : ℝ)) (bound := fun _ => 1) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun r' => (hint r').aestronglyMeasurable) (hint r)
    (measurable_const.indicator hS.measurableSet).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have h1 : |max 0 (min 1 (1 + x + interdependentGap i j θ)) -
          max 0 (min 1 (1 + y + interdependentGap i j θ))| ≤ |x - y| := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero]
        refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
        rw [sub_self, abs_zero]
        refine max_le (abs_nonneg _) (le_of_eq ?_)
        congr 1
        ring
      simpa [Real.dist_eq] using h1)
    (integrable_const _) (by
      filter_upwards [interdependentGap_ae_ne hij (-1 - r), interdependentGap_ae_ne hij (-r)]
        with θ h1 h2
      have hline : HasDerivAt (fun r' : ℝ => 1 + r' + interdependentGap i j θ) 1 r := by
        simpa using ((hasDerivAt_id r).const_add 1).add_const (interdependentGap i j θ)
      have hc : ContinuousAt (fun r' : ℝ => 1 + r' + interdependentGap i j θ) r :=
        hline.continuousAt
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · rw [Set.indicator_of_notMem fun h : θ ∈ S => absurd h.1 h1.asymm]
        refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (gt_mem_nhds
          (show 1 + r + interdependentGap i j θ < 0 by linarith))] with r' hr'
        exact max_eq_left ((min_le_right _ _).trans hr'.le)
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · rw [Set.indicator_of_mem (show θ ∈ S from ⟨h1, h2⟩)]
        refine hline.congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (gt_mem_nhds
          (show 1 + r + interdependentGap i j θ < 1 by linarith)), hc.eventually (lt_mem_nhds
          (show 0 < 1 + r + interdependentGap i j θ by linarith))] with r' hr' hr''
        rw [min_eq_right hr'.le, max_eq_right hr''.le]
      · rw [Set.indicator_of_notMem fun h : θ ∈ S => absurd h.2 h2.asymm]
        refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (lt_mem_nhds
          (show 1 < 1 + r + interdependentGap i j θ by linarith))] with r' hr'
        rw [min_eq_left hr'.le, max_eq_right zero_le_one])
  refine ⟨_, ?_, hder.2⟩
  rw [integral_indicator_const _ hS.measurableSet, smul_eq_mul, mul_one]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  obtain ⟨U, hU, hUS⟩ := isOpen_pi_iff'.1 hS ω hgap
  refine (lt_of_lt_of_le ?_ (measure_mono hUS)).ne'
  change 0 < Measure.pi _ _
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun m _ =>
    (hμ.pos m (hU m).1 (hU m).2 (hω m)).ne')

/-- The interim probabilities of every first best rule if every signal has the weight 4 in the
welfare function and the signals are uniformly distributed. -/
theorem interdependent_uniform_interim {α : I → Fin 2 → I → ℝ}
    (hs : ∀ j k, interdependentWeight α j k = 4) {q : (I → Fin 2 → ℝ) → Fin 2 → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i)
    {x : Fin 2 → ℝ} (hx : x ∈ interdependentCube (Fin 2)) :
    interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 0 =
        interdependentGapProb i j (x 0 - x 1) ∧
      interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 1 =
        1 - interdependentGapProb i j (x 0 - x 1) := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have h0 : interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 0 =
      interdependentGapProb i j (x 0 - x 1) := by
    let N : Set (I → Fin 2 → ℝ) :=
      {θ | 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}
    have hN : MeasurableSet N := by
      have hc : Continuous fun θ : I → Fin 2 → ℝ =>
        x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := by fun_prop
      exact measurableSet_lt measurable_const hc.measurable
    have hW : ∀ θ : I → Fin 2 → ℝ, interdependentWelfare α 0 (update θ i x) -
        interdependentWelfare α 1 (update θ i x) =
          4 * (x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)) := by
      intro θ
      rw [interdependentWelfare_eq, interdependentWelfare_eq, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, hs, hs, mul_add,
        Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [update_of_ne (Finset.ne_of_mem_erase hm), hs, hs]
        ring
    rw [← interdependentGapProb_eq hij, ← integral_indicator_one hN]
    refine integral_congr_ae ?_
    filter_upwards [interdependentProfile_ae hμ.ae_mem, interdependent_tie_null (α := α) hμ hij
      (show (0 : Fin 2) ≠ 1 by decide) (Or.inl (by rw [hs]; norm_num)) x] with θ hθ hne
    have hθ' := interdependentProfile_update hθ i hx
    have hsum := hq.sum_one _ hθ'
    rw [Fin.sum_univ_two] at hsum
    have h1 := hq.nonneg _ hθ' 0
    have h2 := hq.nonneg _ hθ' 1
    by_cases hmem : θ ∈ N
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hmem' : 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := hmem
      have h3 : q (update θ i x) 1 = 0 := by
        by_contra h
        have h4 := hf _ hθ' 1 (lt_of_le_of_ne h2 (Ne.symm h)) 0
        linarith [hW θ]
      linarith
    · rw [Set.indicator_of_notMem hmem]
      have hmem' : ¬ 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := hmem
      by_contra h
      have h4 := hf _ hθ' 0 (lt_of_le_of_ne h1 (Ne.symm h)) 1
      exact hne (by linarith [hW θ])
  refine ⟨h0, ?_⟩
  rw [← h0, eq_sub_iff_add_eq]
  unfold interdependentProb
  rw [← integral_add (interdependentProb_integrable hμ.ae_mem hq i hx 1)
    (interdependentProb_integrable hμ.ae_mem hq i hx 0)]
  rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
  · simp
  · filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
    have hsum := hq.sum_one _ (interdependentProfile_update hθ i hx)
    rw [Fin.sum_univ_two] at hsum
    linarith

/-- The derivatives of the interim probabilities, on the closed cube. -/
theorem interdependent_uniform_fderiv {α : I → Fin 2 → I → ℝ}
    (hs : ∀ j k, interdependentWeight α j k = 4) {q : (I → Fin 2 → ℝ) → Fin 2 → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i)
    {x : Fin 2 → ℝ} (hx : x ∈ interdependentCube (Fin 2)) {ω : I → Fin 2 → ℝ}
    (hω : ∀ m k, ω m k ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : interdependentGap i j ω ∈ Set.Ioo (-1 - (x 0 - x 1)) (-(x 0 - x 1))) (a : Fin 2) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt
      (fun y => interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i y a) L
        (interdependentCube (Fin 2)) x := by
  obtain ⟨g, hg, hd⟩ := interdependentGapProb_hasDerivAt hij hω hgap
  let D : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1
  have hD : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 - y 1) D x := D.hasFDerivAt
  have h0 := hd.comp_hasFDerivAt x hD
  have hb : ∀ b, (g • D) (Pi.single b 1) ≠ 0 := by
    intro b
    fin_cases b <;> simp [D, hg.ne']
  fin_cases a
  · exact ⟨g • D, hb, h0.hasFDerivWithinAt.congr
      (fun y hy => (interdependent_uniform_interim hs hq hf hij hy).1)
      (interdependent_uniform_interim hs hq hf hij hx).1⟩
  · refine ⟨-(g • D), fun b => by simpa using hb b, ?_⟩
    exact (h0.const_sub 1).hasFDerivWithinAt.congr
      (fun y hy => (interdependent_uniform_interim hs hq hf hij hy).2)
      (interdependent_uniform_interim hs hq hf hij hx).2

/-- Weights for two agents and two alternatives: the signal of agent 1 about the first alternative
has the weights `3, 1`, the one about the second alternative `1, 3`; all weights of the signals of
agent 2 are `2`. -/
def interdependentWeightsTwo : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![3, 1], ![1, 3]], ![![2, 2], ![2, 2]]]

/-- **An instance of the impossibility result with two agents** (Börgers, pp. 158-160): uniformly
distributed signals and the weights `interdependentWeightsTwo`. First best rules exist, the interim
probability of agent 1 is differentiable at the type `(1/2, 1/2)` with partial derivatives that are
not zero, and no first best mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_instance_two :
    IsInterdependentPrior (fun _ : Fin 2 => interdependentUniform (Fin 2)) ∧
    (∃ q, IsInterdependentRule q ∧ IsInterdependentFirstBest interdependentWeightsTwo q) ∧
    ∀ q, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsTwo q →
      (∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt
        (fun y => interdependentProb (fun _ : Fin 2 => interdependentUniform (Fin 2)) q 0 y 0) L
          (interdependentCube (Fin 2)) (fun _ => 1 / 2)) ∧
      ∀ t, IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t →
        ¬ IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
          interdependentWeightsTwo q t := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hs : ∀ j k, interdependentWeight interdependentWeightsTwo j k = 4 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [interdependentWeight, interdependentWeightsTwo, Fin.sum_univ_two]
  refine ⟨hμ, ?_, fun q hq hf => ⟨?_, fun t ht => ?_⟩⟩
  · obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest interdependentWeightsTwo
    exact ⟨q, hq, hf⟩
  · have e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    refine interdependent_uniform_fderiv hs hq hf (j := 1) (by decide)
      (fun _ => ⟨by norm_num, by norm_num⟩) (ω := fun _ _ => 1 / 2)
      (fun _ _ => ⟨by norm_num, by norm_num⟩) ?_ 0
    simp only [interdependentGap, e, Finset.sum_singleton]
    norm_num
  · refine proposition_9_1_positive hμ (fun j k => ?_) (i := 0) (a := 0) (b := 1) ?_ hq hf ht
    · have := hs j k
      unfold interdependentWeight at this
      rw [this]
      norm_num
    · have h0 := hs 0 0
      have h1 := hs 0 1
      unfold interdependentWeight at h0 h1
      rw [h0, h1]
      norm_num [interdependentWeightsTwo]

/-- Weights for three agents and two alternatives: the signal of agent 1 about the first alternative
has the weights `2, 1, 1`, all other signals have the weights `1, 2, 1`. -/
def interdependentWeightsThree (j : Fin 3) (k : Fin 2) : Fin 3 → ℝ :=
  if j = 0 ∧ k = 0 then ![2, 1, 1] else ![1, 2, 1]

/-- **An instance of Proposition 9.1 as printed** (Börgers, pp. 159-160): three agents, two
alternatives, uniformly distributed signals and the weights `interdependentWeightsThree`. All
weights are different from zero, the interim probabilities of every first best rule are
differentiable with partial derivatives that are never zero, for every agent and every signal in the
closed cube, and the relative weights of agent 1 differ from those of the welfare function.
Therefore no first best mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_instance_three :
    (∀ j k i, interdependentWeightsThree j k i ≠ 0) ∧
    (∃ q, IsInterdependentRule q ∧ IsInterdependentFirstBest interdependentWeightsThree q) ∧
    (∀ q, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsThree q →
      ∀ (i : Fin 3) (a : Fin 2), DifferentiableOn ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) ∧
        ∀ b, ∀ x ∈ interdependentCube (Fin 2), fderivWithin ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) x (Pi.single b 1) ≠ 0) ∧
    (∃ (i : Fin 3) (a b : Fin 2),
      interdependentWeightsThree i a i / interdependentWeightsThree i b i ≠
        (∑ j, interdependentWeightsThree i a j) / ∑ j, interdependentWeightsThree i b j) ∧
    ∀ q t, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsThree q →
      IsInterdependentTransfer (fun _ : Fin 3 => interdependentUniform (Fin 2)) t →
        ¬ IsInterdependentBIC (fun _ : Fin 3 => interdependentUniform (Fin 2))
          interdependentWeightsThree q t := by
  have hμ := interdependentUniform_prior (Fin 3) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hα : ∀ j k i, interdependentWeightsThree j k i ≠ 0 := by
    intro j k i
    unfold interdependentWeightsThree
    split_ifs <;> fin_cases i <;> norm_num
  have hs : ∀ j k, interdependentWeight interdependentWeightsThree j k = 4 := by
    intro j k
    unfold interdependentWeight interdependentWeightsThree
    split_ifs <;> norm_num [Fin.sum_univ_three]
  have hreg : ∀ q, IsInterdependentRule q →
      IsInterdependentFirstBest interdependentWeightsThree q →
      ∀ (i : Fin 3) (a : Fin 2), DifferentiableOn ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) ∧
        ∀ b, ∀ x ∈ interdependentCube (Fin 2), fderivWithin ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) x (Pi.single b 1) ≠ 0 := by
    intro q hq hf i a
    have key : ∀ x ∈ interdependentCube (Fin 2), ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ,
        (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt (fun y =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i y a) L
            (interdependentCube (Fin 2)) x := by
      intro x hx
      have h0 := hx 0
      have h1 := hx 1
      have hj : i + 1 ≠ i := by fin_cases i <;> decide
      have hl : i + 2 ≠ i := by fin_cases i <;> decide
      have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have e : Finset.univ.erase i = {i + 1, i + 2} := by fin_cases i <;> decide
      let z : ℝ := -(x 0 - x 1) - 1 / 2
      have hz1 : -3 / 2 ≤ z := by
        change -3 / 2 ≤ -(x 0 - x 1) - 1 / 2
        linarith [h0.2, h1.1]
      have hz2 : z ≤ 1 / 2 := by
        change -(x 0 - x 1) - 1 / 2 ≤ 1 / 2
        linarith [h0.1, h1.2]
      refine interdependent_uniform_fderiv hs hq hf (j := i + 1) hj hx
        (ω := fun _ k => if k = 0 then 2 / 3 + z / 3 else 1 / 3 - z / 3) ?_ ?_ a
      · intro _ k
        split_ifs <;> constructor <;> linarith
      · have hg : interdependentGap i (i + 1) (fun _ k => if k = 0 then 2 / 3 + z / 3
            else 1 / 3 - z / 3) = z := by
          rw [interdependentGap, e, Finset.sum_pair hjl]
          simp only [↓reduceIte, one_ne_zero]
          ring
        rw [hg]
        constructor
        · change _ < -(x 0 - x 1) - 1 / 2
          linarith
        · change -(x 0 - x 1) - 1 / 2 < _
          linarith
    have huniq : UniqueDiffOn ℝ (interdependentCube (Fin 2)) := by
      rw [interdependentCube_eq_pi]
      exact UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Icc_zero_one
    refine ⟨fun x hx => ?_, fun b x hx => ?_⟩
    · obtain ⟨L, -, hL⟩ := key x hx
      exact hL.differentiableWithinAt
    · obtain ⟨L, hLb, hL⟩ := key x hx
      rw [hL.fderivWithin (huniq x hx)]
      exact hLb b
  have hw : ∃ (i : Fin 3) (a b : Fin 2),
      interdependentWeightsThree i a i / interdependentWeightsThree i b i ≠
        (∑ j, interdependentWeightsThree i a j) / ∑ j, interdependentWeightsThree i b j := by
    refine ⟨0, 0, 1, ?_⟩
    have h0 := hs 0 0
    have h1 := hs 0 1
    unfold interdependentWeight at h0 h1
    rw [h0, h1]
    norm_num [interdependentWeightsThree]
  refine ⟨hα, ?_, hreg, hw, fun q t hq hf ht =>
    proposition_9_1 hμ.ae_mem hα hreg hw hq hf ht⟩
  obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest interdependentWeightsThree
  exact ⟨q, hq, hf⟩

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# When the first condition of Proposition 9.1 can hold

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 159-160). The first
condition of Proposition 9.1 says that for every first best rule the interim probabilities are
differentiable and have partial derivatives which are not zero, for all agents, alternatives and
signals of the closed cube.

* `claim_9_3_condition_single_agent`: with one agent the condition holds for no weights.
* `claim_9_3_condition_two_agents`: with two agents and bounded densities it holds for no weights,
  for any number (at least two) of alternatives. At one corner of the cube of one of the agents some
  alternative is chosen with probability zero, and this probability is of second order close to the
  corner.

Hence the condition as printed needs at least three agents, for which it can be satisfied
(`proposition_9_1_instance_three`), and the local version `proposition_9_1_local` or the version
`proposition_9_1_primitive` is needed for two agents.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A] [Fintype I] [DecidableEq I]

/-- The first condition of Proposition 9.1 (Börgers, p. 159): the interim probabilities of every
first best rule are differentiable, with partial derivatives that are never zero. -/
def InterdependentCondition [DecidableEq A] (μ : I → Measure (A → ℝ)) (α : I → A → I → ℝ) : Prop :=
  ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
    DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
      ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
        (interdependentCube A) x (Pi.single b 1) ≠ 0

/-- With a single agent the first condition of Proposition 9.1 fails for all weights: the interim
probabilities of a deterministic first best rule are zero or one, so that they are constant if they
are continuous. -/
theorem claim_9_3_condition_single_agent [DecidableEq A] [Nonempty A] [Subsingleton I] (i : I)
    (μ : I → Measure (A → ℝ)) [∀ i, IsProbabilityMeasure (μ i)] (α : I → A → I → ℝ) :
    ¬ InterdependentCondition μ α := by
  intro h
  obtain ⟨q, hq, hf, hdet⟩ := exists_interdependentFirstBest α
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨hd, hne⟩ := h q hq hf i a
  have hval : ∀ x, interdependentProb μ q i x a = q (fun _ => x) a := by
    intro x
    have e : ∀ θ : I → A → ℝ, update θ i x = fun _ => x := by
      intro θ
      funext j
      rw [Subsingleton.elim j i, update_self]
    simp only [interdependentProb, e]
    simp
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  have hconst : ∀ x ∈ interdependentCube A,
      interdependentProb μ q i x a = interdependentProb μ q i 0 a := by
    intro x hx
    refine interdependentCube_convex.isPreconnected.constant_of_mapsTo
      (T := ({0, 1} : Set ℝ)) (Set.toFinite _).isDiscrete hd.continuousOn (fun y _ => ?_) hx h0
    change interdependentProb μ q i y a ∈ ({0, 1} : Set ℝ)
    rw [hval]
    exact hdet _ a
  refine hne a 0 h0 ?_
  rw [fderivWithin_congr hconst rfl, fderivWithin_const_apply]
  rfl

/-- One of two agents, at a corner of his cube. If the range of welfare differences which come from
agent `j` is not larger than what agent `i` can produce, then at the corner the probability of `b`
is zero and has the derivative zero in direction `a`. -/
theorem interdependent_corner [DecidableEq A] {μ : I → Measure (A → ℝ)}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q)
    (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i) (hI : ∀ m, m = i ∨ m = j)
    {M : ℝ} (hM : ∀ s : Set (A → ℝ), (μ j).real s ≤ M * volume.real s) {a b : A} (hab : a ≠ b)
    (hja : interdependentWeight α j a ≠ 0) (hjb : interdependentWeight α j b ≠ 0)
    (hgap : max 0 (interdependentWeight α j b) - min 0 (interdependentWeight α j a) ≤
      max 0 (interdependentWeight α i a) - min 0 (interdependentWeight α i b)) :
    ∃ x ∈ interdependentCube A, ∀ L : (A → ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => interdependentProb μ q i y b) L (interdependentCube A) x →
        L (Pi.single a 1) = 0 := by
  let s := interdependentWeight α
  -- the corner at which `a` is as good as possible and `b` as bad as possible
  let x₀ : A → ℝ := fun k => if k = a then (if 0 < s i a then 1 else 0) else
    if k = b then (if 0 < s i b then 0 else 1) else 0
  have hx₀ : x₀ ∈ interdependentCube A := by
    intro k
    simp only [x₀]
    split_ifs <;> constructor <;> norm_num
  have hsa : s i a * x₀ a = max 0 (s i a) := by
    simp only [x₀, ↓reduceIte]
    split_ifs with h
    · rw [mul_one, max_eq_right h.le]
    · rw [mul_zero, max_eq_left (not_lt.1 h)]
  have hsb : s i b * x₀ b = min 0 (s i b) := by
    simp only [x₀, hab.symm, ↓reduceIte]
    split_ifs with h
    · rw [mul_zero, min_eq_left h.le]
    · rw [mul_one, min_eq_right (not_lt.1 h)]
  refine ⟨x₀, hx₀, fun L hL => ?_⟩
  -- the corner of the cube of agent `j` which is the most favourable one for `b`
  let eb : ℝ := if 0 < s j b then 1 else 0
  let ea : ℝ := if 0 < s j a then 0 else 1
  have hja' : 0 < |s j a| := abs_pos.2 hja
  have hjb' : 0 < |s j b| := abs_pos.2 hjb
  let K : ℝ := |s i a| / |s j a| + |s i a| / |s j b|
  have hK0 : 0 ≤ K := by positivity
  have hdist : ∀ y ∈ interdependentCube A, ∀ h : ℝ, 0 ≤ h →
      s i a * x₀ a - |s i a| * h + s j a * y a ≤ s i b * x₀ b + s j b * y b →
        |y a - ea| ≤ K * h ∧ |y b - eb| ≤ K * h := by
    intro y hy h hh hle
    have e1 : s j a * y a - min 0 (s j a) = |s j a| * |y a - ea| := by
      simp only [ea]
      have h1 := hy a
      split_ifs with h0
      · rw [min_eq_left h0.le, abs_of_pos h0, sub_zero, sub_zero, abs_of_nonneg h1.1]
      · rw [min_eq_right (not_lt.1 h0), abs_of_nonpos (not_lt.1 h0),
          abs_of_nonpos (by linarith [h1.2])]
        ring
    have e2 : max 0 (s j b) - s j b * y b = |s j b| * |y b - eb| := by
      simp only [eb]
      have h1 := hy b
      split_ifs with h0
      · rw [max_eq_right h0.le, abs_of_pos h0, abs_of_nonpos (by linarith [h1.2])]
        ring
      · rw [max_eq_left (not_lt.1 h0), abs_of_nonpos (not_lt.1 h0), sub_zero,
          abs_of_nonneg h1.1]
        ring
    have hgap' : max 0 (s j b) - min 0 (s j a) ≤ max 0 (s i a) - min 0 (s i b) := hgap
    rw [hsa, hsb] at hle
    have e3 : |s j a| * |y a - ea| + |s j b| * |y b - eb| ≤ |s i a| * h := by
      rw [← e1, ← e2]
      linarith
    have n1 : 0 ≤ |s j a| * |y a - ea| := by positivity
    have n2 : 0 ≤ |s j b| * |y b - eb| := by positivity
    have n3 : 0 ≤ |s i a| / |s j a| * h := by positivity
    have n4 : 0 ≤ |s i a| / |s j b| * h := by positivity
    constructor
    · have : |y a - ea| ≤ |s i a| / |s j a| * h := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hja']
        linarith
      simp only [K, add_mul]
      linarith
    · have : |y b - eb| ≤ |s i a| / |s j b| * h := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hjb']
        linarith
      simp only [K, add_mul]
      linarith
  -- the probability of `b` close to the corner
  have hQ : ∀ (x : A → ℝ), x ∈ interdependentCube A → ∀ h : ℝ, 0 ≤ h →
      s i a * x₀ a - |s i a| * h ≤ s i a * x a → x b = x₀ b →
        0 ≤ interdependentProb μ q i x b ∧
          interdependentProb μ q i x b ≤ M * (2 * (K * h)) ^ 2 := by
    intro x hx h hh hxa hxb
    let E : Set (A → ℝ) := Set.univ.pi fun k =>
      if k = a then Set.Icc (ea - K * h) (ea + K * h) else
        if k = b then Set.Icc (eb - K * h) (eb + K * h) else Set.Icc 0 1
    have hE : MeasurableSet E := MeasurableSet.univ_pi fun k => by
      split_ifs <;> exact measurableSet_Icc
    have hvol : volume.real E = (2 * (K * h)) ^ 2 := by
      have hKh : 0 ≤ K * h := mul_nonneg hK0 hh
      rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.prod_eq_one]
      · simp only [↓reduceIte, hab.symm, Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring
      · intro k hk
        have h1 := Finset.ne_of_mem_erase hk
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [h1, h2]
    have hmem : ∀ θ, IsInterdependentProfile θ → 0 < q (update θ i x) b → θ j ∈ E := by
      intro θ hθ hpos
      have h1 := hf _ (interdependentProfile_update hθ i hx) b hpos a
      have hW : ∀ k, interdependentWelfare α k (update θ i x) = s i k * x k + s j k * θ j k := by
        intro k
        rw [interdependentWelfare_eq]
        have e : (Finset.univ : Finset I) = {i, j} := by
          ext m
          simpa using hI m
        rw [e, Finset.sum_pair hij.symm, update_self, update_of_ne hij]
      rw [hW, hW, hxb] at h1
      obtain ⟨h2, h3⟩ := hdist (θ j) (hθ j) h hh (by linarith)
      rw [abs_le] at h2 h3
      refine Set.mem_univ_pi.2 fun k => ?_
      split_ifs with hka hkb
      · rw [hka]
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [hkb]
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
      · exact hθ j k
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [interdependentProfile_ae hμ] with θ hθ
      exact hq.nonneg _ (interdependentProfile_update hθ i hx) b
    · have hpre : MeasurableSet ((fun θ : I → A → ℝ => θ j) ⁻¹' E) := measurable_pi_apply j hE
      calc interdependentProb μ q i x b
          ≤ ∫ θ, ((fun θ : I → A → ℝ => θ j) ⁻¹' E).indicator 1 θ ∂Measure.pi μ := by
            refine integral_mono_ae (interdependentProb_integrable hμ hq i hx b)
              ((integrable_const (1 : ℝ)).indicator hpre) ?_
            filter_upwards [interdependentProfile_ae hμ] with θ hθ
            have hθ' := interdependentProfile_update hθ i hx
            by_cases hθE : θ ∈ (fun θ : I → A → ℝ => θ j) ⁻¹' E
            · rw [Set.indicator_of_mem hθE]
              exact hq.le_one hθ' b
            · rw [Set.indicator_of_notMem hθE]
              exact not_lt.1 fun h' => hθE (hmem θ hθ h')
        _ = (μ j).real E := by
            rw [integral_indicator_one hpre, measureReal_def, measureReal_def,
              (measurePreserving_eval μ j).measure_preimage hE.nullMeasurableSet]
        _ ≤ M * (2 * (K * h)) ^ 2 := (hM E).trans_eq (by rw [hvol])
  -- the derivative in direction `a`
  by_contra hD
  have hD' : 0 < |L (Pi.single a 1)| := abs_pos.2 hD
  have h1 := (Asymptotics.isLittleO_iff.1 (hasFDerivWithinAt_iff_isLittleO.1 hL))
    (show 0 < |L (Pi.single a 1)| / 2 by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  have hM0 : 0 ≤ M := by
    have h2 := (measureReal_nonneg (μ := μ j) (s := interdependentCube A)).trans (hM _)
    have h3 : volume.real (interdependentCube A) = 1 := by
      rw [interdependentCube_eq_pi, measureReal_def, volume_pi_pi]
      simp
    rwa [h3, mul_one] at h2
  let B : ℝ := M * (2 * K) ^ 2
  have hB : 0 ≤ B := by positivity
  let h : ℝ := min (min (δ / 2) 1) (|L (Pi.single a 1)| / (4 * (B + 1)))
  have hh : 0 < h := by positivity
  have hhδ : h < δ := by
    have : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hhB : B * h < |L (Pi.single a 1)| / 2 := by
    have h2 : h ≤ |L (Pi.single a 1)| / (4 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  let σ : ℝ := if 0 < s i a then -1 else 1
  have hσ : |σ| = 1 := by
    simp only [σ]
    split_ifs <;> simp
  let x := update x₀ a (x₀ a + σ * h)
  have hx : x ∈ interdependentCube A := by
    refine interdependentCube_update hx₀ a ?_
    simp only [x₀, σ, ↓reduceIte]
    split_ifs <;> constructor <;> linarith
  have hsub : x - x₀ = (σ * h) • (Pi.single a 1 : A → ℝ) := by
    funext k
    rcases eq_or_ne k a with rfl | hk
    · simp [x]
    · simp [x, hk]
  have hnorm : ‖x - x₀‖ = h := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hh, Pi.norm_single,
      norm_one, mul_one]
  have h2 := h1 ⟨by rw [Metric.mem_ball, dist_eq_norm, hnorm]; exact hhδ, hx⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at h2
  rw [hnorm, hsub, map_smul, smul_eq_mul] at h2
  have h3 := hQ x₀ hx₀ 0 le_rfl (by linarith) rfl
  have h4 := hQ x hx h hh.le (by
    simp only [x, update_self]
    have : s i a * (σ * h) = -(|s i a| * h) := by
      simp only [σ]
      split_ifs with h0
      · rw [abs_of_pos h0]
        ring
      · rw [abs_of_nonpos (not_lt.1 h0)]
        ring
    linarith) (update_of_ne hab.symm _ _)
  have h5 : interdependentProb μ q i x₀ b = 0 := by
    refine le_antisymm (h3.2.trans_eq ?_) h3.1
    ring
  rw [h5, sub_zero] at h2
  have h6 : |σ * h * L (Pi.single a 1)| = h * |L (Pi.single a 1)| := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hh]
  have h7 : |σ * h * L (Pi.single a 1)| ≤ |L (Pi.single a 1)| / 2 * h + B * h * h := by
    have e : σ * h * L (Pi.single a 1) = interdependentProb μ q i x b -
        (interdependentProb μ q i x b - σ * h * L (Pi.single a 1)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h4.1]
    have h8 : M * (2 * (K * h)) ^ 2 = B * h * h := by ring
    linarith [h4.2]
  rw [h6] at h7
  nlinarith

/-- **With two agents the first condition of Proposition 9.1 cannot hold** (Börgers, p. 159) if the
signals have bounded densities and there are at least two alternatives: whatever the weights are,
for one of the agents there are a type and two alternatives for which a partial derivative is zero,
or some interim probability is not differentiable. -/
theorem claim_9_3_condition_two_agents [DecidableEq A] [Nontrivial A] {μ : I → Measure (A → ℝ)}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {M : ℝ} (hM : ∀ i, ∀ s : Set (A → ℝ), (μ i).real s ≤ M * volume.real s)
    (hI : Fintype.card I = 2) (α : I → A → I → ℝ) : ¬ InterdependentCondition μ α := by
  intro h
  obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest α
  have hne := interdependentWeight_ne_zero hμ h hq hf
  obtain ⟨i, j, hij, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hI)
  have hI1 : ∀ m, m = i ∨ m = j := fun m => by
    have := Finset.mem_univ m
    rw [huniv] at this
    simpa using this
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rcases le_total (max 0 (interdependentWeight α j b) - min 0 (interdependentWeight α j a))
    (max 0 (interdependentWeight α i a) - min 0 (interdependentWeight α i b)) with hg | hg
  · obtain ⟨x, hx, hL⟩ := interdependent_corner hμ hq hf hij.symm hI1 (hM j) hab
      (hne j a) (hne j b) hg
    exact (h q hq hf i b).2 a x hx (hL _ ((h q hq hf i b).1 x hx).hasFDerivWithinAt)
  · obtain ⟨x, hx, hL⟩ := interdependent_corner hμ hq hf hij (fun m => (hI1 m).symm) (hM i)
      hab.symm (hne i b) (hne i a) hg
    exact (h q hq hf j a).2 b x hx (hL _ ((h q hq hf j a).1 x hx).hasFDerivWithinAt)

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# All Bayesian incentive-compatible mechanisms with interdependent values

Section 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 162), and the two
extensions of the example mentioned on p. 157. The model is that of Section 9.3, with independent
signals and utility linear in the own signal, so that the results of Chapter 5 apply to every agent
at the interim stage.

* `claim_9_4_convex`: interim expected utilities are convex functions of the type.
* `claim_9_4_determined`: they are determined by the decision rule up to a constant, and so are the
  interim expected transfers.
* `claim_9_4_implementable`: a decision rule is part of a Bayesian incentive-compatible mechanism if
  and only if for every agent the interim probabilities, multiplied by the weights of his own
  signals, are a subgradient of a convex function.
* `claim_9_2_irrelevant_component`: the impossibility result for an agent who observes a signal
  about `b` which matters for the others but not for himself, and a signal about `a` which matters
  for himself.
* `claim_9_2_no_own_relevance`: if no signal of an agent matters for his own utility, then transfers
  can make every agent indifferent between all reports, and every decision rule, also a first best
  one, is Bayesian incentive-compatible. The first extension on p. 157 is therefore false for
  agents of this kind; some part of the signal has to matter for the agent himself.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A] [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **Interim expected utilities are convex** (Börgers, p. 162). -/
theorem claim_9_4_convex (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) {t : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) (h : IsInterdependentBIC μ α q t) (i : I) :
    ConvexOn ℝ (interdependentCube A) fun x => interdependentInterim μ α q t i x x := by
  have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
  exact IncentiveCompatibility.claim_5_5_utility_convex interdependentCube_convex h1 _
    fun θ => interdependentInterim_eq hμ hq ht i θ.1 θ.2

/-- **Interim expected utilities are determined by the decision rule up to a constant** (Börgers,
p. 162): if two transfer rules make the same decision rule Bayesian incentive-compatible, then for
every agent the interim expected transfers differ by a constant, and the interim expected utilities
differ by the same constant. -/
theorem claim_9_4_determined (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) {t t' : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) (ht' : IsInterdependentTransfer μ t')
    (h : IsInterdependentBIC μ α q t) (h' : IsInterdependentBIC μ α q t') (i : I) :
    ∃ τ : ℝ, ∀ x ∈ interdependentCube A,
      ∫ θ, t' i (update θ i x) ∂Measure.pi μ = ∫ θ, t i (update θ i x) ∂Measure.pi μ + τ ∧
        interdependentInterim μ α q t' i x x = interdependentInterim μ α q t i x x - τ := by
  have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
  have h2 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht').1 h' i)
  have hconv : ∀ p : A → ℝ, ConvexOn ℝ (interdependentCube A) fun z => ∑ k, p k * z k := by
    refine fun p => ⟨interdependentCube_convex, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcont : ∀ p : A → ℝ, ContinuousOn (fun z : A → ℝ => ∑ k, p k * z k)
      (interdependentCube A) := fun p =>
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
  obtain ⟨τ, hτ⟩ := (IncentiveCompatibility.proposition_5_8 interdependentCube_convex
    (u := fun (p : A → ℝ) z => ∑ k, p k * z k) hconv hcont h1 _).1 h2
  refine ⟨τ, fun x hx => ?_⟩
  have h3 := hτ ⟨x, hx⟩
  simp only [interdependentPayment] at h3
  constructor
  · linarith
  · rw [interdependentInterim_eq hμ hq ht i x hx, interdependentInterim_eq hμ hq ht' i x hx]
    simp only [interdependentPayment]
    linarith

/-- **Characterization of the implementable decision rules** (Börgers, p. 162): a decision rule is
part of a Bayesian incentive-compatible mechanism if and only if at the interim level it generates
for every agent a subgradient of a convex function. The subgradient at the type `x` is the vector of
the interim probabilities multiplied by the weights of the own signals. -/
theorem claim_9_4_implementable (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) :
    (∃ t, IsInterdependentTransfer μ t ∧ IsInterdependentBIC μ α q t) ↔
      ∀ i, ∃ U : (A → ℝ) → ℝ, ConvexOn ℝ (interdependentCube A) U ∧
        ∀ x ∈ interdependentCube A, IncentiveCompatibility.IsSubgradientOn U (interdependentCube A)
          (fun k => α i k i * interdependentProb μ q i x k) x := by
  constructor
  · rintro ⟨t, ht, h⟩ i
    have h1 := (interdependentTruthful_iff _ _ _).1 ((interdependentBIC_iff hμ hq ht).1 h i)
    refine ⟨fun x => interdependentInterim μ α q t i x x, claim_9_4_convex hμ hq ht h i, ?_⟩
    exact fun x hx => (IncentiveCompatibility.equation_5_19 _ _ _
      fun θ => interdependentInterim_eq hμ hq ht i θ.1 θ.2).1 h1 ⟨x, hx⟩
  · intro h
    choose U _ hU using h
    -- the transfer of agent `i` depends on his own report only
    let T : I → (A → ℝ) → ℝ := fun i y => ∑ k, α i k i * interdependentProb μ q i y k * y k - U i y
    let t : I → (I → A → ℝ) → ℝ := fun i θ => T i (θ i) +
      ∑ k, ∫ θ', q (update θ' i (θ i)) k * interdependentOthers α i k θ' ∂Measure.pi μ
    have ht : IsInterdependentTransfer μ t := by
      intro i y _
      simp only [t, update_self]
      exact integrable_const _
    have hpay : ∀ i y, interdependentPayment μ α q t i y = T i y := by
      intro i y
      simp only [interdependentPayment, t, update_self]
      simp
    refine ⟨t, ht, (interdependentBIC_iff hμ hq ht).2 fun i => ?_⟩
    refine (interdependentTruthful_iff _ _ _).2 ?_
    simp only [hpay]
    exact IncentiveCompatibility.proposition_5_3_transfer
      (Θ := interdependentCube A) (fun x k => α i k i * interdependentProb μ q i x k) (U i)
      fun θ => hU i θ.1 θ.2

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Text of p. 157 (Börgers), first extension of the example: agent `i` observes a signal about `b`
which does not matter for his own utility but matters for welfare, and his signal about `a` matters
for himself. If `a` and `b` are both optimal at some interior profile at which all other
alternatives are worse, then no first best mechanism is Bayesian incentive-compatible. -/
theorem claim_9_2_irrelevant_component (hμ : IsInterdependentPrior μ) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A} (ha : α i a i ≠ 0) (hb : α i b i = 0)
    (hsb : interdependentWeight α i b ≠ 0) {ω : I → A → ℝ}
    (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b →
      (∃ j, j ≠ i ∧ (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0)) ∧
      ∃ j, j ≠ i ∧ (interdependentWeight α j b ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  refine proposition_9_1_primitive hμ hq hf ?_ hω htie htop hgen ht
  rw [hb, zero_mul]
  exact mul_ne_zero ha hsb

/-- Text of p. 157 (Börgers), a limit of the first extension of the example: if the signals of every
agent matter for the utilities of the other agents only, then every decision rule, and in particular
a first best one, is part of a Bayesian incentive-compatible mechanism. The transfers make every
agent indifferent between all reports. -/
theorem claim_9_2_no_own_relevance (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ} (hα : ∀ i k, α i k i = 0) {q : (I → A → ℝ) → A → ℝ}
    (hq : IsInterdependentRule q) :
    ∃ t, IsInterdependentTransfer μ t ∧ IsInterdependentBIC μ α q t := by
  refine (claim_9_4_implementable hμ hq).2 fun i =>
    ⟨fun _ => 0, convexOn_const 0 interdependentCube_convex, fun x _ z _ => ?_⟩
  simp [hα]

/-- The weights of an instance of `claim_9_2_no_own_relevance` and of
`claim_9_2_irrelevant_component`: two agents and two alternatives. If `c` is the weight of the
signal of agent 1 about the first alternative in his own utility, all other weights of own signals
are zero and all weights of signals for the other agent are one. -/
def interdependentWeightsForeign (c : ℝ) (j : Fin 2) (k : Fin 2) (i : Fin 2) : ℝ :=
  if j = i then (if j = 0 ∧ k = 0 then c else 0) else 1

/-- An instance for p. 157 (Börgers) with uniformly distributed signals. If no signal matters for
the agent who observes it, some first best rule is part of a Bayesian incentive-compatible
mechanism. If the signal of agent 1 about the first alternative has the weight 1 in his own utility,
no first best rule is. -/
theorem claim_9_2_extension_instance :
    (∃ q t, IsInterdependentRule q ∧
      IsInterdependentFirstBest (interdependentWeightsForeign 0) q ∧
      IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t ∧
      IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
        (interdependentWeightsForeign 0) q t) ∧
    ∀ q t, IsInterdependentRule q →
      IsInterdependentFirstBest (interdependentWeightsForeign 1) q →
      IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t →
      ¬ IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
        (interdependentWeightsForeign 1) q t := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  constructor
  · obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest (interdependentWeightsForeign 0)
    obtain ⟨t, ht, h⟩ := claim_9_2_no_own_relevance hμ.ae_mem
      (α := interdependentWeightsForeign 0) (fun i k => by simp [interdependentWeightsForeign]) hq
    exact ⟨q, t, hq, hf, ht, h⟩
  · intro q t hq hf ht
    have e : ∀ j k, interdependentWeight (interdependentWeightsForeign 1) j k =
        if j = 0 ∧ k = 0 then 2 else 1 := by
      intro j k
      fin_cases j <;> fin_cases k <;>
        norm_num [interdependentWeight, interdependentWeightsForeign, Fin.sum_univ_two]
    refine claim_9_2_irrelevant_component hμ hq hf (i := 0) (a := 0) (b := 1)
      (by norm_num [interdependentWeightsForeign]) (by norm_num [interdependentWeightsForeign])
      (by rw [e]; norm_num) (ω := fun _ k => if k = 0 then 1 / 3 else 1 / 2) ?_ ?_ ?_ ?_ ht
    · intro _ k
      split_ifs <;> constructor <;> norm_num
    · rw [interdependentWelfare_eq, interdependentWelfare_eq]
      norm_num [Fin.sum_univ_two, e]
    · intro k h0 h1
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · intro k h0 h1
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex post incentive compatibility and Groves transfers with interdependent values

Sections 9.3 and 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 158-159 and 162-163), for arbitrary sets of types and arbitrary utility functions
`u i o θ - t` which may depend on the types `θ` of all agents.

* `IsExPostIC`: for every profile of types truth-telling is optimal for each agent if the others are
  truthful. `claim_9_4_beliefs`: this holds if and only if truth-telling is a Bayesian equilibrium
  for every belief about the types of the others, also beliefs with dependent types.
* `claim_9_4_private_values`: with private values ex post incentive compatibility and dominant
  strategy incentive compatibility are the same; `claim_9_4_dominant_expost` and
  `claim_9_4_expost_not_dominant` show that with interdependent values only one direction is true.
* `claim_9_4_expost_implementable`: the characterisations of Chapter 5 apply to every agent and
  every profile of types of the other agents.
* The Groves (VCG) transfers (9.3) and (9.5): `equation_9_4`, `equation_9_6`,
  `claim_9_3_vcg_private`, `claim_9_3_vcg_misaligned` and `claim_9_3_vcg_fails`.
-/

namespace Borgers.VotingInterdependence

variable {I O : Type*} [DecidableEq I] {Θ : I → Type*}

/-- The payoff of agent `i` in the direct mechanism `(q, t)` when the types are `θ` and the reports
are `r`. With interdependent values the utility `u i o θ` depends on all types. -/
def expostPayoff (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ)
    (i : I) (θ r : ∀ j, Θ j) : ℝ := u i (q r) θ - t i r

/-- **Ex post incentive compatibility** (Börgers, p. 162): for every realization of all types each
agent finds it in his interest to report truthfully if the others are truthful. -/
def IsExPostIC (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    Prop :=
  ∀ (i : I) (θ : ∀ j, Θ j) (y : Θ i),
    expostPayoff u q t i θ (Function.update θ i y) ≤ expostPayoff u q t i θ θ

/-- Truth-telling is a dominant strategy: it is optimal for all types `θ` and for all reports `r` of
the other agents, true or false. -/
def IsExPostDominant (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    (t : I → (∀ j, Θ j) → ℝ) : Prop :=
  ∀ (i : I) (θ r : ∀ j, Θ j),
    expostPayoff u q t i θ r ≤ expostPayoff u q t i θ (Function.update r i (θ i))

omit [DecidableEq I] in
/-- Private values: the utility of an agent depends on his own type only (Börgers, p. 155). -/
def IsExPostPrivate (u : I → O → (∀ j, Θ j) → ℝ) : Prop :=
  ∀ (i : I) (o : O) (θ θ' : ∀ j, Θ j), θ i = θ' i → u i o θ = u i o θ'

/-- Dominant strategy incentive compatibility implies ex post incentive compatibility, with
interdependent values as well (Börgers, p. 162). -/
theorem claim_9_4_dominant_expost {u : I → O → (∀ j, Θ j) → ℝ} {q : (∀ j, Θ j) → O}
    {t : I → (∀ j, Θ j) → ℝ} (h : IsExPostDominant u q t) : IsExPostIC u q t := by
  intro i θ y
  have h1 := h i θ (Function.update θ i y)
  rwa [Function.update_idem, Function.update_eq_self] at h1

/-- Section 9.4 (Börgers, p. 162): with private values truth-telling is an ex post equilibrium if
and only if it is a dominant strategy. -/
theorem claim_9_4_private_values {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u)
    (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ IsExPostDominant u q t := by
  refine ⟨fun h i θ r => ?_, claim_9_4_dominant_expost⟩
  have h1 := h i (Function.update r i (θ i)) (r i)
  rw [Function.update_idem, Function.update_eq_self] at h1
  unfold expostPayoff at h1 ⊢
  rwa [hu i (q r) θ (Function.update r i (θ i)) (by rw [Function.update_self]),
    hu i (q (Function.update r i (θ i))) θ (Function.update r i (θ i))
      (by rw [Function.update_self])]

/-- With interdependent values ex post incentive compatibility does not imply that truth-telling is
a dominant strategy (Börgers, p. 162): two agents, types in `Bool`, the decision is the exclusive
or of the two reports, and both agents want the decision to agree with the true value. -/
theorem claim_9_4_expost_not_dominant :
    ∃ (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ) (q : (Fin 2 → Bool) → Bool)
      (t : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsExPostIC (Θ := fun _ => Bool) u q t ∧ ¬ IsExPostDominant (Θ := fun _ => Bool) u q t := by
  refine ⟨fun _ o θ => if o = xor (θ 0) (θ 1) then 1 else 0, fun θ => xor (θ 0) (θ 1),
    fun _ _ => 0, fun i θ y => ?_, fun h => ?_⟩
  · simp only [expostPayoff, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · have h1 := h 0 (fun _ => false) ![true, true]
    simp [expostPayoff] at h1
    norm_num at h1

/-- Section 9.4 (Börgers, p. 162): ex post incentive compatibility means that truth-telling is a
Bayesian equilibrium for every belief about the types of the other agents, including beliefs that
are not product measures. The belief `ν` of agent `i` is a probability measure on the profiles of
types; only the types of the others enter, since the own type is replaced by the true type `x`. -/
theorem claim_9_4_beliefs [∀ j, MeasurableSpace (Θ j)] [MeasurableSingletonClass (∀ j, Θ j)]
    (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ ∀ (i : I) (ν : MeasureTheory.Measure (∀ j, Θ j))
      [MeasureTheory.IsProbabilityMeasure ν] (x y : Θ i),
      MeasureTheory.Integrable (fun θ => expostPayoff u q t i (Function.update θ i x)
        (Function.update θ i y)) ν →
      MeasureTheory.Integrable (fun θ => expostPayoff u q t i (Function.update θ i x)
        (Function.update θ i x)) ν →
      ∫ θ, expostPayoff u q t i (Function.update θ i x) (Function.update θ i y) ∂ν ≤
        ∫ θ, expostPayoff u q t i (Function.update θ i x) (Function.update θ i x) ∂ν := by
  constructor
  · intro h i ν _ x y h1 h2
    refine MeasureTheory.integral_mono h1 h2 fun θ => ?_
    have h3 := h i (Function.update θ i x) y
    rwa [Function.update_idem] at h3
  · intro h i θ y
    have h1 := h i (MeasureTheory.Measure.dirac θ) (θ i) y
      (MeasureTheory.integrable_dirac (by simp)) (MeasureTheory.integrable_dirac (by simp))
    rwa [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, Function.update_eq_self] at h1

/-- Ex post incentive compatibility is incentive compatibility in the sense of Chapter 5 for every
agent and every profile of types of the others (Börgers, p. 162). -/
theorem claim_9_4_expost_sections (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    (t : I → (∀ j, Θ j) → ℝ) :
    IsExPostIC u q t ↔ ∀ (i : I) (θ : ∀ j, Θ j), IncentiveCompatibility.IsIncentiveCompatible
      (fun o x => u i o (Function.update θ i x)) (fun x => q (Function.update θ i x))
      (fun x => t i (Function.update θ i x)) := by
  constructor
  · intro h i θ x y
    have h1 := h i (Function.update θ i x) y
    rwa [Function.update_idem] at h1
  · intro h i θ y
    have h1 := h i θ (θ i) y
    beta_reduce at h1
    rwa [Function.update_eq_self] at h1

/-- Section 9.4 (Börgers, p. 162): the characterisation of implementable decision rules by cyclical
monotonicity carries over. A rule is part of an ex post incentive-compatible mechanism if and only
if it is cyclically monotone in the type of each agent for every profile of types of the others. -/
theorem claim_9_4_expost_implementable (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) :
    (∃ t, IsExPostIC u q t) ↔ ∀ (i : I) (θ : ∀ j, Θ j), IncentiveCompatibility.CyclicallyMonotone
      (fun o x => u i o (Function.update θ i x)) (fun x => q (Function.update θ i x)) := by
  constructor
  · rintro ⟨t, ht⟩ i θ
    exact (IncentiveCompatibility.proposition_5_2 _ _).1
      ⟨_, (claim_9_4_expost_sections u q t).1 ht i θ⟩
  · intro h
    -- the transfers of agent `i` are chosen for each profile of types of the others, represented by
    -- the class of profiles which differ from it at most in the component `i`
    let r : I → (∀ j, Θ j) → (∀ j, Θ j) → Prop := fun i θ θ' => ∀ j, j ≠ i → θ j = θ' j
    let S : ∀ i, Setoid (∀ j, Θ j) := fun i =>
      ⟨r i, fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
        fun h h' j hj => (h j hj).trans (h' j hj)⟩
    let ρ : I → (∀ j, Θ j) → (∀ j, Θ j) := fun i θ => (Quotient.mk (S i) θ).out
    have hρ : ∀ i θ x, Function.update (ρ i θ) i x = Function.update θ i x := by
      intro i θ x
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (Quotient.exact (Quotient.out_eq (Quotient.mk (S i) θ)) : r i _ _) j hj
    have hρ' : ∀ i θ x, ρ i (Function.update θ i x) = ρ i θ := by
      intro i θ x
      refine congrArg Quotient.out (Quotient.sound ?_)
      exact fun j hj => Function.update_of_ne hj _ _
    choose T hT using fun i θ => (IncentiveCompatibility.proposition_5_2 _ _).2 (h i θ)
    refine ⟨fun i θ => T i (ρ i θ) (θ i), (claim_9_4_expost_sections _ _ _).2 fun i θ x y => ?_⟩
    have h1 := hT i (ρ i θ) x y
    simpa only [hρ, hρ', Function.update_self] using h1

variable [Fintype I]

/-- The transfers (9.5) (Börgers, p. 159): agent `i` pays `τ i r` minus the utilities of the other
agents, evaluated at the reports. With private values this is the transfer rule (9.3). -/
def expostGroves (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) (τ : I → (∀ j, Θ j) → ℝ)
    (i : I) (r : ∀ j, Θ j) : ℝ := -∑ j ∈ Finset.univ.erase i, u j (q r) r + τ i r

/-- The rule `q` is first best: it maximizes the sum of the utilities for every profile of types
(Börgers, p. 158). -/
def IsExPostEfficient (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O) : Prop :=
  ∀ θ o, ∑ j, u j o θ ≤ ∑ j, u j (q θ) θ

/-- **Display (9.6)** (Börgers, p. 159): the utility of agent `i` with the transfers (9.5) when the
types are `θ` and he reports `y`. -/
theorem equation_9_6 (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      u i (q (Function.update θ i y)) θ +
        ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i y)) (Function.update θ i y) -
        τ i θ := by
  unfold expostPayoff expostGroves
  rw [hτ]
  ring

/-- Text after (9.6) (Börgers, p. 159): the utility of agent `i` is true welfare at the decision
that follows his report, plus the difference between the perceived and the true utilities of the
other agents, minus a term he cannot influence. The second term is the reason why his utility is no
longer aligned with true welfare. -/
theorem claim_9_3_vcg_misaligned (u : I → O → (∀ j, Θ j) → ℝ) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      ∑ j, u j (q (Function.update θ i y)) θ +
        ∑ j ∈ Finset.univ.erase i, (u j (q (Function.update θ i y)) (Function.update θ i y) -
          u j (q (Function.update θ i y)) θ) - τ i θ := by
  rw [equation_9_6 u q hτ, Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- **Display (9.4)** (Börgers, p. 159): with private values the utility of agent `i` with the
transfers (9.3) is true welfare at the decision that follows his report, minus a term he cannot
influence. -/
theorem equation_9_4 {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u) (q : (∀ j, Θ j) → O)
    {τ : I → (∀ j, Θ j) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) (i : I)
    (θ : ∀ j, Θ j) (y : Θ i) :
    expostPayoff u q (expostGroves u q τ) i θ (Function.update θ i y) =
      ∑ j, u j (q (Function.update θ i y)) θ - τ i θ := by
  rw [claim_9_3_vcg_misaligned u q hτ, add_eq_left.2]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hu j _ (Function.update θ i y) θ (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _),
    sub_self]

/-- Text after (9.4) (Börgers, p. 159): with private values and a first best rule the VCG mechanism
is ex post incentive-compatible, and hence truth-telling is a dominant strategy. -/
theorem claim_9_3_vcg_private {u : I → O → (∀ j, Θ j) → ℝ} (hu : IsExPostPrivate u)
    {q : (∀ j, Θ j) → O} (hq : IsExPostEfficient u q) {τ : I → (∀ j, Θ j) → ℝ}
    (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) :
    IsExPostIC u q (expostGroves u q τ) ∧ IsExPostDominant u q (expostGroves u q τ) := by
  have h : IsExPostIC u q (expostGroves u q τ) := by
    intro i θ y
    have h1 := equation_9_4 hu q hτ i θ y
    have h2 := equation_9_4 hu q hτ i θ (θ i)
    rw [Function.update_eq_self] at h2
    rw [h1, h2]
    exact sub_le_sub_right (hq θ _) _
  exact ⟨h, (claim_9_4_private_values hu _ _).1 h⟩

/-- The utilities of the example of Section 9.2 (Börgers, p. 156) as a model with two agents: the
type of agent 1 (index `0`) is `(θ₁, θ₂)`, the type of agent 2 plays no role, `true` is the
alternative `a`. -/
noncomputable def expostExampleUtility (i : Fin 2) (o : Bool) (θ : Fin 2 → ℝ × ℝ) : ℝ :=
  if o then (if i = 0 then (θ 0).1 else (θ 0).2) else 1 / 2

omit [DecidableEq I] [Fintype I] in
/-- Text after (9.6) (Börgers, p. 159): the generalized VCG transfers (9.5) need not make a first
best rule incentive-compatible. In the example of Section 9.2 they do so for no first best rule and
no functions `τ`: with the signal `(3/10, 1/10)` agent 1 gains by the report `(3/10, 1)`. -/
theorem claim_9_3_vcg_fails {q : (Fin 2 → ℝ × ℝ) → Bool}
    (hq : IsExPostEfficient (Θ := fun _ => ℝ × ℝ) expostExampleUtility q)
    {τ : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ} (hτ : ∀ i θ y, τ i (Function.update θ i y) = τ i θ) :
    expostPayoff (Θ := fun _ => ℝ × ℝ) expostExampleUtility q
        (expostGroves expostExampleUtility q τ) 0 (fun _ => (3 / 10, 1 / 10))
        (fun _ => (3 / 10, 1 / 10)) <
      expostPayoff (Θ := fun _ => ℝ × ℝ) expostExampleUtility q
        (expostGroves expostExampleUtility q τ) 0 (fun _ => (3 / 10, 1 / 10))
        (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) := by
  have h1 : q (fun _ => (3 / 10, 1 / 10)) = false := by
    by_contra h
    have h2 := hq (fun _ => (3 / 10, 1 / 10)) false
    rw [Bool.eq_true_of_not_eq_false h] at h2
    norm_num [Fin.sum_univ_two, expostExampleUtility] at h2
  have h2 : q (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) = true := by
    by_contra h
    have h2 := hq (Function.update (fun _ => (3 / 10, 1 / 10)) 0 (3 / 10, 1)) true
    rw [Bool.eq_false_iff.2 h] at h2
    norm_num [Fin.sum_univ_two, expostExampleUtility] at h2
  have e : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  unfold expostPayoff expostGroves
  rw [hτ, h1, h2, e]
  norm_num [expostExampleUtility]
  linarith

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex post incentive compatibility in the linear model

Sections 9.1, 9.3 and 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design*
(pp. 156 and 162-163).

* `claim_9_4_dictator`, `claim_9_4_dictator_not_expost`: the rule on pp. 162-163 which lets agent
  `i` choose the alternative that maximizes his expected utility given his own signal, without
  transfers, is not ex post incentive-compatible, unless his choice is the same for all signals.
* `claim_9_4_linear_implementable` and `claim_9_4_linear_nonconstant`: in the model of Section 9.3
  the utility is a sum of functions of the signals of the single agents. For such utilities there
  are always ex post incentive-compatible mechanisms, with transfers, whose decision rule is not
  constant. The finding quoted on p. 162, that for generic utility functions only constant rules can
  be implemented, therefore refers to a class of utility functions which is larger than the linear
  model; the linear model is an exception.
* `claim_9_1_one_dimension`: the role of the dimension of the signals (p. 156). With two
  alternatives and one-dimensional signals the first best rule is ex post implementable if and only
  if for every agent the weight of his signal in his own relative utility and its weight in relative
  welfare do not have opposite signs (single crossing).
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype I] [DecidableEq I]

/-- In the linear model of Section 9.3 every decision rule which maximizes the sum over the agents
of the utilities from the own signals, plus a constant for each alternative, is part of an ex post
incentive-compatible mechanism. The transfers charge each agent for the utility which he has from
the signals of the others. -/
theorem claim_9_4_linear_implementable (α : I → A → I → ℝ) (κ : A → ℝ) {q : (I → A → ℝ) → A}
    (hq : ∀ θ k, ∑ i, α i k i * θ i k + κ k ≤ ∑ i, α i (q θ) i * θ i (q θ) + κ (q θ)) :
    ∃ t, IsExPostIC (Θ := fun _ => A → ℝ) (interdependentValue α) q t := by
  refine ⟨fun i r => ∑ j ∈ Finset.univ.erase i, α j (q r) i * r j (q r) -
    ∑ j ∈ Finset.univ.erase i, α j (q r) j * r j (q r) - κ (q r), fun i θ y => ?_⟩
  have key : ∀ y : A → ℝ, expostPayoff (Θ := fun _ => A → ℝ) (interdependentValue α) q
      (fun i r => ∑ j ∈ Finset.univ.erase i, α j (q r) i * r j (q r) -
        ∑ j ∈ Finset.univ.erase i, α j (q r) j * r j (q r) - κ (q r)) i θ (update θ i y) =
      ∑ j, α j (q (update θ i y)) j * θ j (q (update θ i y)) + κ (q (update θ i y)) := by
    intro y
    have e : ∀ (k : A) (m : I → I), ∑ j ∈ Finset.univ.erase i, α j k (m j) * update θ i y j k =
        ∑ j ∈ Finset.univ.erase i, α j k (m j) * θ j k := fun k m =>
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    unfold expostPayoff interdependentValue
    beta_reduce
    rw [e _ fun _ => i, e _ fun j => j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => α j (q (update θ i y)) j *
        θ j (q (update θ i y))) (Finset.mem_univ i)]
    ring
  have h1 := key y
  have h2 := key (θ i)
  rw [update_eq_self] at h2
  rw [h1, h2]
  exact hq θ _

/-- **The linear model is an exception to the result on constant rules** (Börgers, p. 162). In the
model of Section 9.3, whatever the weights are, as long as the signal of some agent about `a`
matters for himself, there is an ex post incentive-compatible mechanism whose rule chooses `a` for
some and `b` for other profiles of signals in the interior of the cube. -/
theorem claim_9_4_linear_nonconstant [Finite A] (α : I → A → I → ℝ) {i : I} {a b : A}
    (hab : a ≠ b) (ha : α i a i ≠ 0) :
    ∃ q t, IsExPostIC (Θ := fun _ => A → ℝ) (interdependentValue α) q t ∧
      ∃ θ θ' : I → A → ℝ, (∀ j k, θ j k ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ j k, θ' j k ∈ Set.Ioo (0 : ℝ) 1) ∧ q θ = a ∧ q θ' = b := by
  classical
  have := Fintype.ofFinite A
  have : Nonempty A := ⟨a⟩
  let v : A → (I → A → ℝ) → ℝ := fun k θ => ∑ j, α j k j * θ j k
  let M : ℝ := ∑ k, ∑ j, |α j k j|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ k (θ : I → A → ℝ), (∀ j k, θ j k ∈ Set.Ioo (0 : ℝ) 1) → |v k θ| ≤ M := by
    intro k θ hθ
    calc |v k θ| ≤ ∑ j, |α j k j * θ j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |α j k j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_pos (hθ j k).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hθ j k).2.le
      _ ≤ M := Finset.single_le_sum (f := fun k => ∑ j, |α j k j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)
  -- the constants make `a` and `b` equally good at the centre of the cube, the others are worse
  let c : I → A → ℝ := fun _ _ => 1 / 2
  have hc : ∀ j k, c j k ∈ Set.Ioo (0 : ℝ) 1 := fun _ _ => ⟨by norm_num [c], by norm_num [c]⟩
  let κ : A → ℝ := fun k => if k = a then -v a c else if k = b then -v b c else -4 * M - 1
  choose q hq using fun θ : I → A → ℝ => Finite.exists_max fun k => v k θ + κ k
  obtain ⟨t, ht⟩ := claim_9_4_linear_implementable α κ (q := q) hq
  have hva : |v a c| ≤ M := hv a c hc
  have hκa : κ a = -v a c := by simp [κ]
  have hκb : κ b = -v b c := by simp [κ, hab.symm]
  have hκ : ∀ k, k ≠ a → k ≠ b → κ k = -4 * M - 1 := fun k h1 h2 => by simp [κ, h1, h2]
  -- move the signal of agent `i` about `a`
  let θ : ℝ → I → A → ℝ := fun e => update c i (update (c i) a (1 / 2 + e))
  have hθ : ∀ e : ℝ, |e| < 1 / 2 → ∀ j k, θ e j k ∈ Set.Ioo (0 : ℝ) 1 := by
    intro e he j k
    rw [abs_lt] at he
    simp only [θ]
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      rcases eq_or_ne k a with rfl | hk
      · rw [update_self]
        constructor <;> linarith
      · rw [update_of_ne hk]
        exact hc j k
    · rw [update_of_ne hj]
      exact hc j k
  have hva' : ∀ e, v a (θ e) = v a c + α i a i * e := by
    intro e
    simp only [v, θ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => α j a j * c j a) (Finset.mem_univ i),
      update_self, update_self]
    have : ∑ j ∈ Finset.univ.erase i, α j a j * update c i (update (c i) a (1 / 2 + e)) j a =
        ∑ j ∈ Finset.univ.erase i, α j a j * c j a :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    simp only [c]
    ring
  have hvk : ∀ e k, k ≠ a → v k (θ e) = v k c := by
    intro e k hk
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [θ]
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_of_ne hk]
    · rw [update_of_ne hj]
  have hother : ∀ e, |e| < 1 / 2 → ∀ k, k ≠ a → k ≠ b →
      v k (θ e) + κ k < v b (θ e) + κ b := by
    intro e he k h1 h2
    rw [hκ k h1 h2, hκb, hvk e b hab.symm]
    have := hv k (θ e) (hθ e he)
    rw [abs_le] at this
    linarith [this.2]
  have hchoice : ∀ e, |e| < 1 / 2 → (0 < α i a i * e → q (θ e) = a) ∧
      (α i a i * e < 0 → q (θ e) = b) := by
    intro e he
    have h1 := hq (θ e) a
    have h2 := hq (θ e) b
    constructor
    · intro hpos
      by_contra hne
      by_cases hb : q (θ e) = b
      · rw [hb, hκa, hκb, hva', hvk e b hab.symm] at h1
        linarith
      · linarith [hother e he _ hne hb]
    · intro hneg
      by_contra hne
      by_cases hb : q (θ e) = a
      · rw [hb, hκa, hκb, hva', hvk e b hab.symm] at h2
        linarith
      · linarith [hother e he _ hb hne]
  have h4 : |(1 / 4 : ℝ)| < 1 / 2 := by norm_num [abs_of_pos]
  have h4' : |(-(1 / 4) : ℝ)| < 1 / 2 := by rwa [abs_neg]
  rcases ha.lt_or_gt with h | h
  · exact ⟨q, t, ht, θ (-(1 / 4)), θ (1 / 4), hθ _ h4', hθ _ h4,
      (hchoice _ h4').1 (by linarith), (hchoice _ h4).2 (by linarith)⟩
  · exact ⟨q, t, ht, θ (1 / 4), θ (-(1 / 4)), hθ _ h4, hθ _ h4',
      (hchoice _ h4).1 (by linarith), (hchoice _ h4').2 (by linarith)⟩

/-- **Dictatorial rules are not ex post incentive-compatible** (Börgers, pp. 162-163). Agent `i`
picks the alternative `c x` that maximizes his expected utility given his signal `x`, without
transfers. Suppose that the signals of some other agent matter for him, with weights that are not
zero, and that his choice is not the same for all signals. Then there are signals `θ` of all agents
for which he regrets his choice: he gains by the report of another signal `y`. -/
theorem claim_9_4_dictator [Fintype A] {μ : I → Measure (A → ℝ)} (hμ : IsInterdependentPrior μ)
    {α : I → A → I → ℝ} {i j : I} (hij : j ≠ i) (hα : ∀ k, α j k i ≠ 0) {c : (A → ℝ) → A}
    (hc : ∀ x ∈ interdependentCube A, ∀ k,
      ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ ≤
        ∫ θ, interdependentValue α i (c x) (update θ i x) ∂Measure.pi μ)
    (hne : ∃ x ∈ interdependentCube A, ∃ x' ∈ interdependentCube A, c x ≠ c x') :
    ∃ θ, IsInterdependentProfile θ ∧ ∃ y ∈ interdependentCube A,
      interdependentValue α i (c (θ i)) θ < interdependentValue α i (c y) θ := by
  classical
  have := hμ.prob
  let m : A → ℝ := fun k => ∫ θ, interdependentOthers α i k θ ∂Measure.pi μ
  have hoi : ∀ k, Integrable (interdependentOthers α i k) (Measure.pi μ) := by
    intro k
    refine Integrable.of_bound (interdependentOthers_measurable α i k).aestronglyMeasurable
      (∑ j ∈ Finset.univ.erase i, |α j k i|) ?_
    filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
    exact interdependentOthers_abs_le α i k hθ
  have hint : ∀ x k, ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ =
      α i k i * x k + m k := by
    intro x k
    simp only [interdependentValue_update]
    rw [integral_add (integrable_const _) (hoi k)]
    simp [m]
  simp only [hint] at hc
  -- a signal at which the choice changes in every neighbourhood
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ interdependentCube A,
      ¬ ∀ᶠ y in nhdsWithin x (interdependentCube A), c y = c x := by
    by_contra hcon
    have hcon' : ∀ x ∈ interdependentCube A,
        ∀ᶠ y in nhdsWithin x (interdependentCube A), c y = c x := fun x hx => by
      by_contra h
      exact hcon ⟨x, hx, h⟩
    obtain ⟨x, hx, x', hx', hxx⟩ := hne
    let g : (A → ℝ) → ℝ := fun y => if c y = c x then 1 else 0
    have hg : ContinuousOn g (interdependentCube A) := fun y hy =>
      (continuousWithinAt_const (b := g y)).congr_of_eventuallyEq
        ((hcon' y hy).mono fun z hz => by simp only [g, hz]) rfl
    have h1 := interdependentCube_convex.isPreconnected.constant_of_mapsTo
      (T := ({0, 1} : Set ℝ)) (Set.toFinite _).isDiscrete hg (fun y _ => by
        simp only [g]
        split_ifs <;> simp) hx hx'
    simp only [g, ↓reduceIte, hxx.symm] at h1
    exact one_ne_zero h1
  -- one other alternative is chosen arbitrarily close to it, and is equally good at `x`
  obtain ⟨b, hb, hbf⟩ : ∃ b, b ≠ c x ∧
      ∃ᶠ y in nhdsWithin x (interdependentCube A), c y = b := by
    by_contra hcon
    refine hxc ?_
    have h1 : ∀ b, ∀ᶠ y in nhdsWithin x (interdependentCube A), b ≠ c x → c y ≠ b := by
      intro b
      by_cases hb : b = c x
      · exact Filter.Eventually.of_forall fun _ h => absurd hb h
      · have h2 : ¬ ∃ᶠ y in nhdsWithin x (interdependentCube A), c y = b :=
          fun h => hcon ⟨b, hb, h⟩
        exact (Filter.not_frequently.1 h2).mono fun _ h _ => h
    filter_upwards [Filter.eventually_all.2 h1] with y hy
    by_contra h
    exact hy (c y) h rfl
  have hbx : α i (c x) i * x (c x) + m (c x) ≤ α i b i * x b + m b := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ∀ᶠ y in nhdsWithin x (interdependentCube A),
        α i b i * y b + m b < α i (c x) i * y (c x) + m (c x) := by
      refine Filter.Tendsto.eventually_lt ?_ ?_ hlt
      · exact (((continuous_const.mul (continuous_apply b)).add
          continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
      · exact (((continuous_const.mul (continuous_apply (c x))).add
          continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
    obtain ⟨y, hyb, hy1, hy⟩ := (hbf.and_eventually (h1.and self_mem_nhdsWithin)).exists
    have h2 := hc y hy (c x)
    rw [hyb] at h2
    linarith
  obtain ⟨y, hyb, hy⟩ := (hbf.and_eventually self_mem_nhdsWithin).exists
  -- signals of the others which are better for `b`, relative to `c x`, than expected
  let R : (I → A → ℝ) → ℝ := fun θ =>
    interdependentOthers α i b θ - interdependentOthers α i (c x) θ
  have hRc : Continuous R := by
    refine Continuous.sub ?_ ?_ <;>
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply _).comp (continuous_apply j))
  obtain ⟨θ, hθ, hRθ⟩ : ∃ θ, IsInterdependentProfile θ ∧ m b - m (c x) < R θ := by
    by_contra hcon
    have hle : ∀ θ, IsInterdependentProfile θ → R θ ≤ m b - m (c x) := fun θ hθ =>
      not_lt.1 fun h => hcon ⟨θ, hθ, h⟩
    have hRi : Integrable R (Measure.pi μ) := (hoi b).sub (hoi (c x))
    have hz : ∫ θ, (m b - m (c x) - R θ) ∂Measure.pi μ = 0 := by
      rw [integral_sub (integrable_const _) hRi, integral_sub (hoi b) (hoi (c x))]
      simp [m]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
      exact sub_nonneg.2 (hle θ hθ)) ((integrable_const _).sub hRi)).1 hz
    -- by continuity `R` is constant in the interior of the cube
    have hconst : ∀ ω : I → A → ℝ, (∀ l k, ω l k ∈ Set.Ioo (0 : ℝ) 1) → R ω = m b - m (c x) := by
      intro ω hω
      by_contra hneω
      have hO : IsOpen {θ | R θ ≠ m b - m (c x)} := isOpen_ne_fun hRc continuous_const
      obtain ⟨U, hU, hUS⟩ := isOpen_pi_iff'.1 hO ω hneω
      have hpos : 0 < Measure.pi μ (Set.univ.pi U) := by
        rw [Measure.pi_pi]
        exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ =>
          (hμ.pos l (hU l).1 (hU l).2 (hω l)).ne')
      have hnull : Measure.pi μ (Set.univ.pi U) = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (hae.mono fun θ h h' => hUS h' (by
          have h3 : m b - m (c x) - R θ = 0 := h
          linarith))
      exact hpos.ne' hnull
    let ω : ℝ → I → A → ℝ := fun e => update (fun _ _ => 1 / 2) j (update (fun _ => 1 / 2) b e)
    have hω : ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ l k, ω e l k ∈ Set.Ioo (0 : ℝ) 1 := by
      intro e he l k
      have h2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      simp only [ω]
      rcases eq_or_ne l j with rfl | hl
      · rw [update_self]
        rcases eq_or_ne k b with rfl | hk
        · rwa [update_self]
        · rw [update_of_ne hk]
          exact h2
      · rw [update_of_ne hl]
        exact h2
    have hRω : ∀ e, R (ω e) = α j b i * e + R (ω 0) := by
      intro e
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩
      have e1 : ∀ e k, interdependentOthers α i k (ω e) =
          α j k i * update (fun _ => (1 / 2 : ℝ)) b e k +
            ∑ l ∈ (Finset.univ.erase i).erase j, α l k i * (1 / 2) := by
        intro e k
        unfold interdependentOthers
        rw [← Finset.add_sum_erase _ _ hmem]
        simp only [ω]
        rw [update_self]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]
      simp only [R, e1, update_self, update_of_ne hb.symm]
      ring
    have h1 := hconst _ (hω (1 / 4) ⟨by norm_num, by norm_num⟩)
    have h2 := hconst _ (hω (3 / 4) ⟨by norm_num, by norm_num⟩)
    rw [hRω] at h1 h2
    exact hα b (by linarith)
  refine ⟨update θ i x, interdependentProfile_update hθ i hx, y, hy, ?_⟩
  rw [update_self, hyb, interdependentValue_update, interdependentValue_update]
  simp only [R] at hRθ
  linarith

omit [Fintype I] in
/-- In a mechanism without transfers whose decision depends on the signal of agent `i` only, the
other agents cannot affect the decision, and truth-telling is optimal for them (Börgers, p. 163). -/
theorem claim_9_4_dictator_others {O : Type*} {Θ : I → Type*} (u : I → O → (∀ j, Θ j) → ℝ)
    (i : I) (c : Θ i → O) {j : I} (hij : j ≠ i) (θ : ∀ j, Θ j) (y : Θ j) :
    expostPayoff u (fun θ => c (θ i)) (fun _ _ => 0) j θ (update θ j y) =
      expostPayoff u (fun θ => c (θ i)) (fun _ _ => 0) j θ θ := by
  unfold expostPayoff
  beta_reduce
  rw [update_of_ne hij.symm]

/-- Under the assumptions of `claim_9_4_dictator` the direct mechanism in which agent `i` picks the
best alternative given his own signal, without transfers, is not ex post incentive-compatible
(Börgers, pp. 162-163). -/
theorem claim_9_4_dictator_not_expost [Fintype A] {μ : I → Measure (A → ℝ)}
    (hμ : IsInterdependentPrior μ) {α : I → A → I → ℝ} {i j : I} (hij : j ≠ i)
    (hα : ∀ k, α j k i ≠ 0) {c : (A → ℝ) → A}
    (hc : ∀ x ∈ interdependentCube A, ∀ k,
      ∫ θ, interdependentValue α i k (update θ i x) ∂Measure.pi μ ≤
        ∫ θ, interdependentValue α i (c x) (update θ i x) ∂Measure.pi μ)
    (hne : ∃ x ∈ interdependentCube A, ∃ x' ∈ interdependentCube A, c x ≠ c x') :
    ¬ IsExPostIC (Θ := fun _ : I => interdependentCube A)
      (fun l k θ => interdependentValue α l k fun j => (θ j).1) (fun θ => c (θ i).1)
      fun _ _ => 0 := by
  intro h
  obtain ⟨θ, hθ, y, hy, hlt⟩ := claim_9_4_dictator hμ hij hα hc hne
  have h1 := h i (fun j => ⟨θ j, hθ j⟩) ⟨y, hy⟩
  unfold expostPayoff at h1
  simp only [update_self, sub_zero] at h1
  exact absurd hlt (not_lt.2 h1)

/-- An instance of `claim_9_4_dictator`: two agents, two alternatives, uniformly distributed
signals, all weights equal to one. The dictator chooses the first alternative if his signal about it
is larger, and the second one otherwise. -/
theorem claim_9_4_dictator_instance :
    ∃ θ : Fin 2 → Fin 2 → ℝ, IsInterdependentProfile θ ∧ ∃ y ∈ interdependentCube (Fin 2),
      interdependentValue (fun _ _ _ => 1) 0 (if θ 0 1 ≤ θ 0 0 then 0 else 1) θ <
        interdependentValue (fun _ _ _ => 1) 0 (if y 1 ≤ y 0 then 0 else 1) θ := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine claim_9_4_dictator hμ (α := fun _ _ _ => 1) (i := 0) (j := 1) (by decide)
    (fun _ => one_ne_zero) (c := fun x => if x 1 ≤ x 0 then 0 else 1) (fun x _ k => ?_)
    ⟨fun k => if k = 0 then 1 else 0, fun k => ?_, fun k => if k = 0 then 0 else 1, fun k => ?_, ?_⟩
  · -- the expected utilities from the signal of the other agent are the same for both alternatives
    have e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hoi : ∀ k : Fin 2, Integrable (fun θ : Fin 2 → Fin 2 → ℝ => θ 1 k)
        (Measure.pi fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      intro k
      refine Integrable.of_bound (interdependentSignal_measurable 1 k).aestronglyMeasurable 1 ?_
      filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ 1 k).1]
      exact (hθ 1 k).2
    have hswap : ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 0
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
        ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 1
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      have h1 : ∀ k : Fin 2, ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 k
          ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
            ∫ s, s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        intro k
        have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => interdependentUniform (Fin 2))
          (φ := fun θ : Fin 2 → Fin 2 → ℝ => θ 1) (measurable_pi_apply 1).aemeasurable
          (f := fun y : Fin 2 → ℝ => y k) (measurable_pi_apply k).aestronglyMeasurable
        have h4 := integral_map
          (μ := Measure.pi fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1))
          (φ := fun y : Fin 2 → ℝ => y k) (measurable_pi_apply k).aemeasurable
          (f := fun s : ℝ => s) measurable_id.aestronglyMeasurable
        rw [(measurePreserving_eval _ 1).map_eq] at h3
        rw [(measurePreserving_eval _ k).map_eq] at h4
        rw [← h3, interdependentUniform_eq_pi, ← h4]
      rw [h1, h1]
    have hval : ∀ k : Fin 2, ∫ θ, interdependentValue (fun _ _ _ => (1 : ℝ)) (0 : Fin 2) k
        (update θ 0 x) ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) =
          x k + ∫ θ : Fin 2 → Fin 2 → ℝ, θ 1 1
            ∂Measure.pi (fun _ : Fin 2 => interdependentUniform (Fin 2)) := by
      intro k
      simp only [interdependentValue_update, interdependentOthers, e, Finset.sum_singleton, one_mul]
      rw [integral_add (integrable_const _) (hoi k)]
      fin_cases k
      · simp [hswap]
      · simp
    rw [hval, hval]
    refine add_le_add ?_ le_rfl
    split_ifs with h <;> fin_cases k
    · exact le_rfl
    · exact h
    · exact (not_le.1 h).le
    · exact le_rfl
  · fin_cases k <;> constructor <;> norm_num
  · fin_cases k <;> constructor <;> norm_num
  · norm_num

/-- **The role of the dimension of the signals** (Börgers, p. 156). Two alternatives, and every
agent `j` observes a one-dimensional signal `x j`; the utility of agent `i` from `a` minus that
from `b` is `∑ j, β j i * x j + κ i`. The rule which chooses `a` if and only if the sum of these
differences is positive is ex post implementable if and only if for every agent `i` the weight
`β i i` of his signal for himself and its weight `∑ j, β i j` in welfare do not have opposite
signs. -/
theorem claim_9_1_one_dimension (β : I → I → ℝ) (κ : I → ℝ) :
    (∃ t, IsExPostIC (O := Prop) (Θ := fun _ => ℝ)
      (fun i o x => open Classical in if o then ∑ j, β j i * x j + κ i else 0)
      (fun x => 0 < ∑ i, (∑ j, β j i * x j + κ i)) t) ↔ ∀ i, 0 ≤ β i i * ∑ j, β i j := by
  classical
  have hW : ∀ x : I → ℝ, ∑ i, (∑ j, β j i * x j + κ i) =
      ∑ j, (∑ i, β j i) * x j + ∑ i, κ i := by
    intro x
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hsplit : ∀ (w x : I → ℝ) (i : I) (y : ℝ), ∑ j, w j * update x i y j =
      w i * y + ∑ j ∈ Finset.univ.erase i, w j * x j := by
    intro w x i y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hW]
  constructor
  · rintro ⟨t, ht⟩ i
    by_contra hneg
    rw [not_le] at hneg
    have hs : (∑ j, β i j) ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl _ hneg
    -- two signals of agent `i`, for one of which `a` is chosen
    let s := ∑ j, β i j
    let K := ∑ i, κ i
    let y₁ := (1 - K) / s
    let y₀ := (-1 - K) / s
    have e : ∀ y : ℝ, ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y j + ∑ i, κ i =
        s * y + K := by
      intro y
      rw [hsplit]
      simp [s, K]
    have e1 : 0 < ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y₁ j + ∑ i, κ i := by
      rw [e, mul_div_cancel₀ _ hs]
      linarith
    have e0 : ¬ 0 < ∑ j, (∑ i, β j i) * update (fun _ : I => (0 : ℝ)) i y₀ j + ∑ i, κ i := by
      rw [e, mul_div_cancel₀ _ hs]
      linarith
    have h1 := ht i (update (fun _ => 0) i y₁) y₀
    have h0 := ht i (update (fun _ => 0) i y₀) y₁
    rw [update_idem] at h1 h0
    unfold expostPayoff at h1 h0
    simp only [e1, e0, ↓reduceIte] at h1 h0
    rw [hsplit (fun j => β j i)] at h1 h0
    have h2 : β i i * (y₁ - y₀) * s ^ 2 = 2 * (β i i * s) := by
      simp only [y₁, y₀]
      field_simp
      ring
    have h3 : 0 ≤ β i i * (y₁ - y₀) := by linarith
    have h4 : 0 ≤ β i i * (y₁ - y₀) * s ^ 2 := mul_nonneg h3 (sq_nonneg _)
    rw [h2] at h4
    linarith
  · intro h
    -- the price of `a` for agent `i` is his relative utility at the pivotal own signal
    let p : I → (I → ℝ) → ℝ := fun i x =>
      β i i * (-(∑ j ∈ Finset.univ.erase i, (∑ l, β j l) * x j + ∑ l, κ l) / ∑ l, β i l) +
        ∑ j ∈ Finset.univ.erase i, β j i * x j + κ i
    let p' : I → (I → ℝ) → ℝ := fun i x => if ∑ l, β i l = 0 then 0 else p i x
    have hp : ∀ i x y, p' i (update x i y) = p' i x := by
      intro i x y
      have e1 : ∀ w : I → ℝ, ∑ j ∈ Finset.univ.erase i, w j * update x i y j =
          ∑ j ∈ Finset.univ.erase i, w j * x j := fun w =>
        Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [p', p, e1]
    refine ⟨fun i x => if 0 < ∑ j, (∑ l, β j l) * x j + ∑ l, κ l then p' i x else 0,
      fun i x y => ?_⟩
    unfold expostPayoff
    simp only [hp]
    by_cases hs : ∑ l, β i l = 0
    · -- the signal of agent `i` does not affect the decision
      have e1 : ∑ j, (∑ l, β j l) * update x i y j = ∑ j, (∑ l, β j l) * x j := by
        rw [hsplit, ← Finset.add_sum_erase (a := i) _ (fun j => (∑ l, β j l) * x j)
          (Finset.mem_univ i), hs, zero_mul, zero_mul]
      simp only [e1, le_refl]
    · have hv : ∑ j, β j i * x j + κ i - p' i x =
          β i i * (∑ j, (∑ l, β j l) * x j + ∑ l, κ l) / ∑ l, β i l := by
        simp only [p', hs, ↓reduceIte, p]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (a := i) _ (fun j => (∑ l, β j l) * x j) (Finset.mem_univ i)]
        field_simp
        ring
      have hsign : 0 ≤ β i i / ∑ l, β i l := by
        rcases lt_or_gt_of_ne hs with h' | h'
        · exact div_nonneg_of_nonpos (by nlinarith [h i]) h'.le
        · exact div_nonneg (by nlinarith [h i]) h'.le
      have hv' : ∑ j, β j i * x j + κ i - p' i x =
          β i i / (∑ l, β i l) * (∑ j, (∑ l, β j l) * x j + ∑ l, κ l) := by
        rw [hv]
        ring
      split_ifs with h1 h2 h2
      · exact le_rfl
      · rw [hv', sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hsign (not_lt.1 h2)
      · rw [hv', sub_zero]
        exact mul_nonneg hsign h2.le
      · exact le_rfl

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Utility functions for which only constant rules are ex post incentive-compatible

Section 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 162), quotes the
result of Jehiel, Meyer-ter-Vehn, Moldovanu and Zame that for generic utility functions with
multidimensional signals only constant decision rules are ex post incentive-compatible. The book
gives no precise statement. This file proves the conclusion for an explicit class of utility
functions, with two agents, two alternatives and two-dimensional signals `x` and `y` in the open
square. The utility of agent 1 from `a` minus that from `b` is `n y ⬝ x`, and that of agent 2 is
`r x ⬝ y`, where `n y = n₀ + B y` and `r x = r₀ + C x`.

* `claim_9_4_only_constant`: if the numbers `(B Y) ⬝ X` and `(C X) ⬝ Y` have opposite signs at all
  signals, where `X` and `Y` are the directions in which agent 1 and agent 2 are indifferent, then
  the decision rule of every ex post incentive-compatible mechanism, with arbitrary transfers, is
  constant on the open square.
* `claim_9_4_only_constant_instance`: the condition holds for the relative utilities
  `x₁ + x₂ y₁` and `y₁ + y₂ (1 + x₂)`.

The condition is violated in the linear model of Section 9.3, in which `B = 0` and `C = 0`.
-/

namespace Borgers.VotingInterdependence

open Function Filter Topology

/-- The inner product of the plane. -/
def expostDot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Rotation by a right angle. -/
def expostRot (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

/-- The open square of signals of an agent. -/
def expostOpenSquare : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- The vector of the marginal utilities of an agent, an affine function of the signal of the other
agent. -/
def expostNormal (n₀ : ℝ × ℝ) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (y : ℝ × ℝ) : ℝ × ℝ := n₀ + B y

/-- Monotonicity of a rule `q` with two alternatives in the signal of the first argument: if `a` is
chosen for `u` but not for `u'`, then `a` is at least as good for `u` as for `u'`. -/
def IsExPostMonotone (n : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ → ℝ × ℝ → Prop) : Prop :=
  ∀ y ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
    q u y → ¬ q u' y → expostDot (n y) u' ≤ expostDot (n y) u

/-- The signal `x` is critical for the rule `q` at the signal `y` of the other agent: the decision
is `a` on one side of the indifference line through `x` and `b` on the other side. -/
def IsExPostCritical (n : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ → ℝ × ℝ → Prop) (x y : ℝ × ℝ) : Prop :=
  ∀ z ∈ expostOpenSquare, (0 < expostDot (n y) (z - x) → q z y) ∧
    (expostDot (n y) (z - x) < 0 → ¬ q z y)

theorem expostDot_line (n x d : ℝ × ℝ) (e : ℝ) :
    expostDot n (x + e • d) = expostDot n x + e * expostDot n d := by
  simp only [expostDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostDot_sub (n x y : ℝ × ℝ) : expostDot n (x - y) = expostDot n x - expostDot n y := by
  simp only [expostDot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem expostDot_smul (n d : ℝ × ℝ) (e : ℝ) : expostDot n (e • d) = e * expostDot n d := by
  simp only [expostDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostNormal_line (n₀ : ℝ × ℝ) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (y v w : ℝ × ℝ) (e : ℝ) :
    expostDot (expostNormal n₀ B (y + e • v)) w =
      expostDot (expostNormal n₀ B y) w + e * expostDot (B v) w := by
  simp only [expostDot, expostNormal, map_add, map_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostOpenSquare_line {x : ℝ × ℝ} (hx : x ∈ expostOpenSquare) (d : ℝ × ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, x + e • d ∈ expostOpenSquare := by
  have hc : Continuous fun e : ℝ => x + e • d := by fun_prop
  have h : Tendsto (fun e : ℝ => x + e • d) (𝓝 0) (𝓝 x) := by
    have := hc.tendsto 0
    simpa only [zero_smul, add_zero] using this
  exact h.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)

theorem expost_small_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ e : ℝ in 𝓝 0, 0 < a + e * b := by
  have hc : Continuous fun e : ℝ => a + e * b := by fun_prop
  have h : Tendsto (fun e : ℝ => a + e * b) (𝓝 0) (𝓝 a) := by
    have := hc.tendsto 0
    simpa only [zero_mul, add_zero] using this
  exact h.eventually (lt_mem_nhds ha)

theorem expost_eventually_right {p : ℝ → Prop} (h : ∀ᶠ e in 𝓝 (0 : ℝ), p e) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), p e := h.filter_mono nhdsWithin_le_nhds

/-- A vector with prescribed inner products with `n` and with a vector that is not parallel to
`n`. -/
theorem expost_exists_direction {n m : ℝ × ℝ} (h : expostDot m (expostRot n) ≠ 0) (s t : ℝ) :
    ∃ d, expostDot n d = s ∧ expostDot m d = t := by
  have h' : m.2 * n.1 - m.1 * n.2 ≠ 0 := by
    intro h0
    apply h
    simp only [expostDot, expostRot]
    linarith
  refine ⟨((s * m.2 - t * n.2) / (m.2 * n.1 - m.1 * n.2),
    (t * n.1 - s * m.1) / (m.2 * n.1 - m.1 * n.2)), ?_, ?_⟩
  · simp only [expostDot]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h']
    ring
  · simp only [expostDot]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h']
    ring

/-- If the decision is `a` along a direction from `x` and `b` along the opposite direction, then `x`
is critical. -/
theorem expost_critical_of_line {n : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}
    (hq : IsExPostMonotone n q) {x y d : ℝ × ℝ} (hx : x ∈ expostOpenSquare)
    (hy : y ∈ expostOpenSquare) (h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), q (x + e • d) y)
    (h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ¬ q (x + e • -d) y) : IsExPostCritical n q x y := by
  intro z hz
  constructor
  · intro hpos
    by_contra hne
    obtain ⟨e, h3, h4, h5⟩ := (h1.and ((expost_eventually_right (expostOpenSquare_line hx d)).and
      (expost_eventually_right (expost_small_pos hpos (-expostDot (n y) d))))).exists
    have h6 := hq y hy _ h4 z hz h3 hne
    rw [expostDot_line] at h6
    rw [expostDot_sub] at h5
    linarith
  · intro hneg hqz
    obtain ⟨e, h3, h4, h5⟩ := (h2.and ((expost_eventually_right (expostOpenSquare_line hx (-d))).and
      (expost_eventually_right (expost_small_pos (neg_pos.2 hneg) (expostDot (n y) (-d)))))).exists
    have h6 := hq y hy z hz _ h4 hqz h3
    rw [expostDot_line] at h6
    rw [expostDot_sub] at h5
    linarith

/-- A rule that is not constant in the signal of an agent has a critical signal. -/
theorem expost_exists_critical {n : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}
    (hq : IsExPostMonotone n q) {y u u' : ℝ × ℝ} (hy : y ∈ expostOpenSquare)
    (hu : u ∈ expostOpenSquare) (hu' : u' ∈ expostOpenSquare) (h : q u y) (h' : ¬ q u' y) :
    ∃ x ∈ expostOpenSquare, IsExPostCritical n q x y := by
  let S : Set ℝ := {s | ∃ z ∈ expostOpenSquare, q z y ∧ expostDot (n y) z = s}
  have hSn : S.Nonempty := ⟨_, u, hu, h, rfl⟩
  have hSl : ∀ s ∈ S, expostDot (n y) u' ≤ s := by
    rintro s ⟨z, hz, hqz, rfl⟩
    exact hq y hy z hz u' hu' hqz h'
  have hSb : BddBelow S := ⟨_, hSl⟩
  have h1 : expostDot (n y) u' ≤ sInf S := le_csInf hSn hSl
  have h2 : sInf S ≤ expostDot (n y) u := csInf_le hSb ⟨u, hu, h, rfl⟩
  obtain ⟨x, hx, hxS⟩ : ∃ x ∈ expostOpenSquare, expostDot (n y) x = sInf S := by
    rcases (h1.trans h2).eq_or_lt with he | hlt
    · exact ⟨u, hu, le_antisymm (he ▸ h1) h2⟩
    · have hpos := sub_pos.2 hlt
      have hconv : Convex ℝ expostOpenSquare := (convex_Ioo 0 1).prod (convex_Ioo 0 1)
      refine ⟨u' + ((sInf S - expostDot (n y) u') /
        (expostDot (n y) u - expostDot (n y) u')) • (u - u'), ?_, ?_⟩
      · exact hconv.add_smul_sub_mem hu' hu
          ⟨div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (by linarith)⟩
      · rw [expostDot_line, expostDot_sub, div_mul_cancel₀ _ hpos.ne']
        ring
  refine ⟨x, hx, fun z hz => ⟨fun hpos => ?_, fun hneg hqz => ?_⟩⟩
  · rw [expostDot_sub, hxS] at hpos
    obtain ⟨s, ⟨w, hw, hqw, rfl⟩, hs⟩ := exists_lt_of_csInf_lt hSn (sub_pos.1 hpos)
    by_contra hne
    exact absurd (hq y hy w hw z hz hqw hne) (not_le.2 hs)
  · rw [expostDot_sub, hxS] at hneg
    exact absurd (csInf_le hSb ⟨z, hz, hqz, rfl⟩) (not_le.2 (sub_neg.1 hneg))

variable {n₀ r₀ : ℝ × ℝ} {B C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}

/-- If `x` is critical at `y`, then it is critical at every signal `w` of the other agent for which
the other agent has the same relative utility as at `y`. -/
theorem expost_critical_transport (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare)
    (h : IsExPostCritical (expostNormal n₀ B) q x y) {e : ℝ} (he : 0 < e)
    (hw : y + e • expostRot (expostNormal r₀ C x) ∈ expostOpenSquare)
    (hγ : expostDot (C (expostRot (expostNormal n₀ B y)))
      (expostRot (expostNormal r₀ C x)) ≠ 0) :
    IsExPostCritical (expostNormal n₀ B) q x (y + e • expostRot (expostNormal r₀ C x)) := by
  have hY : expostDot (expostNormal r₀ C x) (expostRot (expostNormal r₀ C x)) = 0 := by
    simp only [expostDot, expostRot]
    ring
  set n := expostNormal n₀ B y with hn
  set Y := expostRot (expostNormal r₀ C x) with hYdef
  -- a direction in which `a` becomes better for both agents
  obtain ⟨d, hd1, hd2⟩ : ∃ d, 0 < expostDot n d ∧ 0 < expostDot (C d) Y := by
    have hlin : ∀ u : ℝ, expostDot (C (n + u • expostRot n)) Y =
        expostDot (C n) Y + u * expostDot (C (expostRot n)) Y := by
      intro u
      simp only [expostDot, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨n + ((1 - expostDot (C n) Y) / expostDot (C (expostRot n)) Y) • expostRot n, ?_, ?_⟩
    · have h1 : n ≠ 0 := by
        intro h0
        apply hγ
        rw [h0]
        have : expostRot (0 : ℝ × ℝ) = 0 := by simp [expostRot]
        rw [this, map_zero]
        simp [expostDot]
      rw [expostDot_line]
      have h2 : expostDot n (expostRot n) = 0 := by
        simp only [expostDot, expostRot]
        ring
      rw [h2, mul_zero, add_zero]
      simp only [expostDot]
      rcases eq_or_ne n.1 0 with h3 | h3
      · have h4 : n.2 ≠ 0 := fun h4 => h1 (Prod.ext h3 h4)
        nlinarith [mul_self_pos.2 h4, mul_self_nonneg n.1]
      · nlinarith [mul_self_pos.2 h3, mul_self_nonneg n.2]
    · rw [hlin, div_mul_cancel₀ _ hγ]
      linarith
  refine expost_critical_of_line hq hx hw (d := d) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hx d), self_mem_nhdsWithin]
      with s hs hs0
    have hs0' : 0 < s := hs0
    have h1 : q (x + s • d) y := (h _ hs).1 (by
      rw [add_sub_cancel_left, expostDot_smul]
      exact mul_pos hs0' hd1)
    by_contra h2
    have h3 := hq' _ hs y hy _ hw h1 h2
    rw [expostDot_line, expostNormal_line _ _ _ _ Y, hY] at h3
    nlinarith [mul_pos he (mul_pos hs0' hd2)]
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hx (-d)), self_mem_nhdsWithin]
      with s hs hs0 h2
    have hs0' : 0 < s := hs0
    have h1 : ¬ q (x + s • -d) y := (h _ hs).2 (by
      rw [add_sub_cancel_left, expostDot_smul]
      have : expostDot n (-d) = -expostDot n d := by
        simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
        ring
      rw [this]
      nlinarith [mul_pos hs0' hd1])
    have h3 := hq' _ hs _ hw y hy h2 h1
    have h4 : expostDot (C (-d)) Y = -expostDot (C d) Y := by
      rw [map_neg]
      simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [expostDot_line, expostNormal_line _ _ _ _ Y, hY, h4] at h3
    nlinarith [mul_pos he (mul_pos hs0' hd2)]

/-- If `x` is critical at `y`, then `y` is critical at `x`. -/
theorem expost_critical_swap (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare)
    (h : IsExPostCritical (expostNormal n₀ B) q x y)
    (hβ : expostDot (B (expostRot (expostNormal r₀ C x)))
      (expostRot (expostNormal n₀ B y)) ≠ 0) :
    IsExPostCritical (expostNormal r₀ C) (fun y x => q x y) y x := by
  set n := expostNormal n₀ B y with hn
  set r := expostNormal r₀ C x with hr
  -- a direction in which the other agent gains and the marginal utilities turn
  obtain ⟨v, hv1, hv2⟩ : ∃ v, 0 < expostDot r v ∧ expostDot (B v) (expostRot n) = 1 := by
    have hlin : ∀ u : ℝ, expostDot (B (r + u • expostRot r)) (expostRot n) =
        expostDot (B r) (expostRot n) + u * expostDot (B (expostRot r)) (expostRot n) := by
      intro u
      simp only [expostDot, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨r + ((1 - expostDot (B r) (expostRot n)) /
      expostDot (B (expostRot r)) (expostRot n)) • expostRot r, ?_, ?_⟩
    · have h1 : r ≠ 0 := by
        intro h0
        apply hβ
        rw [h0]
        have : expostRot (0 : ℝ × ℝ) = 0 := by simp [expostRot]
        rw [this, map_zero]
        simp [expostDot]
      rw [expostDot_line]
      have h2 : expostDot r (expostRot r) = 0 := by
        simp only [expostDot, expostRot]
        ring
      rw [h2, mul_zero, add_zero]
      simp only [expostDot]
      rcases eq_or_ne r.1 0 with h3 | h3
      · have h4 : r.2 ≠ 0 := fun h4 => h1 (Prod.ext h3 h4)
        nlinarith [mul_self_pos.2 h4, mul_self_nonneg r.1]
      · nlinarith [mul_self_pos.2 h3, mul_self_nonneg r.2]
    · rw [hlin, div_mul_cancel₀ _ hβ]
      ring
  -- for `w = y + s v` with `s ≠ 0` some direction is good at `y` and bad at `w`
  have hdir : ∀ s : ℝ, s ≠ 0 → ∃ d, expostDot n d = 1 ∧
      expostDot (expostNormal n₀ B (y + s • v)) d = -1 := by
    intro s hs
    refine expost_exists_direction ?_ 1 (-1)
    rw [expostNormal_line, hv2, ← hn]
    have : expostDot n (expostRot n) = 0 := by
      simp only [expostDot, expostRot]
      ring
    rw [this, zero_add, mul_one]
    exact hs
  have hpt : ∀ (s : ℝ) (d : ℝ × ℝ), ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ expostOpenSquare ∧
      0 < expostDot (expostNormal r₀ C (x + δ • d)) v := by
    intro _ d
    have h1 := expost_small_pos hv1 (expostDot (C d) v)
    obtain ⟨δ, h2, h3, h4⟩ := ((expost_eventually_right (expostOpenSquare_line hx d)).and
      ((expost_eventually_right h1).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))).exists
    exact ⟨δ, h4, h2, by rwa [expostNormal_line]⟩
  refine expost_critical_of_line hq' hy hx (d := v) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hy v), self_mem_nhdsWithin]
      with s hs hs0
    have hs0' : 0 < s := hs0
    obtain ⟨d, hd1, hd2⟩ := hdir s hs0'.ne'
    obtain ⟨δ, hδ, hz, hzv⟩ := hpt s d
    have h1 : q (x + δ • d) y := (h _ hz).1 (by
      rw [add_sub_cancel_left, expostDot_smul, ← hn, hd1]
      linarith)
    have h2 : q (x + δ • d) (y + s • v) := by
      by_contra h2
      have h3 := hq' _ hz y hy _ hs h1 h2
      rw [expostDot_line] at h3
      nlinarith [mul_pos hs0' hzv]
    by_contra h4
    have h5 := hq _ hs _ hz x hx h2 h4
    rw [expostDot_line, hd2] at h5
    linarith
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hy (-v)), self_mem_nhdsWithin]
      with s hs hs0 h4
    have hs0' : 0 < s := hs0
    have e : y + s • -v = y + (-s) • v := by rw [smul_neg, neg_smul]
    rw [e] at hs h4
    obtain ⟨d, hd1, hd2⟩ := hdir (-s) (neg_ne_zero.2 hs0'.ne')
    obtain ⟨δ, hδ, hz, hzv⟩ := hpt s (-d)
    have hneg : ∀ m : ℝ × ℝ, expostDot m (-d) = -expostDot m d := by
      intro m
      simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
      ring
    have h1 : ¬ q (x + δ • -d) y := (h _ hz).2 (by
      rw [add_sub_cancel_left, expostDot_smul, ← hn, hneg, hd1]
      linarith)
    have h2 : ¬ q (x + δ • -d) (y + (-s) • v) := by
      intro h2
      have h3 := hq' _ hz _ hs y hy h2 h1
      rw [expostDot_line] at h3
      nlinarith [mul_pos hs0' hzv]
    have h5 := hq _ hs x hx _ hz h4 h2
    rw [expostDot_line, hneg, hd2] at h5
    linarith

/-- The sign condition for constancy: at all signals the number `(B Y) ⬝ X` and the number
`(C X) ⬝ Y` have opposite signs, where `X` is a direction in which agent 1 is indifferent, given the
signal `y` of agent 2, and `Y` a direction in which agent 2 is indifferent, given `x`. -/
def IsExPostTwisted (n₀ r₀ : ℝ × ℝ) (B C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) : Prop :=
  ∀ x ∈ expostOpenSquare, ∀ y ∈ expostOpenSquare,
    expostDot (B (expostRot (expostNormal r₀ C x))) (expostRot (expostNormal n₀ B y)) *
      expostDot (C (expostRot (expostNormal n₀ B y))) (expostRot (expostNormal r₀ C x)) < 0

/-- Under the sign condition no signal is critical. -/
theorem expost_no_critical (hs : IsExPostTwisted n₀ r₀ B C)
    (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare) :
    ¬ IsExPostCritical (expostNormal n₀ B) q x y := by
  intro h
  have hrot : ∀ m : ℝ × ℝ, expostDot m (expostRot m) = 0 := by
    intro m
    simp only [expostDot, expostRot]
    ring
  obtain ⟨l, hx1, hl⟩ := ((expost_eventually_right (expostOpenSquare_line hx
    (expostRot (expostNormal n₀ B y)))).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hl' : 0 < l := hl
  set X := expostRot (expostNormal n₀ B y) with hX
  -- `x + l X` is critical at `y` as well
  have h1 : IsExPostCritical (expostNormal n₀ B) q (x + l • X) y := by
    intro z hz
    have e : expostDot (expostNormal n₀ B y) (z - (x + l • X)) =
        expostDot (expostNormal n₀ B y) (z - x) := by
      rw [expostDot_sub, expostDot_line, hX, hrot, expostDot_sub]
      ring
    rw [e]
    exact h z hz
  obtain ⟨p, hy1, hp⟩ := ((expost_eventually_right (expostOpenSquare_line hy
    (expostRot (expostNormal r₀ C (x + l • X))))).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hp' : 0 < p := hp
  have hs1 := hs _ hx1 y hy
  have hs0 := hs _ hx y hy
  have hγ := (mul_ne_zero_iff.1 hs1.ne).2
  have h2 := expost_critical_transport hq hq' hx1 hy h1 hp' hy1 hγ
  have h3 := expost_critical_swap hq hq' hx hy h (mul_ne_zero_iff.1 hs0.ne).1
  rw [← hX] at hs1
  set Y := expostRot (expostNormal r₀ C (x + l • X)) with hY
  -- the relative utilities at the profile `(x, y + p Y)`
  have e1 : expostDot (expostNormal n₀ B (y + p • Y)) (x - (x + l • X)) =
      -(l * p) * expostDot (B Y) X := by
    have : x - (x + l • X) = (-l) • X := by rw [sub_add_cancel_left, neg_smul]
    rw [this, expostDot_smul, expostNormal_line, hX, hrot]
    ring
  have e2 : expostDot (expostNormal r₀ C x) (y + p • Y - y) = -(l * p) * expostDot (C X) Y := by
    have h4 := expostNormal_line r₀ C x X Y l
    rw [show expostDot (expostNormal r₀ C (x + l • X)) Y = 0 from hrot _] at h4
    rw [add_sub_cancel_left, expostDot_smul]
    have : expostDot (expostNormal r₀ C x) Y = -(l * expostDot (C X) Y) := by linarith
    rw [this]
    ring
  have hlp := mul_pos hl' hp'
  rcases mul_neg_iff.1 hs1 with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · exact (h2 x hx).2 (by rw [e1]; nlinarith) ((h3 _ hy1).1 (by rw [e2]; nlinarith))
  · exact (h3 _ hy1).2 (by rw [e2]; nlinarith) ((h2 x hx).1 (by rw [e1]; nlinarith))

/-- **Only constant rules are ex post incentive-compatible** (Börgers, p. 162, the finding of
Jehiel, Meyer-ter-Vehn, Moldovanu and Zame, for an explicit class of utility functions). Two agents
with signals in the open square, two alternatives `True` and `False`; the relative utilities of the
agents are `(n₀ + B y) ⬝ x` and `(r₀ + C x) ⬝ y`. Under the sign condition `IsExPostTwisted`, the
rule of every ex post incentive-compatible mechanism, with arbitrary transfers, is constant. -/
theorem claim_9_4_only_constant (hs : IsExPostTwisted n₀ r₀ B C)
    {v : Fin 2 → Prop → (Fin 2 → expostOpenSquare) → ℝ}
    (hv0 : ∀ θ, v 0 True θ - v 0 False θ = expostDot (expostNormal n₀ B (θ 1)) (θ 0))
    (hv1 : ∀ θ, v 1 True θ - v 1 False θ = expostDot (expostNormal r₀ C (θ 0)) (θ 1))
    {f : (Fin 2 → expostOpenSquare) → Prop} {t : Fin 2 → (Fin 2 → expostOpenSquare) → ℝ}
    (h : IsExPostIC (Θ := fun _ => expostOpenSquare) v f t) : ∀ θ θ', f θ = f θ' := by
  classical
  let q : ℝ × ℝ → ℝ × ℝ → Prop := fun x y =>
    ∃ (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare), f ![⟨x, hx⟩, ⟨y, hy⟩]
  have hqf : ∀ θ, q (θ 0) (θ 1) ↔ f θ := by
    intro θ
    have e : ![(⟨θ 0, (θ 0).2⟩ : expostOpenSquare), ⟨θ 1, (θ 1).2⟩] = θ := by
      funext i
      fin_cases i <;> rfl
    exact ⟨fun ⟨_, _, h⟩ => e ▸ h, fun h => ⟨(θ 0).2, (θ 1).2, e.symm ▸ h⟩⟩
  -- monotonicity in the signal of one agent
  have key : ∀ (i : Fin 2) (θ : Fin 2 → expostOpenSquare) (y : expostOpenSquare), f θ →
      ¬ f (update θ i y) → v i True (update θ i y) - v i False (update θ i y) ≤
        v i True θ - v i False θ := by
    intro i θ y h1 h2
    have h3 := h i θ y
    have h4 := h i (update θ i y) (θ i)
    rw [update_idem, update_eq_self] at h4
    unfold expostPayoff at h3 h4
    rw [eq_true h1, eq_false h2] at h3 h4
    linarith
  have hq : IsExPostMonotone (expostNormal n₀ B) q := by
    rintro y hy u hu u' hu' ⟨_, _, h1⟩ h2
    have h3 := key 0 ![⟨u, hu⟩, ⟨y, hy⟩] ⟨u', hu'⟩ h1
    have e : update ![(⟨u, hu⟩ : expostOpenSquare), ⟨y, hy⟩] 0 ⟨u', hu'⟩ =
        ![⟨u', hu'⟩, ⟨y, hy⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e, hv0, hv0] at h3
    exact h3 fun h4 => h2 ⟨hu', hy, h4⟩
  have hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y := by
    rintro x hx u hu u' hu' ⟨_, _, h1⟩ h2
    have h3 := key 1 ![⟨x, hx⟩, ⟨u, hu⟩] ⟨u', hu'⟩ h1
    have e : update ![(⟨x, hx⟩ : expostOpenSquare), ⟨u, hu⟩] 1 ⟨u', hu'⟩ =
        ![⟨x, hx⟩, ⟨u', hu'⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e, hv1, hv1] at h3
    exact h3 fun h4 => h2 ⟨hx, hu', h4⟩
  have hs' : IsExPostTwisted r₀ n₀ C B := fun y hy x hx => by
    rw [mul_comm]
    exact hs x hx y hy
  -- constancy in each argument
  have c1 : ∀ y ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
      q u y → q u' y := by
    intro y hy u hu u' hu' h1
    by_contra h2
    obtain ⟨x, hx, hc⟩ := expost_exists_critical hq hy hu hu' h1 h2
    exact expost_no_critical hs hq hq' hx hy hc
  have c2 : ∀ x ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
      q x u → q x u' := by
    intro x hx u hu u' hu' h1
    by_contra h2
    obtain ⟨y, hy, hc⟩ := expost_exists_critical hq' hx hu hu' h1 h2
    exact expost_no_critical hs' hq' hq hy hx hc
  have c3 : ∀ θ θ', f θ → f θ' := fun θ θ' h1 => (hqf θ').1
    (c2 _ (θ' 0).2 _ (θ 1).2 _ (θ' 1).2 (c1 _ (θ 1).2 _ (θ 0).2 _ (θ' 0).2 ((hqf θ).2 h1)))
  exact fun θ θ' => propext ⟨c3 θ θ', c3 θ' θ⟩

/-- The utilities of the instance: from the alternative `True` agent 1 has `x₁ + x₂ y₁` and agent 2
has `y₁ + y₂ (1 + x₂)`; from `False` both have zero. -/
noncomputable def expostTwistedUtility (i : Fin 2) (o : Prop)
    (θ : Fin 2 → expostOpenSquare) : ℝ :=
  open Classical in if o then (if i = 0 then (θ 0).1.1 + (θ 0).1.2 * (θ 1).1.1 else
    (θ 1).1.1 + (θ 1).1.2 * (1 + (θ 0).1.2)) else 0

/-- **An instance of `claim_9_4_only_constant`** (Börgers, p. 162): if the utilities from `a` are
`x₁ + x₂ y₁` and `y₁ + y₂ (1 + x₂)` and those from `b` are zero, then no matter which transfers are
used, only constant rules are ex post incentive-compatible. -/
theorem claim_9_4_only_constant_instance {f : (Fin 2 → expostOpenSquare) → Prop}
    {t : Fin 2 → (Fin 2 → expostOpenSquare) → ℝ}
    (h : IsExPostIC (Θ := fun _ => expostOpenSquare) expostTwistedUtility f t) :
    ∀ θ θ', f θ = f θ' := by
  let B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.inr ℝ ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)
  let C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.inr ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ)
  have hB : ∀ z, B z = (0, z.1) := fun _ => rfl
  have hC : ∀ z, C z = (0, z.2) := fun _ => rfl
  refine claim_9_4_only_constant (n₀ := (1, 0)) (r₀ := (1, 1)) (B := B) (C := C) ?_ ?_ ?_ h
  · rintro x ⟨-, hx, -⟩ y -
    simp only [expostDot, expostRot, expostNormal, hB, hC, Prod.fst_add, Prod.snd_add]
    have : 0 < x.2 := hx
    linarith
  · intro θ
    simp only [expostTwistedUtility, expostDot, expostNormal, hB, Prod.fst_add, Prod.snd_add,
      ↓reduceIte]
    ring
  · intro θ
    simp only [expostTwistedUtility, expostDot, expostNormal, hC, Prod.fst_add, Prod.snd_add,
      ↓reduceIte, one_ne_zero]
    ring

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex post equilibria of a second-price auction with common values

Problem 9.6(b) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163). Two agents
observe signals `x` and `y`; the object is worth `x + y` to both. In a second-price auction with
minimum bid zero the higher bid wins and pays the lower bid. A tie is broken by a lottery in which
the bidder wins with a fixed probability `ρ` strictly between zero and one.

* `expost_auction_iff`: a pair of bidding strategies is an ex post equilibrium if and only if for
  every pair of signals the common value lies between the two bids.
* `problem_9_b`: all ex post equilibria for arbitrary sets of signals. With `φ x = b₁ x - x` and
  `ψ y = b₂ y - y` the condition is that `ψ` is a generalised inverse of `φ`.
* `problem_9_b_interval`: for signals in `[0, 1]` a strategy `b₁` is part of an equilibrium if and
  only if `φ`, truncated to `[0, 1]`, is increasing; `problem_9_b_reply` lists all replies `b₂`.
* `problem_9_b_symmetric`: the only symmetric equilibrium is to bid twice the own signal;
  `problem_9_b_linear` and `problem_9_b_degenerate` give other equilibria.
-/

namespace Borgers.VotingInterdependence

/-- The payoff of a bidder in the second-price auction for an object of value `v`: `b` is the own
bid, `b'` the bid of the other agent and `ρ` the probability to win a tie. -/
noncomputable def expostAuctionPayoff (ρ v b b' : ℝ) : ℝ :=
  if b' < b then v - b' else if b < b' then 0 else ρ * (v - b')

/-- Ex post equilibrium of the second-price auction with minimum bid zero for signals in `X` and
`Y`: bids are nonnegative, and for every pair of signals the bid of each agent is optimal among all
nonnegative bids given the bid of the other agent. -/
def IsExPostAuctionEquilibrium (ρ : ℝ) (X Y : Set ℝ) (b₁ b₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ d, 0 ≤ d →
    expostAuctionPayoff ρ (x + y) d (b₂ y) ≤ expostAuctionPayoff ρ (x + y) (b₁ x) (b₂ y) ∧
    expostAuctionPayoff (1 - ρ) (x + y) d (b₁ x) ≤
      expostAuctionPayoff (1 - ρ) (x + y) (b₂ y) (b₁ x)

/-- A nonnegative bid `b` is optimal against `b'` if and only if it wins when the value is above
`b'` and loses when the value is below `b'`. -/
theorem expost_auction_best {ρ v b b' : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hv : 0 ≤ v) :
    (∀ d, 0 ≤ d → expostAuctionPayoff ρ v d b' ≤ expostAuctionPayoff ρ v b b') ↔
      (b' < v → b' < b) ∧ (v < b' → b < b') := by
  unfold expostAuctionPayoff
  constructor
  · intro h
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · by_contra hb
      have h2 := h (max 0 (b' + 1)) (le_max_left _ _)
      have h3 : b' < max 0 (b' + 1) := lt_max_of_lt_right (by linarith)
      simp only [h3, hb, ↓reduceIte] at h2
      split_ifs at h2
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)]
    · by_contra hb
      have h2 := h 0 le_rfl
      have h3 : ¬ b' < 0 := by linarith
      have h4 : (0 : ℝ) < b' := by linarith
      simp only [h3, h4, hb, ↓reduceIte] at h2
      split_ifs at h2
      · linarith
      · nlinarith [mul_pos h0 (sub_pos.2 hlt)]
  · rintro ⟨h2, h3⟩ d -
    rcases lt_trichotomy b' v with h | rfl | h
    · have h4 := h2 h
      simp only [h4, ↓reduceIte]
      split_ifs
      · linarith
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h)]
    · split_ifs <;> simp
    · have h4 := h3 h
      simp only [h4, h4.asymm, ↓reduceIte]
      split_ifs
      · linarith
      · linarith
      · nlinarith [mul_pos h0 (sub_pos.2 h)]

/-- **Problem 9.6(b)**, first step: bidding strategies form an ex post equilibrium if and only if
for every pair of signals the common value lies between the lower and the higher bid. -/
theorem expost_auction_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) (b₁ b₂ : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X Y b₁ b₂ ↔
      (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y,
        min (b₁ x) (b₂ y) ≤ x + y ∧ x + y ≤ max (b₁ x) (b₂ y) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have hv : 0 ≤ x + y := add_nonneg (hX x hx) (hY y hy)
  have e : (∀ d, 0 ≤ d →
      expostAuctionPayoff ρ (x + y) d (b₂ y) ≤ expostAuctionPayoff ρ (x + y) (b₁ x) (b₂ y) ∧
      expostAuctionPayoff (1 - ρ) (x + y) d (b₁ x) ≤
        expostAuctionPayoff (1 - ρ) (x + y) (b₂ y) (b₁ x)) ↔
      ((b₂ y < x + y → b₂ y < b₁ x) ∧ (x + y < b₂ y → b₁ x < b₂ y)) ∧
      ((b₁ x < x + y → b₁ x < b₂ y) ∧ (x + y < b₁ x → b₂ y < b₁ x)) := by
    rw [← expost_auction_best h0 h1 hv, ← expost_auction_best (sub_pos.2 h1) (by linarith) hv]
    exact ⟨fun h => ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩,
      fun h d hd => ⟨h.1 d hd, h.2 d hd⟩⟩
  rw [e, min_le_iff, le_max_iff]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    constructor
    · by_contra h
      rw [not_or, not_le, not_le] at h
      exact absurd (h3 h.2) (h5 h.1).asymm
    · by_contra h
      rw [not_or, not_le, not_le] at h
      exact absurd (h2 h.2) (h4 h.1).asymm
  · rintro ⟨h2, h3⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · exact h.trans_le (h3.resolve_right (not_le.2 h))
    · exact (h2.resolve_right (not_le.2 h)).trans_lt h
    · exact h.trans_le (h3.resolve_left (not_le.2 h))
    · exact (h2.resolve_left (not_le.2 h)).trans_lt h

/-- **Problem 9.6(b)** (Börgers, p. 163): all ex post equilibria, for arbitrary sets of nonnegative
signals. Nonnegative strategies form an equilibrium if and only if, for all signals `x` and `y`,
`y < b₁ x - x` implies `b₂ y - y ≤ x` and `b₁ x - x < y` implies `x ≤ b₂ y - y`: the function
`b₂ y - y` is a generalised inverse of the function `b₁ x - x`. -/
theorem problem_9_b {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) (b₁ b₂ : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X Y b₁ b₂ ↔
      (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y,
        (y < b₁ x - x → b₂ y - y ≤ x) ∧ (b₁ x - x < y → x ≤ b₂ y - y) := by
  rw [expost_auction_iff h0 h1 hX hY]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [min_le_iff, le_max_iff]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h2 with h2 | h2 <;> linarith
    · rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨h2, h3⟩
    constructor
    · by_contra h
      rw [not_or, not_le, not_le] at h
      linarith [h2 (by linarith), h.2]
    · by_contra h
      rw [not_or, not_le, not_le] at h
      linarith [h3 (by linarith), h.2]

/-- **Problem 9.6(b)**, the equilibrium replies for signals in `[0, 1]`: given a nonnegative `b₁`,
the strategies `b₂` which form an equilibrium with it are those for which `b₂ y - y` is an upper
bound of the signals `x` with `b₁ x - x < y` and a lower bound of those with `y < b₁ x - x`. -/
theorem problem_9_b_reply {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ b₂ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₁ x) :
    IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ b₂ ↔
      ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₂ y ∧
        b₂ y - y ∈ upperBounds {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y} ∧
        b₂ y - y ∈ lowerBounds {x ∈ Set.Icc (0 : ℝ) 1 | y < b₁ x - x} := by
  rw [problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1)]
  constructor
  · rintro ⟨-, h2, h3⟩ y hy
    exact ⟨h2 y hy, fun x hx => (h3 x hx.1 y hy).2 hx.2, fun x hx => (h3 x hx.1 y hy).1 hx.2⟩
  · intro h
    exact ⟨hb, fun y hy => (h y hy).1, fun x hx y hy =>
      ⟨fun h' => (h y hy).2.2 ⟨hx, h'⟩, fun h' => (h y hy).2.1 ⟨hx, h'⟩⟩⟩

/-- **Problem 9.6(b)**, the equilibrium strategies for signals in `[0, 1]`: a nonnegative strategy
`b₁` is part of an ex post equilibrium if and only if the function `b₁ x - x`, truncated to
`[0, 1]`, is increasing. -/
theorem problem_9_b_interval {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₁ x) :
    (∃ b₂, IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ b₂) ↔
      MonotoneOn (fun x => max 0 (min 1 (b₁ x - x))) (Set.Icc 0 1) := by
  constructor
  · rintro ⟨b₂, h⟩ x hx x' hx' hxx
    rcases hxx.eq_or_lt with rfl | hlt
    · exact le_rfl
    by_contra hc
    rw [not_le] at hc
    obtain ⟨y, hy1, hy2⟩ := exists_between hc
    have hy0 : 0 < y := (le_max_left _ _).trans_lt hy1
    have hy3 : b₁ x' - x' < y ∨ 1 < y := by
      have := (le_max_right _ _).trans_lt hy1
      rcases min_lt_iff.1 this with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hy4 : y < 1 ∧ y < b₁ x - x := by
      rcases lt_max_iff.1 hy2 with h | h
      · exact absurd h hy0.asymm
      · exact lt_min_iff.1 h
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0.le, hy4.1.le⟩
    have h2 := ((problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1) b₁ b₂).1 h).2.2
    have h3 := (h2 x hx y hyI).1 hy4.2
    have h4 := (h2 x' hx' y hyI).2 (hy3.resolve_right hy4.1.asymm)
    linarith
  · intro hm
    refine ⟨fun y => y + sSup (insert 0 {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y}), ?_⟩
    have hbdd : ∀ y, BddAbove (insert 0 {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y}) := by
      refine fun y => ⟨1, ?_⟩
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.2
    refine (problem_9_b_reply h0 h1 b₁ _ hb).2 fun y hy => ⟨?_, ?_, ?_⟩
    · exact add_nonneg hy.1 (le_csSup (hbdd y) (Set.mem_insert _ _))
    · intro x hx
      rw [add_sub_cancel_left]
      exact le_csSup (hbdd y) (Set.mem_insert_of_mem _ hx)
    · intro x hx
      rw [add_sub_cancel_left]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x' (rfl | hx')
      · exact hx.1.1
      · by_contra hlt
        rw [not_le] at hlt
        have h2 := hm hx.1 hx'.1 hlt.le
        have h3 : max 0 (min 1 (b₁ x' - x')) ≤ y :=
          max_le hy.1 ((min_le_right _ _).trans hx'.2.le)
        have h4 := (le_max_right _ _).trans (h2.trans h3)
        rcases min_le_iff.1 h4 with h5 | h5
        · have h6 : y = 1 := le_antisymm hy.2 h5
          have h7 : max 0 (min 1 (b₁ x' - x')) < y := by
            refine max_lt (by linarith) ?_
            exact (min_le_right _ _).trans_lt hx'.2
          have h8 : y ≤ max 0 (min 1 (b₁ x - x)) :=
            le_max_of_le_right (le_min h6.le hx.2.le)
          exact absurd (h8.trans h2) (not_le.2 h7)
        · exact absurd hx.2 (not_lt.2 h5)

/-- **Problem 9.6(b)**, symmetric equilibria: with a common set of signals the only strategy which
forms an ex post equilibrium with itself is to bid twice the own signal. -/
theorem problem_9_b_symmetric {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (b : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X X b b ↔ ∀ x ∈ X, b x = 2 * x := by
  rw [expost_auction_iff h0 h1 hX hX]
  constructor
  · rintro ⟨-, -, h⟩ x hx
    have h2 := h x hx x hx
    rw [min_self, max_self] at h2
    linarith [h2.1, h2.2]
  · intro h
    have hnn : ∀ x ∈ X, 0 ≤ b x := fun x hx => by
      rw [h x hx]
      linarith [hX x hx]
    refine ⟨hnn, hnn, fun x hx y hy => ?_⟩
    rw [h x hx, h y hy, min_le_iff, le_max_iff]
    constructor
    · rcases le_total x y with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases le_total x y with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- **Problem 9.6(b)**, a family of asymmetric equilibria: for every `l > 0` the strategies
`(1 + l) x` and `(1 + 1 / l) y` form an ex post equilibrium. -/
theorem problem_9_b_linear {ρ l : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hl : 0 < l) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) :
    IsExPostAuctionEquilibrium ρ X Y (fun x => (1 + l) * x) (fun y => (1 + 1 / l) * y) := by
  refine (problem_9_b h0 h1 hX hY _ _).2 ⟨fun x hx => ?_, fun y hy => ?_, fun x _ y _ => ?_⟩
  · have := hX x hx
    positivity
  · have := hY y hy
    positivity
  · have e : (1 + 1 / l) * y - y = y / l := by ring
    have e' : (1 + l) * x - x = x * l := by ring
    rw [e, e', div_le_iff₀ hl, le_div_iff₀ hl]
    exact ⟨le_of_lt, le_of_lt⟩

/-- **Problem 9.6(b)**, degenerate equilibria: agent 1 bids at least the highest possible value and
agent 2 bids zero, for signals in `[0, 1]`. Agent 1 always gets the object for free. -/
theorem problem_9_b_degenerate {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, x + 1 ≤ b₁ x) :
    IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ (fun _ => 0) := by
  refine (problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1) _ _).2
    ⟨fun x hx => ?_, fun _ _ => le_rfl, fun x hx y hy => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · linarith [hb x hx, hx.1]
  · linarith [hx.1, hy.1]
  · linarith [hb x hx, hy.2]

end Borgers.VotingInterdependence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex post incentive compatibility without money

Problem 9.6(c) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163). There are
two alternatives `a` and `b` and two agents. Agent `i` observes `θᵢ = (θᵢ_a, θᵢ_b)` in `[0, 1]²`;
his utility from `a` is `θ₁_a + θ₂_a` and his utility from `b` is `θᵢ_b`. There are no transfers.

`problem_9_c`: truth-telling is an ex post equilibrium of a deterministic direct mechanism if and
only if the mechanism is constant. The result holds for all types of the closed square, without
exceptions on its boundary.
-/

namespace Borgers.VotingInterdependence

/-- The type space `[0, 1]²` of Problem 9.6(c): the first component is the signal about the
alternative `a`, the second one the signal about `b`. -/
abbrev ExPostSquare := {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}

/-- The utility in Problem 9.6(c) of an agent with own type `x` if the type of the other agent is
`y`; the outcome `true` is the alternative `a` and `false` is `b`. -/
def expostSquareUtility (o : Bool) (x y : ExPostSquare) : ℝ :=
  if o then x.1.1 + y.1.1 else x.1.2

/-- Truth-telling is an ex post equilibrium of the deterministic direct mechanism `f`: whatever the
type of the other agent, no agent gains by a false report if the other agent is truthful. -/
def IsExPostWithoutMoney (f : ExPostSquare → ExPostSquare → Bool) : Prop :=
  (∀ x x' y, expostSquareUtility (f x' y) x y ≤ expostSquareUtility (f x y) x y) ∧
    ∀ x y y', expostSquareUtility (f x y') y x ≤ expostSquareUtility (f x y) y x

/-- The step for one agent: if the choice reacts to the reports of either agent only in the
direction of his ex post preferences, then it does not react to the reports of the first agent. -/
theorem expost_square_step {f : ExPostSquare → ExPostSquare → Bool}
    (h1 : ∀ x x' y, f x y = true → f x' y = false →
      x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2)
    (h2 : ∀ x y y', f x y = true → f x y' = false →
      y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2)
    (x x' y : ExPostSquare) (hx : f x y = true) (hx' : f x' y = false) : False := by
  let p₁ : ExPostSquare := ⟨(1, 0), by norm_num, by norm_num⟩
  let p₀ : ExPostSquare := ⟨(0, 1), by norm_num, by norm_num⟩
  let z : ExPostSquare := ⟨(3 / 4, 1), by norm_num, by norm_num⟩
  let y₀ : ExPostSquare := ⟨(0, 1 / 2), by norm_num, by norm_num⟩
  let y₁ : ExPostSquare := ⟨(1 / 2, 3 / 4), by norm_num, by norm_num⟩
  have e1 : f p₁ y = true := by
    by_contra h
    have h3 := (h1 _ _ _ hx (Bool.eq_false_iff.2 h)).2
    simp only [p₁] at h3
    linarith [y.2.1.1]
  have e0 : f p₀ y = false := by
    rcases y.2.1.2.lt_or_eq with hy | hy
    · by_contra h
      have h3 := (h1 _ _ _ (Bool.eq_true_of_not_eq_false h) hx').1
      simp only [p₀] at h3
      linarith
    · have h3 := (h1 _ _ _ hx hx').2
      have e : x' = p₀ := by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · change x'.1.1 = 0
          linarith [x'.2.1.1, x'.2.2.2]
        · change x'.1.2 = 1
          linarith [x'.2.1.1, x'.2.2.2]
      rwa [← e]
  have g1 : ∀ w : ExPostSquare, w.1.1 < w.1.2 → 0 < w.1.1 ∨ w.1.2 < 1 → f p₁ w = true := by
    intro w _ hw
    by_contra h
    have h3 := (h2 _ _ _ e1 (Bool.eq_false_iff.2 h)).2
    simp only [p₁] at h3
    rcases hw with hw | hw
    · linarith [w.2.2.2]
    · linarith [w.2.1.1]
  have g0 : ∀ w : ExPostSquare, w.1.1 < w.1.2 → f p₀ w = false := by
    intro w hw
    by_contra h
    have h3 := (h2 _ _ _ (Bool.eq_true_of_not_eq_false h) e0).1
    simp only [p₀] at h3
    linarith
  have hy₀ : y₀.1.1 < y₀.1.2 := by norm_num [y₀]
  have hy₁ : y₁.1.1 < y₁.1.2 := by norm_num [y₁]
  have k0 : f z y₀ = false := by
    by_contra h
    have h3 := (h1 _ _ _ (Bool.eq_true_of_not_eq_false h) (g0 y₀ hy₀)).1
    norm_num [z, y₀] at h3
  have k1 : f z y₁ = true := by
    by_contra h
    have h3 := (h1 _ _ _ (g1 y₁ hy₁ (Or.inl (by norm_num [y₁]))) (Bool.eq_false_iff.2 h)).2
    norm_num [z, y₁] at h3
  have h3 := (h2 _ _ _ k1 k0).2
  norm_num [z, y₀] at h3

/-- **Problem 9.6(c)** (Börgers, p. 163): truth-telling is an ex post equilibrium of a deterministic
direct mechanism without transfers if and only if the mechanism chooses the same alternative for
all types. -/
theorem problem_9_c (f : ExPostSquare → ExPostSquare → Bool) :
    IsExPostWithoutMoney f ↔ ∃ o, ∀ x y, f x y = o := by
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : ∀ x x' y, f x y = true → f x' y = false →
        x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2 := by
      intro x x' y hx hx'
      have e1 := h1 x x' y
      have e2 := h1 x' x y
      rw [hx, hx'] at e1 e2
      simpa [expostSquareUtility] using And.intro e1 e2
    have k2 : ∀ x y y', f x y = true → f x y' = false →
        y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2 := by
      intro x y y' hx hx'
      have e1 := h2 x y y'
      have e2 := h2 x y' y
      rw [hx, hx'] at e1 e2
      simp only [expostSquareUtility, Bool.false_eq_true, ↓reduceIte] at e1 e2
      exact ⟨by linarith, by linarith⟩
    have s1 : ∀ x x' y, f x y = f x' y := by
      intro x x' y
      by_contra h
      rcases Bool.eq_false_or_eq_true (f x y) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true (f x' y) with hx' | hx'
      · exact h (hx.trans hx'.symm)
      · exact expost_square_step k1 k2 x x' y hx hx'
      · exact expost_square_step k1 k2 x' x y hx' hx
      · exact h (hx.trans hx'.symm)
    have s2 : ∀ x y y', f x y = f x y' := by
      have k1' : ∀ x x' y, f y x = true → f y x' = false →
          x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2 := by
        intro x x' y hx hx'
        have := k2 y x x' hx hx'
        exact ⟨by linarith, by linarith⟩
      have k2' : ∀ x y y', f y x = true → f y' x = false →
          y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2 := by
        intro x y y' hx hx'
        have := k1 y y' x hx hx'
        exact ⟨by linarith, by linarith⟩
      intro x y y'
      by_contra h
      rcases Bool.eq_false_or_eq_true (f x y) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true (f x y') with hx' | hx'
      · exact h (hx.trans hx'.symm)
      · exact expost_square_step (f := fun y x => f x y) k1' k2' y y' x hx hx'
      · exact expost_square_step (f := fun y x => f x y) k1' k2' y' y x hx' hx
      · exact h (hx.trans hx'.symm)
    let o : ExPostSquare := ⟨(0, 0), by norm_num, by norm_num⟩
    exact ⟨f o o, fun x y => (s1 x o y).trans (s2 o y o)⟩
  · rintro ⟨o, ho⟩
    exact ⟨fun x x' y => by rw [ho, ho], fun x y y' => by rw [ho, ho]⟩

end Borgers.VotingInterdependence

set_option linter.style.longLine false
#print axioms Borgers.VotingInterdependence.LinearPref
#print axioms Borgers.VotingInterdependence.StrictlyPrefers
#print axioms Borgers.VotingInterdependence.PrefProfile
#print axioms Borgers.VotingInterdependence.pref_total
#print axioms Borgers.VotingInterdependence.pref_refl
#print axioms Borgers.VotingInterdependence.pref_trans
#print axioms Borgers.VotingInterdependence.pref_antisymm
#print axioms Borgers.VotingInterdependence.strictlyPrefers_iff
#print axioms Borgers.VotingInterdependence.strictlyPrefers_iff_not
#print axioms Borgers.VotingInterdependence.exists_linearPref
#print axioms Borgers.VotingInterdependence.exists_top
#print axioms Borgers.VotingInterdependence.tierPref
#print axioms Borgers.VotingInterdependence.tierPref_iff
#print axioms Borgers.VotingInterdependence.DirectMechanism
#print axioms Borgers.VotingInterdependence.IsDSIC
#print axioms Borgers.VotingInterdependence.IsDictatorial
#print axioms Borgers.VotingInterdependence.IsMonotone
#print axioms Borgers.VotingInterdependence.IsSetMonotone
#print axioms Borgers.VotingInterdependence.RespectsUnanimity
#print axioms Borgers.VotingInterdependence.IsDSICOn
#print axioms Borgers.VotingInterdependence.IsDictatorialOn
#print axioms Borgers.VotingInterdependence.IsMonotoneOn
#print axioms Borgers.VotingInterdependence.IsSetMonotoneOn
#print axioms Borgers.VotingInterdependence.RespectsUnanimityOn
#print axioms Borgers.VotingInterdependence.isDSICOn_univ
#print axioms Borgers.VotingInterdependence.isDictatorialOn_univ
#print axioms Borgers.VotingInterdependence.isMonotoneOn_univ
#print axioms Borgers.VotingInterdependence.isSetMonotoneOn_univ
#print axioms Borgers.VotingInterdependence.respectsUnanimityOn_univ
#print axioms Borgers.VotingInterdependence.IsDSICOn.mono
#print axioms Borgers.VotingInterdependence.IsDominantStrategyProfile
#print axioms Borgers.VotingInterdependence.claim_8_2_revelation_principle
#print axioms Borgers.VotingInterdependence.claim_8_2_truth_dominant
#print axioms Borgers.VotingInterdependence.dsic_single_change
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_2
#print axioms Borgers.VotingInterdependence.proposition_8_2
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_3
#print axioms Borgers.VotingInterdependence.proposition_8_3
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_4
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_4_onto
#print axioms Borgers.VotingInterdependence.proposition_8_4
#print axioms Borgers.VotingInterdependence.topPrefOf
#print axioms Borgers.VotingInterdependence.topPrefOf_top
#print axioms Borgers.VotingInterdependence.exists_pref_top
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_2_fails
#print axioms Borgers.VotingInterdependence.problem_8_a_proposition_8_4_fails
#print axioms Borgers.VotingInterdependence.problem_8_c
#print axioms Borgers.VotingInterdependence.placeTwo
#print axioms Borgers.VotingInterdependence.placeThree
#print axioms Borgers.VotingInterdependence.placeTwo_fst
#print axioms Borgers.VotingInterdependence.placeTwo_snd
#print axioms Borgers.VotingInterdependence.placeTwo_other
#print axioms Borgers.VotingInterdependence.placeThree_fst
#print axioms Borgers.VotingInterdependence.placeThree_snd
#print axioms Borgers.VotingInterdependence.placeThree_trd
#print axioms Borgers.VotingInterdependence.placeThree_other
#print axioms Borgers.VotingInterdependence.switchedProfile
#print axioms Borgers.VotingInterdependence.raisedProfile
#print axioms Borgers.VotingInterdependence.profile_8_7
#print axioms Borgers.VotingInterdependence.profile_8_8
#print axioms Borgers.VotingInterdependence.profile_8_9
#print axioms Borgers.VotingInterdependence.profile_8_1
#print axioms Borgers.VotingInterdependence.figure_8_2
#print axioms Borgers.VotingInterdependence.figure_8_3
#print axioms Borgers.VotingInterdependence.figure_8_4
#print axioms Borgers.VotingInterdependence.all_switched
#print axioms Borgers.VotingInterdependence.pivotal_agent
#print axioms Borgers.VotingInterdependence.figure_8_8
#print axioms Borgers.VotingInterdependence.figure_8_7
#print axioms Borgers.VotingInterdependence.figure_8_9
#print axioms Borgers.VotingInterdependence.figure_8_1
#print axioms Borgers.VotingInterdependence.dictator_for
#print axioms Borgers.VotingInterdependence.dictatorial_of_monotone_fin
#print axioms Borgers.VotingInterdependence.proposition_8_5_general
#print axioms Borgers.VotingInterdependence.exists_three_of_card
#print axioms Borgers.VotingInterdependence.proposition_8_5
#print axioms Borgers.VotingInterdependence.claim_8_2_sufficiency
#print axioms Borgers.VotingInterdependence.proposition_8_1_general
#print axioms Borgers.VotingInterdependence.proposition_8_1
#print axioms Borgers.VotingInterdependence.dictatorship
#print axioms Borgers.VotingInterdependence.dictatorship_best
#print axioms Borgers.VotingInterdependence.proposition_8_1_instance
#print axioms Borgers.VotingInterdependence.claim_8_2_irrelevant_alternatives
#print axioms Borgers.VotingInterdependence.restrictPref
#print axioms Borgers.VotingInterdependence.exists_extendPref
#print axioms Borgers.VotingInterdependence.claim_8_2_range
#print axioms Borgers.VotingInterdependence.gibbard_satterthwaite_utility_form
#print axioms Borgers.VotingInterdependence.votes
#print axioms Borgers.VotingInterdependence.majorityRule
#print axioms Borgers.VotingInterdependence.majorityRule_swap
#print axioms Borgers.VotingInterdependence.votes_add
#print axioms Borgers.VotingInterdependence.pref_eq_of_two
#print axioms Borgers.VotingInterdependence.majority_truthful
#print axioms Borgers.VotingInterdependence.claim_8_2_majority_dsic
#print axioms Borgers.VotingInterdependence.majorityRule_unanimous
#print axioms Borgers.VotingInterdependence.claim_8_2_majority_range
#print axioms Borgers.VotingInterdependence.exists_lone_voter
#print axioms Borgers.VotingInterdependence.claim_8_2_majority_not_dictatorial
#print axioms Borgers.VotingInterdependence.claim_8_2_majority_not_dictatorial_of_three
#print axioms Borgers.VotingInterdependence.claim_8_2_majority_not_dictatorial_printed_false
#print axioms Borgers.VotingInterdependence.claim_8_2_exact_number
#print axioms Borgers.VotingInterdependence.problem_8_b
#print axioms Borgers.VotingInterdependence.bestOf
#print axioms Borgers.VotingInterdependence.bestOf_spec
#print axioms Borgers.VotingInterdependence.bestOf_eq
#print axioms Borgers.VotingInterdependence.IsSinglePeakedAt
#print axioms Borgers.VotingInterdependence.IsSinglePeaked
#print axioms Borgers.VotingInterdependence.singlePeakedProfiles
#print axioms Borgers.VotingInterdependence.IsSinglePeakedAt.between
#print axioms Borgers.VotingInterdependence.IsSinglePeaked.at_bestOf
#print axioms Borgers.VotingInterdependence.exists_singlePeaked
#print axioms Borgers.VotingInterdependence.exists_singlePeaked_profile
#print axioms Borgers.VotingInterdependence.isSinglePeaked_iff_mwg
#print axioms Borgers.VotingInterdependence.isSinglePeaked_fin_iff
#print axioms Borgers.VotingInterdependence.IsSinglePeakedPrinted
#print axioms Borgers.VotingInterdependence.singlePeaked_printed_iff
#print axioms Borgers.VotingInterdependence.singlePeaked_printed_no_onto
#print axioms Borgers.VotingInterdependence.claim_8_3_interior_not_worst
#print axioms Borgers.VotingInterdependence.claim_8_3_figure_8_1
#print axioms Borgers.VotingInterdependence.countAbove
#print axioms Borgers.VotingInterdependence.medianOf
#print axioms Borgers.VotingInterdependence.le_medianOf_iff
#print axioms Borgers.VotingInterdependence.countAbove_update
#print axioms Borgers.VotingInterdependence.median_between
#print axioms Borgers.VotingInterdependence.claim_8_3_median_range
#print axioms Borgers.VotingInterdependence.medianRule
#print axioms Borgers.VotingInterdependence.phantomMedian
#print axioms Borgers.VotingInterdependence.countAbove_elim
#print axioms Borgers.VotingInterdependence.le_phantomMedian_iff
#print axioms Borgers.VotingInterdependence.medianRule_eq_phantomMedian
#print axioms Borgers.VotingInterdependence.phantomMedian_dsic
#print axioms Borgers.VotingInterdependence.phantomMedian_range
#print axioms Borgers.VotingInterdependence.phantomMedian_exchange
#print axioms Borgers.VotingInterdependence.phantomMedian_not_dictatorial
#print axioms Borgers.VotingInterdependence.proposition_8_6_odd
#print axioms Borgers.VotingInterdependence.proposition_8_6_even
#print axioms Borgers.VotingInterdependence.proposition_8_6
#print axioms Borgers.VotingInterdependence.claim_8_3_proposition_8_5_fails
#print axioms Borgers.VotingInterdependence.proposition_8_6_one_agent_printed_false
#print axioms Borgers.VotingInterdependence.problem_8_d_phantoms
#print axioms Borgers.VotingInterdependence.limitedRule
#print axioms Borgers.VotingInterdependence.problem_8_d
#print axioms Borgers.VotingInterdependence.proposition_8_6_instance
#print axioms Borgers.VotingInterdependence.tradeUtility
#print axioms Borgers.VotingInterdependence.fixedPriceRule
#print axioms Borgers.VotingInterdependence.claim_8_3_fixed_price
#print axioms Borgers.VotingInterdependence.CompromiseTypes
#print axioms Borgers.VotingInterdependence.CompromiseTypes.mk
#print axioms Borgers.VotingInterdependence.CompromiseTypes.density
#print axioms Borgers.VotingInterdependence.CompromiseTypes.measurable_density
#print axioms Borgers.VotingInterdependence.CompromiseTypes.density_pos
#print axioms Borgers.VotingInterdependence.CompromiseTypes.integral_density
#print axioms Borgers.VotingInterdependence.CompromiseTypes.law
#print axioms Borgers.VotingInterdependence.uniformTypes
#print axioms Borgers.VotingInterdependence.CompromiseTypes.isProbabilityMeasure
#print axioms Borgers.VotingInterdependence.CompromiseTypes.law_ac_restrict
#print axioms Borgers.VotingInterdependence.CompromiseTypes.law_ac
#print axioms Borgers.VotingInterdependence.CompromiseTypes.ae_mem
#print axioms Borgers.VotingInterdependence.CompromiseTypes.restrict_ac
#print axioms Borgers.VotingInterdependence.CompromiseTypes.law_singleton
#print axioms Borgers.VotingInterdependence.CompromiseTypes.law_Ioo_pos
#print axioms Borgers.VotingInterdependence.CompromiseMechanism
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.mk
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qa
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qb
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qc
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.measurable_qa
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.measurable_qb
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.measurable_qc
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qa_nonneg
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qb_nonneg
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.qc_nonneg
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.sum_one
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.swap
#print axioms Borgers.VotingInterdependence.utilityOne
#print axioms Borgers.VotingInterdependence.utilityTwo
#print axioms Borgers.VotingInterdependence.IsBIC
#print axioms Borgers.VotingInterdependence.utilityOne_swap
#print axioms Borgers.VotingInterdependence.firstBestB
#print axioms Borgers.VotingInterdependence.firstBestB_comm
#print axioms Borgers.VotingInterdependence.firstBestB_mem
#print axioms Borgers.VotingInterdependence.measurable_firstBestB
#print axioms Borgers.VotingInterdependence.claim_8_4_welfare
#print axioms Borgers.VotingInterdependence.claim_8_4_efficient
#print axioms Borgers.VotingInterdependence.claim_8_4_public_good
#print axioms Borgers.VotingInterdependence.CompromiseTypes.ae_mem_prod
#print axioms Borgers.VotingInterdependence.CompromiseTypes.integrable_prod
#print axioms Borgers.VotingInterdependence.CompromiseTypes.integrable_law
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.le_one
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.integrable_qa
#print axioms Borgers.VotingInterdependence.CompromiseMechanism.integrable_qb
#print axioms Borgers.VotingInterdependence.utilityOne_eq
#print axioms Borgers.VotingInterdependence.expectedWelfare
#print axioms Borgers.VotingInterdependence.integrable_welfareOne
#print axioms Borgers.VotingInterdependence.integrable_welfareTwo
#print axioms Borgers.VotingInterdependence.integral_utilityOne
#print axioms Borgers.VotingInterdependence.integral_utilityTwo
#print axioms Borgers.VotingInterdependence.expectedWelfare_eq
#print axioms Borgers.VotingInterdependence.CompromiseTypes.ae_sum_ne_one
#print axioms Borgers.VotingInterdependence.firstBestWelfare
#print axioms Borgers.VotingInterdependence.firstBest_gap
#print axioms Borgers.VotingInterdependence.claim_8_4_first_best
#print axioms Borgers.VotingInterdependence.thresholdMechanism
#print axioms Borgers.VotingInterdependence.thresholdMechanism_isBIC
#print axioms Borgers.VotingInterdependence.firstBest_length
#print axioms Borgers.VotingInterdependence.firstBest_interim_integral
#print axioms Borgers.VotingInterdependence.ImplementsFirstBest
#print axioms Borgers.VotingInterdependence.ImplementsFirstBest.swap
#print axioms Borgers.VotingInterdependence.utilityOne_envelope
#print axioms Borgers.VotingInterdependence.utilityOne_top
#print axioms Borgers.VotingInterdependence.utilityOne_lower
#print axioms Borgers.VotingInterdependence.integrable_min
#print axioms Borgers.VotingInterdependence.integral_utilityOne_lower
#print axioms Borgers.VotingInterdependence.claim_8_4_impossibility
#print axioms Borgers.VotingInterdependence.claim_8_4_impossibility_welfare
#print axioms Borgers.VotingInterdependence.equalSplitMechanism
#print axioms Borgers.VotingInterdependence.equalSplit_utility
#print axioms Borgers.VotingInterdependence.compromise_prob_lt
#print axioms Borgers.VotingInterdependence.compromise_prob_pos
#print axioms Borgers.VotingInterdependence.problem_8_e_high
#print axioms Borgers.VotingInterdependence.problem_8_e_low
#print axioms Borgers.VotingInterdependence.problem_8_e
#print axioms Borgers.VotingInterdependence.softMechanism
#print axioms Borgers.VotingInterdependence.uniformTypes_law
#print axioms Borgers.VotingInterdependence.softMechanism_utility
#print axioms Borgers.VotingInterdependence.softMechanism_swap
#print axioms Borgers.VotingInterdependence.softMechanism_isBIC
#print axioms Borgers.VotingInterdependence.claim_8_4_impossibility_printed_false
#print axioms Borgers.VotingInterdependence.interdependentSquare
#print axioms Borgers.VotingInterdependence.interdependentExamplePayoff
#print axioms Borgers.VotingInterdependence.IsInterdependentExampleRule
#print axioms Borgers.VotingInterdependence.IsInterdependentExampleIC
#print axioms Borgers.VotingInterdependence.IsInterdependentExampleFirstBest
#print axioms Borgers.VotingInterdependence.interdependentExampleWelfare
#print axioms Borgers.VotingInterdependence.claim_9_2_first_best
#print axioms Borgers.VotingInterdependence.claim_9_2_constant_payment
#print axioms Borgers.VotingInterdependence.claim_9_2_two_reports
#print axioms Borgers.VotingInterdependence.equation_9_1
#print axioms Borgers.VotingInterdependence.claim_9_2_impossible
#print axioms Borgers.VotingInterdependence.claim_9_2_monotone
#print axioms Borgers.VotingInterdependence.claim_9_2_impossible_ae
#print axioms Borgers.VotingInterdependence.claim_9_2_implementable
#print axioms Borgers.VotingInterdependence.claim_9_2_dimension
#print axioms Borgers.VotingInterdependence.interdependentGain
#print axioms Borgers.VotingInterdependence.interdependentPriceRule
#print axioms Borgers.VotingInterdependence.interdependentExpectedWelfare
#print axioms Borgers.VotingInterdependence.interdependentPriceRule_mem
#print axioms Borgers.VotingInterdependence.interdependentPriceRule_measurable
#print axioms Borgers.VotingInterdependence.interdependentPriceRule_ic
#print axioms Borgers.VotingInterdependence.interdependentGain_abs_le
#print axioms Borgers.VotingInterdependence.interdependentGain_measurable
#print axioms Borgers.VotingInterdependence.interdependentGain_integrable
#print axioms Borgers.VotingInterdependence.interdependentExpectedWelfare_eq
#print axioms Borgers.VotingInterdependence.interdependentPriceRule_exists_max
#print axioms Borgers.VotingInterdependence.problem_9_a
#print axioms Borgers.VotingInterdependence.problem_9_a_independent
#print axioms Borgers.VotingInterdependence.interdependentUnitUniform
#print axioms Borgers.VotingInterdependence.interdependentUnitUniform_prob
#print axioms Borgers.VotingInterdependence.interdependentUnitUniform_integral
#print axioms Borgers.VotingInterdependence.problem_9_a_uniform
#print axioms Borgers.VotingInterdependence.problem_9_a_uniform_first_best
#print axioms Borgers.VotingInterdependence.interdependentCube
#print axioms Borgers.VotingInterdependence.interdependentCube_convex
#print axioms Borgers.VotingInterdependence.interdependentCube_update
#print axioms Borgers.VotingInterdependence.interdependent_line_deriv
#print axioms Borgers.VotingInterdependence.interdependentIndirect
#print axioms Borgers.VotingInterdependence.IsInterdependentTruthful
#print axioms Borgers.VotingInterdependence.interdependentTruthful_iff
#print axioms Borgers.VotingInterdependence.interdependent_line_subgradient
#print axioms Borgers.VotingInterdependence.interdependent_gradient
#print axioms Borgers.VotingInterdependence.interdependent_independence
#print axioms Borgers.VotingInterdependence.interdependent_deriv_zero
#print axioms Borgers.VotingInterdependence.interdependentValue
#print axioms Borgers.VotingInterdependence.interdependentWeight
#print axioms Borgers.VotingInterdependence.interdependentWelfare
#print axioms Borgers.VotingInterdependence.interdependentWelfare_eq
#print axioms Borgers.VotingInterdependence.IsInterdependentProfile
#print axioms Borgers.VotingInterdependence.interdependentProfile_update
#print axioms Borgers.VotingInterdependence.IsInterdependentRule
#print axioms Borgers.VotingInterdependence.IsInterdependentRule.mk
#print axioms Borgers.VotingInterdependence.IsInterdependentRule.measurable
#print axioms Borgers.VotingInterdependence.IsInterdependentRule.nonneg
#print axioms Borgers.VotingInterdependence.IsInterdependentRule.sum_one
#print axioms Borgers.VotingInterdependence.IsInterdependentRule.le_one
#print axioms Borgers.VotingInterdependence.IsInterdependentFirstBest
#print axioms Borgers.VotingInterdependence.interdependentProb
#print axioms Borgers.VotingInterdependence.IsInterdependentTransfer
#print axioms Borgers.VotingInterdependence.interdependentInterim
#print axioms Borgers.VotingInterdependence.IsInterdependentBIC
#print axioms Borgers.VotingInterdependence.interdependentOthers
#print axioms Borgers.VotingInterdependence.interdependentValue_update
#print axioms Borgers.VotingInterdependence.interdependentPayment
#print axioms Borgers.VotingInterdependence.interdependentProfile_ae
#print axioms Borgers.VotingInterdependence.interdependentSignal_measurable
#print axioms Borgers.VotingInterdependence.interdependentRule_measurable
#print axioms Borgers.VotingInterdependence.interdependentProb_integrable
#print axioms Borgers.VotingInterdependence.interdependentOthers_measurable
#print axioms Borgers.VotingInterdependence.interdependentOthers_abs_le
#print axioms Borgers.VotingInterdependence.interdependentOthers_integrable
#print axioms Borgers.VotingInterdependence.interdependentInterim_eq
#print axioms Borgers.VotingInterdependence.interdependentBIC_iff
#print axioms Borgers.VotingInterdependence.interdependentFirstBest_le
#print axioms Borgers.VotingInterdependence.interdependentFirstBest_truthful
#print axioms Borgers.VotingInterdependence.interdependentWelfare_measurable
#print axioms Borgers.VotingInterdependence.exists_interdependentFirstBest
#print axioms Borgers.VotingInterdependence.equation_9_7
#print axioms Borgers.VotingInterdependence.interdependentGradient
#print axioms Borgers.VotingInterdependence.interdependentGradient_apply
#print axioms Borgers.VotingInterdependence.interdependentIndirect_hasFDerivAt
#print axioms Borgers.VotingInterdependence.equation_9_10
#print axioms Borgers.VotingInterdependence.proposition_9_1_rigidity
#print axioms Borgers.VotingInterdependence.proposition_9_1_local
#print axioms Borgers.VotingInterdependence.interdependentWeight_ne_zero
#print axioms Borgers.VotingInterdependence.proposition_9_1
#print axioms Borgers.VotingInterdependence.interdependent_pi_null
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.mk
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.prob
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.density
#print axioms Borgers.VotingInterdependence.interdependentCube_eq_pi
#print axioms Borgers.VotingInterdependence.interdependentCube_measurableSet
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.ae_mem
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.null
#print axioms Borgers.VotingInterdependence.IsInterdependentPrior.pos
#print axioms Borgers.VotingInterdependence.interdependent_hyperplane_null
#print axioms Borgers.VotingInterdependence.interdependent_tie_null
#print axioms Borgers.VotingInterdependence.proposition_9_1_primitive_aux
#print axioms Borgers.VotingInterdependence.proposition_9_1_primitive
#print axioms Borgers.VotingInterdependence.proposition_9_1_positive
#print axioms Borgers.VotingInterdependence.claim_9_3_single_agent
#print axioms Borgers.VotingInterdependence.interdependent_weights_null
#print axioms Borgers.VotingInterdependence.claim_9_3_generic
#print axioms Borgers.VotingInterdependence.interdependentUniform
#print axioms Borgers.VotingInterdependence.interdependentUniform_eq_pi
#print axioms Borgers.VotingInterdependence.interdependentUniform_prob
#print axioms Borgers.VotingInterdependence.interdependentUniform_prior
#print axioms Borgers.VotingInterdependence.interdependentGap
#print axioms Borgers.VotingInterdependence.interdependentGap_continuous
#print axioms Borgers.VotingInterdependence.interdependentGap_update
#print axioms Borgers.VotingInterdependence.interdependentGap_ae_ne
#print axioms Borgers.VotingInterdependence.interdependentGapProb
#print axioms Borgers.VotingInterdependence.interdependentGapProb_eq
#print axioms Borgers.VotingInterdependence.interdependentGapProb_hasDerivAt
#print axioms Borgers.VotingInterdependence.interdependent_uniform_interim
#print axioms Borgers.VotingInterdependence.interdependent_uniform_fderiv
#print axioms Borgers.VotingInterdependence.interdependentWeightsTwo
#print axioms Borgers.VotingInterdependence.proposition_9_1_instance_two
#print axioms Borgers.VotingInterdependence.interdependentWeightsThree
#print axioms Borgers.VotingInterdependence.proposition_9_1_instance_three
#print axioms Borgers.VotingInterdependence.InterdependentCondition
#print axioms Borgers.VotingInterdependence.claim_9_3_condition_single_agent
#print axioms Borgers.VotingInterdependence.interdependent_corner
#print axioms Borgers.VotingInterdependence.claim_9_3_condition_two_agents
#print axioms Borgers.VotingInterdependence.claim_9_4_convex
#print axioms Borgers.VotingInterdependence.claim_9_4_determined
#print axioms Borgers.VotingInterdependence.claim_9_4_implementable
#print axioms Borgers.VotingInterdependence.claim_9_2_irrelevant_component
#print axioms Borgers.VotingInterdependence.claim_9_2_no_own_relevance
#print axioms Borgers.VotingInterdependence.interdependentWeightsForeign
#print axioms Borgers.VotingInterdependence.claim_9_2_extension_instance
#print axioms Borgers.VotingInterdependence.expostPayoff
#print axioms Borgers.VotingInterdependence.IsExPostIC
#print axioms Borgers.VotingInterdependence.IsExPostDominant
#print axioms Borgers.VotingInterdependence.IsExPostPrivate
#print axioms Borgers.VotingInterdependence.claim_9_4_dominant_expost
#print axioms Borgers.VotingInterdependence.claim_9_4_private_values
#print axioms Borgers.VotingInterdependence.claim_9_4_expost_not_dominant
#print axioms Borgers.VotingInterdependence.claim_9_4_beliefs
#print axioms Borgers.VotingInterdependence.claim_9_4_expost_sections
#print axioms Borgers.VotingInterdependence.claim_9_4_expost_implementable
#print axioms Borgers.VotingInterdependence.expostGroves
#print axioms Borgers.VotingInterdependence.IsExPostEfficient
#print axioms Borgers.VotingInterdependence.equation_9_6
#print axioms Borgers.VotingInterdependence.claim_9_3_vcg_misaligned
#print axioms Borgers.VotingInterdependence.equation_9_4
#print axioms Borgers.VotingInterdependence.claim_9_3_vcg_private
#print axioms Borgers.VotingInterdependence.expostExampleUtility
#print axioms Borgers.VotingInterdependence.claim_9_3_vcg_fails
#print axioms Borgers.VotingInterdependence.claim_9_4_linear_implementable
#print axioms Borgers.VotingInterdependence.claim_9_4_linear_nonconstant
#print axioms Borgers.VotingInterdependence.claim_9_4_dictator
#print axioms Borgers.VotingInterdependence.claim_9_4_dictator_others
#print axioms Borgers.VotingInterdependence.claim_9_4_dictator_not_expost
#print axioms Borgers.VotingInterdependence.claim_9_4_dictator_instance
#print axioms Borgers.VotingInterdependence.claim_9_1_one_dimension
#print axioms Borgers.VotingInterdependence.expostDot
#print axioms Borgers.VotingInterdependence.expostRot
#print axioms Borgers.VotingInterdependence.expostOpenSquare
#print axioms Borgers.VotingInterdependence.expostNormal
#print axioms Borgers.VotingInterdependence.IsExPostMonotone
#print axioms Borgers.VotingInterdependence.IsExPostCritical
#print axioms Borgers.VotingInterdependence.expostDot_line
#print axioms Borgers.VotingInterdependence.expostDot_sub
#print axioms Borgers.VotingInterdependence.expostDot_smul
#print axioms Borgers.VotingInterdependence.expostNormal_line
#print axioms Borgers.VotingInterdependence.expostOpenSquare_line
#print axioms Borgers.VotingInterdependence.expost_small_pos
#print axioms Borgers.VotingInterdependence.expost_eventually_right
#print axioms Borgers.VotingInterdependence.expost_exists_direction
#print axioms Borgers.VotingInterdependence.expost_critical_of_line
#print axioms Borgers.VotingInterdependence.expost_exists_critical
#print axioms Borgers.VotingInterdependence.expost_critical_transport
#print axioms Borgers.VotingInterdependence.expost_critical_swap
#print axioms Borgers.VotingInterdependence.IsExPostTwisted
#print axioms Borgers.VotingInterdependence.expost_no_critical
#print axioms Borgers.VotingInterdependence.claim_9_4_only_constant
#print axioms Borgers.VotingInterdependence.expostTwistedUtility
#print axioms Borgers.VotingInterdependence.claim_9_4_only_constant_instance
#print axioms Borgers.VotingInterdependence.expostAuctionPayoff
#print axioms Borgers.VotingInterdependence.IsExPostAuctionEquilibrium
#print axioms Borgers.VotingInterdependence.expost_auction_best
#print axioms Borgers.VotingInterdependence.expost_auction_iff
#print axioms Borgers.VotingInterdependence.problem_9_b
#print axioms Borgers.VotingInterdependence.problem_9_b_reply
#print axioms Borgers.VotingInterdependence.problem_9_b_interval
#print axioms Borgers.VotingInterdependence.problem_9_b_symmetric
#print axioms Borgers.VotingInterdependence.problem_9_b_linear
#print axioms Borgers.VotingInterdependence.problem_9_b_degenerate
#print axioms Borgers.VotingInterdependence.ExPostSquare
#print axioms Borgers.VotingInterdependence.expostSquareUtility
#print axioms Borgers.VotingInterdependence.IsExPostWithoutMoney
#print axioms Borgers.VotingInterdependence.expost_square_step
#print axioms Borgers.VotingInterdependence.problem_9_c
