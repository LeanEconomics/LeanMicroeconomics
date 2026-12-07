import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Adapted from Chapter 1 at commit 8a87501326fb23eeb3a93c74534b77ae17b6921f.

# Choice, preference, and utility

Kreps I, §1.1, pp. 1-4: feasible choice, finite nonemptiness, choice coherence,
complete and transitive preferences, and equations (1.1)-(1.3).

Choice is extended to the empty menu by the empty set. Nonemptiness is a separate
hypothesis, imposed only on finite nonempty menus in `FiniteNonempty`.
`FeasibleOn` and `CoherentOn` retain restricted menu domains for Problems 1.15-1.16.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- The complete collection of nonempty menus. -/
def FullMenus (X : Type*) : Set (Set X) := {A | A.Nonempty}

/-- A choice rule returns a set of acceptable alternatives from each menu. -/
abbrev ChoiceRule (X : Type*) := Set X → Set X

/-- Feasibility on an explicitly specified menu domain. -/
def FeasibleOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, c A ⊆ A

/-- Feasibility for the full-domain extension, including the empty menu. -/
def Feasible (c : ChoiceRule X) : Prop := ∀ A, c A ⊆ A

/-- **Definition 1.1a.** Choice is nonempty on every finite nonempty menu. -/
def FiniteNonempty (c : ChoiceRule X) : Prop :=
  ∀ A, A.Finite → A.Nonempty → (c A).Nonempty

/-- **Definition 1.1b.** Coherence with an explicit admissible-menu domain. -/
def CoherentOn (menus : Set (Set X)) (c : ChoiceRule X) : Prop :=
  ∀ A ∈ menus, ∀ B ∈ menus, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B,
    x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1b.** Full-domain choice coherence. -/
def Coherent (c : ChoiceRule X) : Prop :=
  ∀ A B, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ∈ c A → y ∉ c A → y ∉ c B

/-- **Definition 1.1c.** Every pair of alternatives can be compared. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- **Definition 1.1d.** The preference relation is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- Complete and transitive weak preference; indifference is allowed. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Equation (1.2): all alternatives at least as good as every menu member. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Equation (1.3): preference induced by a real-valued utility function. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- Equation (1.1): the full set of utility-maximizing alternatives. -/
def UtilityChoice (u : X → ℝ) : ChoiceRule X := PrefChoice (UtilityPref u)

/-- A numerical function represents preference, with the book's orientation. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Preference revealed by choice from pairs, including singleton pairs. -/
def Revealed (c : ChoiceRule X) (x y : X) : Prop := x ∈ c {x, y}

/-- Strict preference derived from weak preference. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference derived from weak preference. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- **Definition 1.6**, p. 7: the alternatives no better than `x`. -/
def NoBetterThan (r : X → X → Prop) (x : X) : Set X := {y | r x y}

/-- Complete preferences are reflexive. -/
theorem complete_refl {r : X → X → Prop} (hc : Complete r) (x : X) : r x x :=
  (hc x x).elim id id

/-- Choice generated by a preference relation is feasible. -/
theorem prefChoice_feasible (r : X → X → Prop) : Feasible (PrefChoice r) :=
  fun _ _ h => h.1

/-- A feasible full-domain choice selects nothing from the empty menu. -/
theorem feasible_empty {c : ChoiceRule X} (hc : Feasible c) : c ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hc ∅ hx

/-- Equal numerical representations give identical maximizing sets. -/
theorem represents_choice {u : X → ℝ} {r : X → X → Prop} (hu : Represents u r) :
    PrefChoice r = UtilityChoice u := by
  ext A x
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hx, fun y hy => (hu x y).mp (hr y hy)⟩
  · rintro ⟨hx, hu'⟩
    exact ⟨hx, fun y hy => (hu x y).mpr (hu' y hy)⟩

/-- The full-domain coherence condition is exactly coherence on nonempty menus. -/
theorem coherent_iff_on_full {c : ChoiceRule X} :
    Coherent c ↔ CoherentOn (FullMenus X) c := by
  constructor
  · intro h A _ B _ x hx y hy
    exact h A B x hx y hy
  · intro h A B x hx y hy
    exact h A ⟨x, hx.1⟩ B ⟨x, hx.2⟩ x hx y hy

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Adapted from Chapter 1 at commit 8a87501326fb23eeb3a93c74534b77ae17b6921f.

# Rationalization of choice

Kreps I, §1.2, Propositions 1.3-1.5, pp. 5-7. The alternative space is arbitrary.
Finite nonemptiness does not assert nonemptiness on infinite menus. The final result
therefore preserves the book's disjunction: empty choice or exact rationalization.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- **Proposition 1.3a**, p. 5. Utility induces complete, transitive preference. -/
theorem proposition_1_3a (u : X → ℝ) : Rational (UtilityPref u) := by
  constructor
  · exact fun x y => le_total (u y) (u x)
  · exact fun _ _ _ hxy hyz => le_trans hyz hxy

/-- Finite-set induction supplies a preference maximum without a utility function. -/
theorem prefChoice_finiteNonempty {r : X → X → Prop} (hr : Rational r) :
    FiniteNonempty (PrefChoice r) := by
  intro A hA
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    intro h
    exact (Set.not_nonempty_empty h).elim
  | @insert a s _ _ ih =>
    intro _
    by_cases hn : s.Nonempty
    · obtain ⟨b, hb, hmax⟩ := ih hn
      rcases hr.1 a b with hab | hba
      · refine ⟨a, Set.mem_insert a s, ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hys
        · exact complete_refl hr.1 _
        · exact hr.2 a b y hab (hmax y hys)
      · refine ⟨b, Set.mem_insert_of_mem a hb, ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hys
        · exact hba
        · exact hmax y hys
    · have hs : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      subst s
      refine ⟨a, by simp, ?_⟩
      intro y hy
      have hy' : y = a := by simpa using hy
      subst y
      exact complete_refl hr.1 a

/-- Transitivity alone suffices for coherence of preference maximization. -/
theorem prefChoice_coherent {r : X → X → Prop} (ht : TransitivePref r) :
    Coherent (PrefChoice r) := by
  intro A B x hx y hy hxc hyc hyB
  apply hyc
  exact ⟨hy.1, fun z hz => ht y x z (hyB.2 x hx.2) (hxc.2 z hz)⟩

/-- **Proposition 1.3b**, p. 5. Utility choice is finite-nonempty and coherent. -/
theorem proposition_1_3b (u : X → ℝ) :
    FiniteNonempty (UtilityChoice u) ∧ Coherent (UtilityChoice u) :=
  ⟨prefChoice_finiteNonempty (proposition_1_3a u),
    prefChoice_coherent (proposition_1_3a u).2⟩

/-- **Proposition 1.4**, pp. 5-6. Rational preference generates coherent choice. -/
theorem proposition_1_4 {r : X → X → Prop} (hr : Rational r) :
    FiniteNonempty (PrefChoice r) ∧ Coherent (PrefChoice r) :=
  ⟨prefChoice_finiteNonempty hr, prefChoice_coherent hr.2⟩

/-- The symmetric formulation of coherence in the footnote on p. 4. -/
theorem coherent_exchange {c : ChoiceRule X} (hc : Coherent c)
    {A B : Set X} {x y : X} (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B)
    (hxc : x ∈ c A) (hyc : y ∈ c B) : x ∈ c B ∧ y ∈ c A := by
  constructor
  · by_contra h
    exact hc B A y ⟨hy.2, hy.1⟩ x ⟨hx.2, hx.1⟩ hyc h hxc
  · by_contra h
    exact hc A B x hx y hy hxc h hyc

/-- A chosen alternative wins every feasible pairwise comparison. -/
theorem revealed_of_chosen {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) {A : Set X} {x y : X}
    (hx : x ∈ c A) (hy : y ∈ A) : Revealed c x y := by
  obtain ⟨z, hz⟩ := hn {x, y} (by simp) (by simp)
  have hzmem : z ∈ ({x, y} : Set X) := hf _ hz
  have hzA : z ∈ A := by
    rcases Set.mem_insert_iff.mp hzmem with rfl | hz'
    · exact hf A hx
    · simpa only [Set.mem_singleton_iff.mp hz'] using hy
  exact (coherent_exchange hc ⟨hf A hx, by simp⟩ ⟨hzA, hzmem⟩ hx hz).1

/-- A revealed weak improvement on a chosen alternative is also chosen. -/
theorem chosen_of_revealed {c : ChoiceRule X} (hc : Coherent c)
    {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : Revealed c x y) (hyc : y ∈ c A) : x ∈ c A :=
  (coherent_exchange hc ⟨by simp, hx⟩ ⟨by simp, hy⟩ hxy hyc).1

/-- Pairwise nonemptiness makes revealed preference complete. -/
theorem revealed_complete {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) : Complete (Revealed c) := by
  intro x y
  obtain ⟨z, hz⟩ := hn {x, y} (by simp) (by simp)
  rcases Set.mem_insert_iff.mp (hf _ hz) with rfl | hz'
  · exact Or.inl hz
  · have hz' : z = y := Set.mem_singleton_iff.mp hz'
    subst z
    right
    simpa only [Revealed, Set.pair_comm y x] using hz

/-- Coherence and finite nonemptiness make revealed preference transitive. -/
theorem revealed_transitive {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) : TransitivePref (Revealed c) := by
  intro x y z hxy hyz
  obtain ⟨w, hw⟩ := hn {x, y, z} (by simp) (by simp)
  have hx : x ∈ c {x, y, z} := by
    have hwmem := hf {x, y, z} hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwmem
    rcases hwmem with hwx | hwy | hwz
    · subst w
      exact hw
    · subst w
      exact chosen_of_revealed hc (by simp) (by simp) hxy hw
    · subst w
      have hy : y ∈ c {x, y, z} :=
        chosen_of_revealed hc (by simp) (by simp) hyz hw
      exact chosen_of_revealed hc (by simp) (by simp) hxy hy
  exact revealed_of_chosen hf hn hc hx (by simp)

/-- Nonempty choice agrees exactly with maximization of revealed preference. -/
theorem choice_eq_revealed_of_nonempty {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) {A : Set X} (hA : (c A).Nonempty) :
    c A = PrefChoice (Revealed c) A := by
  ext x
  constructor
  · intro hx
    exact ⟨hf A hx, fun y hy => revealed_of_chosen hf hn hc hx hy⟩
  · rintro ⟨hx, hmax⟩
    obtain ⟨y, hy⟩ := hA
    exact chosen_of_revealed hc hx (hf A hy) (hmax y (hf A hy)) hy

/-- **Proposition 1.5**, pp. 6-7, including the infinite-menu exception. -/
theorem proposition_1_5 {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) :
    Rational (Revealed c) ∧
      FiniteNonempty (PrefChoice (Revealed c)) ∧ Coherent (PrefChoice (Revealed c)) ∧
      ∀ A, c A = ∅ ∨ c A = PrefChoice (Revealed c) A := by
  have hr : Rational (Revealed c) :=
    ⟨revealed_complete hf hn, revealed_transitive hf hn hc⟩
  refine ⟨hr, (proposition_1_4 hr).1, (proposition_1_4 hr).2, ?_⟩
  intro A
  rcases (c A).eq_empty_or_nonempty with hA | hA
  · exact Or.inl hA
  · exact Or.inr (choice_eq_revealed_of_nonempty hf hn hc hA)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Adapted from Chapter 1 at commit 8a87501326fb23eeb3a93c74534b77ae17b6921f.

# Finite utility representation

Kreps I, §1.3, pp. 7-8: no-better-than sets and their cardinalities provide the
utility representation in Proposition 1.8 and complete Proposition 1.2.
The inclusion results do not require a finite alternative space.
-/

namespace Kreps.DynamicChoice

variable {X : Type*} {r : X → X → Prop}

/-- Every alternative belongs to its own no-better-than set. -/
theorem mem_noBetterThan_self (hc : Complete r) (x : X) : x ∈ NoBetterThan r x :=
  complete_refl hc x

/-- **Proposition 1.7**, p. 8: preference is inclusion of lower contour sets. -/
theorem pref_iff_noBetterThan_subset (hr : Rational r) (x y : X) :
    r x y ↔ NoBetterThan r y ⊆ NoBetterThan r x := by
  constructor
  · exact fun h z hz => hr.2 x y z h hz
  · exact fun h => h (mem_noBetterThan_self hr.1 y)

/-- Strict preference is strict inclusion of no-better-than sets. -/
theorem strict_iff_noBetterThan_ssubset (hr : Rational r) (x y : X) :
    Strict r x y ↔ NoBetterThan r y ⊂ NoBetterThan r x := by
  change (r x y ∧ ¬r y x) ↔ _
  rw [Set.ssubset_def, ← pref_iff_noBetterThan_subset hr x y,
    ← pref_iff_noBetterThan_subset hr y x]

/-- **Proposition 1.7**, p. 8: nonemptiness and the three nesting possibilities. -/
theorem proposition_1_7 (hr : Rational r) (x y : X) :
    (NoBetterThan r x).Nonempty ∧
      (r x y ↔ NoBetterThan r y ⊆ NoBetterThan r x) ∧
      (Strict r x y ↔ NoBetterThan r y ⊂ NoBetterThan r x) ∧
      (NoBetterThan r x ⊂ NoBetterThan r y ∨
        NoBetterThan r y ⊂ NoBetterThan r x ∨ NoBetterThan r x = NoBetterThan r y) := by
  refine ⟨⟨x, mem_noBetterThan_self hr.1 x⟩, pref_iff_noBetterThan_subset hr x y,
    strict_iff_noBetterThan_ssubset hr x y, ?_⟩
  by_cases hxy : r x y
  · by_cases hyx : r y x
    · exact Or.inr (Or.inr (Set.Subset.antisymm
        ((pref_iff_noBetterThan_subset hr y x).mp hyx)
        ((pref_iff_noBetterThan_subset hr x y).mp hxy)))
    · exact Or.inr (Or.inl ((strict_iff_noBetterThan_ssubset hr x y).mp ⟨hxy, hyx⟩))
  · exact Or.inl ((strict_iff_noBetterThan_ssubset hr y x).mp
      ⟨(hr.1 x y).resolve_left hxy, hxy⟩)

/-- The book's cardinality utility; representation is asserted only for finite `X`. -/
noncomputable def FiniteUtility (r : X → X → Prop) (x : X) : ℝ :=
  (NoBetterThan r x).ncard

/-- **Proposition 1.8**, p. 8: cardinality of lower contours represents preference. -/
theorem proposition_1_8 [Finite X] (hr : Rational r) : Represents (FiniteUtility r) r := by
  intro x y
  constructor
  · intro hxy
    have h := Set.ncard_le_ncard ((pref_iff_noBetterThan_subset hr x y).mp hxy)
    unfold FiniteUtility
    exact_mod_cast h
  · intro h
    by_contra hxy
    have hyx := (hr.1 x y).resolve_left hxy
    have hlt := Set.ncard_lt_ncard
      ((strict_iff_noBetterThan_ssubset hr y x).mp ⟨hyx, hxy⟩)
    have hlt' : FiniteUtility r x < FiniteUtility r y := by
      unfold FiniteUtility
      exact_mod_cast hlt
    exact (not_lt_of_ge h) hlt'

/-- **Proposition 1.2b**, p. 4: rational finite preference has a utility representation. -/
theorem proposition_1_2b [Finite X] (hr : Rational r) :
    FiniteNonempty (PrefChoice r) ∧ Coherent (PrefChoice r) ∧
      ∃ u : X → ℝ, Represents u r :=
  ⟨(proposition_1_4 hr).1, (proposition_1_4 hr).2, FiniteUtility r, proposition_1_8 hr⟩

/-- On a finite alternative space every coherent feasible choice is rationalized exactly. -/
theorem finite_choice_eq_revealed [Finite X] {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) : c = PrefChoice (Revealed c) := by
  funext A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [feasible_empty hf]
    simp [PrefChoice]
  · exact choice_eq_revealed_of_nonempty hf hn hc (hn A (Set.toFinite A) hA)

/-- **Proposition 1.2a**, p. 4: the same preferences and utility rationalize finite choice. -/
theorem proposition_1_2a [Finite X] {c : ChoiceRule X} (hf : Feasible c)
    (hn : FiniteNonempty c) (hc : Coherent c) :
    ∃ (u : X → ℝ) (r : X → X → Prop),
      Rational r ∧ Represents u r ∧ c = PrefChoice r ∧ c = UtilityChoice u := by
  have hr := (proposition_1_5 hf hn hc).1
  have hu := proposition_1_8 hr
  have hchoice := finite_choice_eq_revealed hf hn hc
  exact ⟨FiniteUtility (Revealed c), Revealed c, hr, hu, hchoice,
    hchoice.trans (represents_choice hu)⟩

/-- **Proposition 1.2c**, p. 4. This direction holds even for infinite `X`. -/
theorem proposition_1_2c (u : X → ℝ) :
    FiniteNonempty (UtilityChoice u) ∧ Coherent (UtilityChoice u) ∧
      Rational (UtilityPref u) ∧ PrefChoice (UtilityPref u) = UtilityChoice u :=
  ⟨(proposition_1_3b u).1, (proposition_1_3b u).2, proposition_1_3a u, rfl⟩

/-- **Problem 1.8**, p. 26, asks for the proof of Proposition 1.7. -/
theorem problem_1_8 (hr : Rational r) (x y : X) :
    (NoBetterThan r x).Nonempty ∧
      (r x y ↔ NoBetterThan r y ⊆ NoBetterThan r x) ∧
      (Strict r x y ↔ NoBetterThan r y ⊂ NoBetterThan r x) :=
  ⟨(proposition_1_7 hr x y).1, (proposition_1_7 hr x y).2.1,
    (proposition_1_7 hr x y).2.2.1⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Menus and the standard strategic model

Kreps I, §§7.1–7.3, pp. 148–155. A menu is a finite nonempty set. The value of a
menu is the utility of its best outcome. Proposition 7.1 is proved in both directions
from complete, transitive menu preference, using Chapter 1's finite representation.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- Nonempty finite menus, including every menu when the outcome space is finite. -/
abbrev Menu (X : Type*) := {s : Finset X // s.Nonempty}

/-- A singleton menu commits the decision maker to its sole outcome. -/
def singletonMenu (x : X) : Menu X := ⟨{x}, Finset.singleton_nonempty x⟩

/-- The menu that allows any outcome available in either constituent menu. -/
noncomputable def menuUnion (s t : Menu X) : Menu X := by
  classical
  exact ⟨s.1 ∪ t.1, s.2.mono Finset.subset_union_left⟩

/-- The standard model evaluates a menu by the maximum utility of its outcomes. -/
noncomputable def menuValue (u : X → ℝ) (s : Menu X) : ℝ := s.1.sup' s.2 u

/-- A commitment menu has exactly the utility of its sole outcome. -/
@[simp] theorem menuValue_singleton (u : X → ℝ) (x : X) :
    menuValue u (singletonMenu x) = u x := by
  simp [menuValue, singletonMenu]

/-- The union's value is the larger of the two menu values. -/
theorem menuValue_union (u : X → ℝ) (s t : Menu X) :
    menuValue u (menuUnion s t) = max (menuValue u s) (menuValue u t) := by
  classical
  exact Finset.sup'_union s.2 t.2 u

/-- Every finite nonempty menu contains an outcome attaining its value. -/
theorem menuValue_attained (u : X → ℝ) (s : Menu X) :
    ∃ x ∈ s.1, menuValue u s = u x :=
  Finset.exists_mem_eq_sup' s.2 u

/-- Enlarging the available menu weakly increases standard-model value. -/
theorem menuValue_mono (u : X → ℝ) {s t : Menu X} (hst : s.1 ⊆ t.1) :
    menuValue u s ≤ menuValue u t := by
  exact Finset.sup'_le s.2 u fun x hx => Finset.le_sup' u (hst hx)

/-- Outcome preferences restricted to singleton menus recover the original utility ranking. -/
theorem singleton_ranking (u : X → ℝ) (x y : X) :
    UtilityPref (menuValue u) (singletonMenu x) (singletonMenu y) ↔ UtilityPref u x y := by
  simp [UtilityPref]

/-- Kreps's additional union-indifference condition in Proposition 7.1. -/
def StandardMenuAxiom (r : Menu X → Menu X → Prop) : Prop :=
  ∀ s t, r s t → Indifferent r s (menuUnion s t)

/-- The standard strategic model of first-stage menu preference. -/
def StandardMenuModel (r : Menu X → Menu X → Prop) : Prop :=
  ∃ u : X → ℝ, Represents (menuValue u) r

/-- Any standard-model representation implies the union-indifference condition. -/
theorem standardModel_axiom {r : Menu X → Menu X → Prop} (h : StandardMenuModel r) :
    StandardMenuAxiom r := by
  obtain ⟨u, hu⟩ := h
  intro s t hst
  have heq : menuValue u (menuUnion s t) = menuValue u s := by
    rw [menuValue_union, max_eq_left ((hu s t).mp hst)]
  exact ⟨(hu _ _).mpr (le_of_eq heq), (hu _ _).mpr (le_of_eq heq.symm)⟩

/-- A numerical menu valuation respecting binary maxima is determined by singleton menus. -/
theorem menuValue_of_union_max (U : Menu X → ℝ)
    (hU : ∀ s t, U (menuUnion s t) = max (U s) (U t)) (s : Menu X) :
    U s = menuValue (fun x => U (singletonMenu x)) s := by
  classical
  obtain ⟨s, hs⟩ := s
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x s hx ih =>
      by_cases h : s.Nonempty
      · have heq : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) ⟨s, h⟩ := by
          apply Subtype.ext
          simp [menuUnion, singletonMenu]
        rw [heq, hU, menuValue_union, menuValue_singleton, ih h]
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst s
        simp [menuValue, singletonMenu]

/-- **Proposition 7.1**, p. 154. The union axiom characterizes the standard model. -/
theorem proposition_7_1 [Finite X] {r : Menu X → Menu X → Prop} (hr : Rational r) :
    StandardMenuModel r ↔ StandardMenuAxiom r := by
  classical
  constructor
  · exact standardModel_axiom
  · intro h
    let U := FiniteUtility r
    have hU : Represents U r := proposition_1_8 hr
    have hmax : ∀ s t, U (menuUnion s t) = max (U s) (U t) := by
      intro s t
      rcases le_total (U t) (U s) with hst | hts
      · have hi := h s t ((hU _ _).mpr hst)
        rw [max_eq_left hst]
        exact le_antisymm ((hU _ _).mp hi.1) ((hU _ _).mp hi.2)
      · have hi := h t s ((hU _ _).mpr hts)
        have he : menuUnion t s = menuUnion s t := by
          apply Subtype.ext
          exact Finset.union_comm _ _
        rw [he] at hi
        rw [max_eq_right hts]
        exact le_antisymm ((hU _ _).mp hi.1) ((hU _ _).mp hi.2)
    refine ⟨fun x => U (singletonMenu x), ?_⟩
    intro s t
    rw [← menuValue_of_union_max U hmax s, ← menuValue_of_union_max U hmax t]
    exact hU s t

/-- If reward is strictly increasing, paying to restrict a menu strictly lowers total value. -/
theorem costly_restriction (u : X → ℝ) (reward : ℝ → ℝ) (hr : StrictMono reward)
    {s t : Menu X} (hst : s.1 ⊆ t.1) {r ε : ℝ} (hε : 0 < ε) :
    menuValue u s + reward (r - ε) < menuValue u t + reward r := by
  exact add_lt_add_of_le_of_lt (menuValue_mono u hst) (hr (sub_lt_self r hε))

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Immediate rewards and testable restrictions of stable choice

Kreps I, §7.3, pp. 155–156. These arguments use a complete transitive preference
over joint meal/reward outcomes. No numerical, additive or separable representation
is assumed. The outcome type is arbitrary; only the observed menus are finite.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- Standard first-stage preference compares attainable joint outcomes from two menus. -/
def JointMenuPreference (R : X × ℝ → X × ℝ → Prop)
    (a b : Menu X × ℝ) : Prop :=
  ∃ x ∈ a.1.1, ∀ y ∈ b.1.1, R (x, a.2) (y, b.2)

/-- Holding the eventual outcome fixed, strictly more immediate reward is strictly better. -/
def MoreRewardBetter (R : X × ℝ → X × ℝ → Prop) : Prop :=
  ∀ x r q, q < r → Strict R (x, r) (x, q)

/-- Rational joint preferences attain a best outcome in every observed finite nonempty menu. -/
theorem joint_best_exists {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    (s : Menu X) (r : ℝ) : ∃ x ∈ s.1, ∀ y ∈ s.1, R (x, r) (y, r) := by
  have hr : Rational (fun x y : X => R (x, r) (y, r)) :=
    ⟨fun x y => hR.1 (x, r) (y, r), fun x y z => hR.2 (x, r) (y, r) (z, r)⟩
  exact prefChoice_finiteNonempty hr (s.1 : Set X) s.1.finite_toSet s.2

/-- First-stage preference is complete without any utility representation. -/
theorem jointMenuPreference_complete {R : X × ℝ → X × ℝ → Prop} (hR : Rational R) :
    Complete (JointMenuPreference R) := by
  intro a b
  obtain ⟨x, hx, hmax⟩ := joint_best_exists hR a.1 a.2
  obtain ⟨y, hy, hmax'⟩ := joint_best_exists hR b.1 b.2
  rcases hR.1 (x, a.2) (y, b.2) with h | h
  · exact Or.inl ⟨x, hx, fun z hz => hR.2 _ _ _ h (hmax' z hz)⟩
  · exact Or.inr ⟨y, hy, fun z hz => hR.2 _ _ _ h (hmax z hz)⟩

/-- Transitivity of joint preferences transfers to menu/reward pairs. -/
theorem jointMenuPreference_transitive {R : X × ℝ → X × ℝ → Prop}
    (hR : TransitivePref R) : TransitivePref (JointMenuPreference R) := by
  rintro a b c ⟨x, hx, hxy⟩ ⟨y, hy, hyz⟩
  exact ⟨x, hx, fun z hz => hR _ _ _ (hxy y hy) (hyz z hz)⟩

/-- The induced first-stage preference is rational. -/
theorem jointMenuPreference_rational {R : X × ℝ → X × ℝ → Prop} (hR : Rational R) :
    Rational (JointMenuPreference R) :=
  ⟨jointMenuPreference_complete hR, jointMenuPreference_transitive hR.2⟩

/-- Increasing the available menu at the same reward cannot hurt under stable preferences. -/
theorem jointMenuPreference_subset {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    {s t : Menu X} (hst : t.1 ⊆ s.1) (r : ℝ) : JointMenuPreference R (s, r) (t, r) := by
  obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s r
  exact ⟨x, hx, fun y hy => hmax y (hst hy)⟩

/-- Choosing the first menu at a fixed reward implies indifference to its union with the second. -/
theorem jointMenuPreference_union {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    {s t : Menu X} {r : ℝ} (hst : JointMenuPreference R (s, r) (t, r)) :
    Indifferent (JointMenuPreference R) (s, r) (menuUnion s t, r) := by
  classical
  constructor
  · obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s r
    obtain ⟨z, hz, hzt⟩ := hst
    refine ⟨x, hx, ?_⟩
    intro y hy
    rcases Finset.mem_union.mp hy with hys | hyt
    · exact hmax y hys
    · exact hR.2 _ _ _ (hmax z hz) (hzt y hyt)
  · exact jointMenuPreference_subset hR Finset.subset_union_left r

/-- More immediate reward strictly improves any fixed menu, even with arbitrary interactions. -/
theorem jointMenuPreference_reward_strict {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) (s : Menu X) {r q : ℝ} (hqr : q < r) :
    Strict (JointMenuPreference R) (s, r) (s, q) := by
  constructor
  · obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s q
    exact ⟨x, hx, fun y hy => hR.2 _ _ _ (hm x r q hqr).1 (hmax y hy)⟩
  · rintro ⟨x, hx, hmax⟩
    exact (hm x r q hqr).2 (hmax x hx)

/-- **§7.3**, p. 155: the two observations involving costly flexibility contradict stability. -/
theorem costly_flexibility_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} {r ε : ℝ}
    (hε : 0 < ε) (hfirst : JointMenuPreference R (s, r) (t, r)) :
    ¬JointMenuPreference R (menuUnion s t, r - ε) (s, r) := by
  intro hsecond
  have hsame := (jointMenuPreference_union hR hfirst).1
  have hstrict := jointMenuPreference_reward_strict hR hm (menuUnion s t)
    (sub_lt_self r hε)
  exact hstrict.2 (jointMenuPreference_transitive hR.2 _ _ _ hsecond hsame)

/-- **§7.3**, pp. 155–156: paying to restrict a future menu contradicts stable joint preference. -/
theorem costly_restriction_joint_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} (hst : t.1 ⊆ s.1)
    {r ε : ℝ} (hε : 0 < ε) : ¬JointMenuPreference R (t, r - ε) (s, r) := by
  intro hchoice
  have hsame := jointMenuPreference_subset hR hst r
  have hstrict := jointMenuPreference_reward_strict hR hm t (sub_lt_self r hε)
  exact hstrict.2 (jointMenuPreference_transitive hR.2 _ _ _ hchoice hsame)

/-- The literal observed choices in two feasible pairs imply the first inconsistency. -/
theorem observed_costly_flexibility_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} {r ε : ℝ} (hε : 0 < ε)
    (hfirst : (s, r) ∈ PrefChoice (JointMenuPreference R) {(s, r), (t, r)})
    (hsecond : (menuUnion s t, r - ε) ∈ PrefChoice (JointMenuPreference R)
      {(menuUnion s t, r - ε), (s, r)}) : False :=
  costly_flexibility_inconsistent hR hm hε (hfirst.2 _ (by simp))
    (hsecond.2 _ (by simp))

/-- Choosing the costly restriction from the literal feasible pair also yields a contradiction. -/
theorem observed_costly_restriction_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} (hst : t.1 ⊆ s.1)
    {r ε : ℝ} (hε : 0 < ε)
    (hchoice : (t, r - ε) ∈ PrefChoice (JointMenuPreference R) {(t, r - ε), (s, r)}) :
    False := costly_restriction_joint_inconsistent hR hm hst hε (hchoice.2 _ (by simp))

/-- Reward-only utility witnesses consistency of the primitive joint-preference hypotheses. -/
theorem joint_reward_hypotheses_witness :
    Rational (UtilityPref (fun p : X × ℝ => p.2)) ∧
      MoreRewardBetter (UtilityPref (fun p : X × ℝ => p.2)) := by
  refine ⟨proposition_1_3a _, ?_⟩
  intro x r q hqr
  exact ⟨hqr.le, not_le.mpr hqr⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Changing tastes and revealed second-stage preference

Kreps I, Problem 7.3, pp. 164–165. A menu valuation whose value on a union equals
one of its two values selects a unique outcome if distinct singleton menus are
never indifferent. The resulting choice is consistent on all submenus containing
the selected outcome. This supplies the two complete, transitive, antisymmetric
preferences requested in the problem.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- The first-stage value of a union equals the value of one constituent menu. -/
def UnionEither (U : Menu X → ℝ) : Prop :=
  ∀ s t, U (menuUnion s t) = U s ∨ U (menuUnion s t) = U t

/-- Every menu is indifferent to one of its singleton submenus. -/
theorem unionEither_representative {U : Menu X → ℝ} (hU : UnionEither U) (s : Menu X) :
    ∃ x ∈ s.1, U (singletonMenu x) = U s := by
  classical
  obtain ⟨s, hs⟩ := s
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x s hx ih =>
      by_cases h : s.Nonempty
      · have heq : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) ⟨s, h⟩ := by
          apply Subtype.ext
          simp [menuUnion, singletonMenu]
        rcases hU (singletonMenu x) ⟨s, h⟩ with hu | hu
        · exact ⟨x, Finset.mem_insert_self _ _, (heq ▸ hu).symm⟩
        · obtain ⟨y, hy, hv⟩ := ih h
          exact ⟨y, Finset.mem_insert_of_mem hy, hv.trans (heq ▸ hu).symm⟩
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst s
        exact ⟨x, by simp, rfl⟩

/-- The uniquely determined second-stage outcome selected by the menu valuation. -/
noncomputable def selectedOutcome (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) : X :=
  Classical.choose (unionEither_representative hU s)

/-- The selected outcome belongs to its menu. -/
theorem selectedOutcome_mem (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) :
    selectedOutcome U hU s ∈ s.1 :=
  (Classical.choose_spec (unionEither_representative hU s)).1

/-- The first-stage menu valuation is the first-stage valuation of the outcome eventually chosen. -/
theorem selectedOutcome_value (U : Menu X → ℝ) (hU : UnionEither U) (s : Menu X) :
    U (singletonMenu (selectedOutcome U hU s)) = U s :=
  (Classical.choose_spec (unionEither_representative hU s)).2

/-- A singleton menu selects its only outcome. -/
@[simp] theorem selectedOutcome_singleton (U : Menu X → ℝ) (hU : UnionEither U) (x : X) :
    selectedOutcome U hU (singletonMenu x) = x := by
  simpa [singletonMenu] using selectedOutcome_mem U hU (singletonMenu x)

/-- The union selects one of the two outcomes selected separately. -/
theorem selectedOutcome_union (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (s t : Menu X) :
    selectedOutcome U hU (menuUnion s t) = selectedOutcome U hU s ∨
      selectedOutcome U hU (menuUnion s t) = selectedOutcome U hU t := by
  rcases hU s t with h | h
  · exact Or.inl (hi ((selectedOutcome_value U hU _).trans
      (h.trans (selectedOutcome_value U hU _).symm)))
  · exact Or.inr (hi ((selectedOutcome_value U hU _).trans
      (h.trans (selectedOutcome_value U hU _).symm)))

/-- Removing unselected alternatives preserves the selected outcome. -/
theorem selectedOutcome_contraction (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) {s t : Menu X}
    (hst : t.1 ⊆ s.1) (hx : selectedOutcome U hU s ∈ t.1) :
    selectedOutcome U hU t = selectedOutcome U hU s := by
  classical
  by_cases hd : (s.1 \ t.1).Nonempty
  · let d : Menu X := ⟨s.1 \ t.1, hd⟩
    have he : menuUnion t d = s := by
      apply Subtype.ext
      exact Finset.union_sdiff_of_subset hst
    rcases selectedOutcome_union U hU hi t d with ht | hdt
    · rw [he] at ht
      exact ht.symm
    · rw [he] at hdt
      have hm := selectedOutcome_mem U hU d
      rw [← hdt] at hm
      exact False.elim ((Finset.mem_sdiff.mp hm).2 hx)
  · have he : t = s := by
      apply Subtype.ext
      exact Finset.Subset.antisymm hst
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hd))
    rw [he]

/-- A pair menu, also valid when both outcomes coincide. -/
noncomputable def pairMenu (x y : X) : Menu X := menuUnion (singletonMenu x) (singletonMenu y)

/-- Second-stage revealed preference from pair menus in Problem 7.3. -/
def LaterPreference (U : Menu X → ℝ) (x y : X) : Prop :=
  U (singletonMenu x) = U (pairMenu x y)

/-- The revealed preference criterion is exactly selection from the pair. -/
theorem laterPreference_iff_selected (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (x y : X) :
    LaterPreference U x y ↔ selectedOutcome U hU (pairMenu x y) = x := by
  constructor
  · intro h
    exact hi ((selectedOutcome_value U hU _).trans h.symm)
  · intro h
    rw [LaterPreference, ← selectedOutcome_value U hU (pairMenu x y), h]

/-- The pair-revealed preference is complete. -/
theorem laterPreference_complete (U : Menu X → ℝ) (hU : UnionEither U) :
    Complete (LaterPreference U) := by
  classical
  intro x y
  rcases hU (singletonMenu x) (singletonMenu y) with h | h
  · exact Or.inl h.symm
  · right
    have he : pairMenu y x = pairMenu x y := by
      apply Subtype.ext
      exact Finset.union_comm _ _
    exact (h.symm.trans (congrArg U he).symm)

/-- Singleton antisymmetry makes the pair-revealed preference antisymmetric. -/
theorem laterPreference_antisymmetric (U : Menu X → ℝ)
    (hi : Function.Injective (fun x => U (singletonMenu x))) {x y : X}
    (hxy : LaterPreference U x y) (hyx : LaterPreference U y x) : x = y := by
  classical
  have he : pairMenu y x = pairMenu x y := by
    apply Subtype.ext
    exact Finset.union_comm _ _
  exact hi (hxy.trans ((congrArg U he).symm.trans hyx.symm))

/-- Every selected outcome is preferred at stage two to every alternative in its menu. -/
theorem selectedOutcome_best (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) (s : Menu X) {y : X}
    (hy : y ∈ s.1) : LaterPreference U (selectedOutcome U hU s) y := by
  classical
  rw [laterPreference_iff_selected U hU hi]
  apply selectedOutcome_contraction U hU hi
  · simpa [pairMenu, menuUnion, singletonMenu] using
      (show {selectedOutcome U hU s, y} ⊆ s.1 from by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact selectedOutcome_mem U hU s
        · have hz' : z = y := Finset.mem_singleton.mp hz
          simpa [hz'] using hy)
  · simp [pairMenu, menuUnion, singletonMenu]

/-- The pair-revealed preference is transitive. -/
theorem laterPreference_transitive (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) :
    TransitivePref (LaterPreference U) := by
  classical
  intro x y z hxy hyz
  let s := menuUnion (pairMenu x y) (singletonMenu z)
  let a := selectedOutcome U hU s
  have ha : a = x ∨ a = y ∨ a = z := by
    have hm := selectedOutcome_mem U hU s
    simpa [s, a, pairMenu, menuUnion, singletonMenu] using hm
  have hx : x ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  have hy : y ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  have hz : z ∈ s.1 := by simp [s, pairMenu, menuUnion, singletonMenu]
  rcases ha with ha | ha | ha
  · have h := selectedOutcome_best U hU hi s hz
    simpa [← ha] using h
  · have h := selectedOutcome_best U hU hi s hx
    have hyx : LaterPreference U y x := by simpa [← ha] using h
    have he := laterPreference_antisymmetric U hi hxy hyx
    simpa [he] using hyz
  · have h := selectedOutcome_best U hU hi s hy
    have hzy : LaterPreference U z y := by simpa [← ha] using h
    have he := laterPreference_antisymmetric U hi hyz hzy
    simpa [he] using hxy

/-- Problem 7.3's numerical construction yields both preference orders and their composition. -/
theorem changing_tastes_representation (U : Menu X → ℝ) (hU : UnionEither U)
    (hi : Function.Injective (fun x => U (singletonMenu x))) :
    Rational (UtilityPref (fun x => U (singletonMenu x))) ∧
      Rational (LaterPreference U) ∧
      (∀ s : Menu X, ∃! x, x ∈ s.1 ∧ ∀ y ∈ s.1, LaterPreference U x y) ∧
      (∀ s t : Menu X, U t ≤ U s ↔
        U (singletonMenu (selectedOutcome U hU t)) ≤
          U (singletonMenu (selectedOutcome U hU s))) := by
  refine ⟨proposition_1_3a _,
    ⟨laterPreference_complete U hU, laterPreference_transitive U hU hi⟩, ?_, ?_⟩
  · intro s
    refine ⟨selectedOutcome U hU s,
      ⟨selectedOutcome_mem U hU s, fun _ hy => selectedOutcome_best U hU hi s hy⟩, ?_⟩
    intro y hy
    exact laterPreference_antisymmetric U hi
      (hy.2 _ (selectedOutcome_mem U hU s)) (selectedOutcome_best U hU hi s hy.1)
  · intro s t
    rw [selectedOutcome_value U hU t, selectedOutcome_value U hU s]

/-- The first preference constructed from commitment menus in Problem 7.3. -/
def CommitmentPreference (r : Menu X → Menu X → Prop) (x y : X) : Prop :=
  r (singletonMenu x) (singletonMenu y)

/-- The second preference constructed from singleton and pair indifference in Problem 7.3. -/
def RevealedLaterPreference (r : Menu X → Menu X → Prop) (x y : X) : Prop :=
  Indifferent r (singletonMenu x) (pairMenu x y)

/-- **Problem 7.3**, pp. 164–165. Both orders, unique later choices and their composition. -/
theorem problem_7_3 [Finite X] (r : Menu X → Menu X → Prop) (hr : Rational r)
    (hu : ∀ s t, Indifferent r (menuUnion s t) s ∨ Indifferent r (menuUnion s t) t)
    (ha : ∀ x y, Indifferent r (singletonMenu x) (singletonMenu y) → x = y) :
    Rational (CommitmentPreference r) ∧ Rational (RevealedLaterPreference r) ∧
      (∀ x y, CommitmentPreference r x y → CommitmentPreference r y x → x = y) ∧
      (∀ x y, RevealedLaterPreference r x y → RevealedLaterPreference r y x → x = y) ∧
      ∃ c : Menu X → X,
        (∀ s, c s ∈ s.1 ∧ ∀ y ∈ s.1, RevealedLaterPreference r (c s) y) ∧
        (∀ s y, y ∈ s.1 → (∀ z ∈ s.1, RevealedLaterPreference r y z) → y = c s) ∧
        (∀ s t, r s t ↔ CommitmentPreference r (c s) (c t)) := by
  classical
  let U := FiniteUtility r
  have hrep : Represents U r := proposition_1_8 hr
  have hind : ∀ s t, Indifferent r s t ↔ U s = U t := by
    intro s t
    exact ⟨fun h => le_antisymm ((hrep t s).mp h.2) ((hrep s t).mp h.1),
      fun h => ⟨(hrep s t).mpr h.ge, (hrep t s).mpr h.le⟩⟩
  have hU : UnionEither U := by
    intro s t
    exact (hu s t).imp ((hind _ _).mp) ((hind _ _).mp)
  have hi : Function.Injective (fun x => U (singletonMenu x)) := by
    intro x y he
    exact ha x y ((hind _ _).mpr he)
  have hr2 : ∀ x y, RevealedLaterPreference r x y ↔ LaterPreference U x y := by
    intro x y
    exact hind _ _
  have hlat := laterPreference_transitive U hU hi
  have hat : ∀ x y, RevealedLaterPreference r x y →
      RevealedLaterPreference r y x → x = y := by
    intro x y hxy hyx
    exact laterPreference_antisymmetric U hi ((hr2 _ _).mp hxy) ((hr2 _ _).mp hyx)
  refine ⟨⟨fun x y => hr.1 _ _, fun x y z => hr.2 _ _ _⟩,
    ⟨?_, ?_⟩, fun x y hxy hyx => ha x y ⟨hxy, hyx⟩, hat,
    selectedOutcome U hU, ?_, ?_, ?_⟩
  · intro x y
    exact (laterPreference_complete U hU x y).imp ((hr2 _ _).mpr) ((hr2 _ _).mpr)
  · intro x y z hxy hyz
    exact (hr2 _ _).mpr (hlat x y z ((hr2 _ _).mp hxy) ((hr2 _ _).mp hyz))
  · intro s
    exact ⟨selectedOutcome_mem U hU s,
      fun _ hy => (hr2 _ _).mpr (selectedOutcome_best U hU hi s hy)⟩
  · intro s y hy hbest
    exact hat y _ (hbest _ (selectedOutcome_mem U hU s))
      ((hr2 _ _).mpr (selectedOutcome_best U hU hi s hy))
  · intro s t
    change r s t ↔ r (singletonMenu (selectedOutcome U hU s))
      (singletonMenu (selectedOutcome U hU t))
    rw [hrep, hrep, selectedOutcome_value U hU s, selectedOutcome_value U hU t]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal menus and meals

Kreps I, §§7.1 and 7.4, pp. 149–150 and 156–159. The three outcomes are chicken,
steak and fish. The numerical valuations below realize every displayed menu ranking,
including the stronger-willed consumer's cost of resisting temptation and the consumer
who pays for flexibility. The stated examples require particular rankings, not a
particular cardinal normalization.
-/

namespace Kreps.DynamicChoice

/-- Chicken, steak and fish have indices zero, one and two. -/
abbrev Meal := Fin 3

/-- The chicken-only menu. -/
def chickenMenu : Menu Meal := singletonMenu 0

/-- The steak-only menu. -/
def steakMenu : Menu Meal := singletonMenu 1

/-- The fish-only menu. -/
def fishMenu : Menu Meal := singletonMenu 2

/-- The chicken-and-steak menu. -/
def chickenSteak : Menu Meal := ⟨{0, 1}, by simp⟩

/-- The fish-and-chicken menu. -/
def fishChicken : Menu Meal := ⟨{2, 0}, by simp⟩

/-- The fish-and-steak menu. -/
def fishSteak : Menu Meal := ⟨{2, 1}, by simp⟩

/-- The complete menu containing all three meals. -/
def allMeals : Menu Meal := ⟨{2, 1, 0}, by simp⟩

/-- The exact outcome utilities in the strategic example on p. 149. -/
def strategicMealUtility (x : Meal) : ℝ := if x = 2 then 2 else if x = 0 then 1 else 0

/-- All seven possible nonempty menus are present. -/
theorem seven_menus : Fintype.card (Menu Meal) = 7 := by decide

/-- The four available menus permit eight menu/outcome plans, as stated on pp. 149–150. -/
theorem eight_outcome_plans :
    chickenSteak.1.card + fishChicken.1.card + fishMenu.1.card + allMeals.1.card = 8 := by
  decide

/-- Specifying second-stage behavior at all four menus yields 48 complete strategies. -/
theorem forty_eight_complete_plans :
    4 * (chickenSteak.1.card * fishChicken.1.card * fishMenu.1.card * allMeals.1.card) =
      48 := by
  decide

/-- The four available menus in their printed order. -/
def exampleMenu (i : Fin 4) : Menu Meal :=
  ![chickenSteak, fishChicken, fishMenu, allMeals] i

/-- A condensed plan specifies the initial menu and the meal ultimately consumed. -/
abbrev CondensedMealPlan := (i : Fin 4) × {x : Meal // x ∈ (exampleMenu i).1}

/-- A complete contingent plan specifies a choice at all menus, including unchosen menus. -/
abbrev CompleteMealPlan := Fin 4 × ((i : Fin 4) → {x : Meal // x ∈ (exampleMenu i).1})

/-- The eight plans are counted directly as a dependent sum over available menus. -/
theorem condensed_plan_card : Fintype.card CondensedMealPlan = 8 := by decide

/-- The 48 strategies are counted directly as complete contingent plans. -/
theorem complete_plan_card : Fintype.card CompleteMealPlan = 48 := by decide

/-- Exactly three condensed plans deliver fish. -/
theorem fish_plan_card : Fintype.card {p : CondensedMealPlan // p.2.1 = 2} = 3 := by decide

/-- The four menus' values, with the three fish-containing menus tied for the best value. -/
theorem strategic_menu_values :
    menuValue strategicMealUtility chickenSteak = 1 ∧
      menuValue strategicMealUtility fishChicken = 2 ∧
      menuValue strategicMealUtility fishMenu = 2 ∧
      menuValue strategicMealUtility allMeals = 2 := by
  norm_num [menuValue, strategicMealUtility, chickenSteak, fishChicken, fishMenu,
    singletonMenu, allMeals, Finset.sup'_insert]

/-- The future self chooses steak if available, then fish, then chicken. -/
def temptedMeal (s : Menu Meal) : Meal := if 1 ∈ s.1 then 1 else if 2 ∈ s.1 then 2 else 0

/-- The anticipated future choice is feasible on every nonempty menu. -/
theorem temptedMeal_mem (s : Menu Meal) : temptedMeal s ∈ s.1 := by
  by_cases hs : 1 ∈ s.1
  · simp [temptedMeal, hs]
  · by_cases hf : 2 ∈ s.1
    · simp [temptedMeal, hs, hf]
    · obtain ⟨x, hx⟩ := s.2
      fin_cases x <;> simp_all [temptedMeal]

/-- The future self's utility ranks steak above fish above chicken. -/
def laterMealUtility (x : Meal) : ℝ := if x = 1 then 2 else if x = 2 then 1 else 0

/-- The anticipated choice maximizes the future self's utility on every menu. -/
theorem temptedMeal_maximizes (s : Menu Meal) {x : Meal} (hx : x ∈ s.1) :
    laterMealUtility x ≤ laterMealUtility (temptedMeal s) := by
  by_cases hs : 1 ∈ s.1 <;> by_cases hf : 2 ∈ s.1 <;>
    fin_cases x <;> norm_num [temptedMeal, laterMealUtility, hs, hf] at *

/-- First-stage utility of the outcome chosen by the future self. -/
def changingTasteValue (s : Menu Meal) : ℝ := strategicMealUtility (temptedMeal s)

/-- The complete first displayed ranking on p. 156. -/
theorem changing_tastes_literal_values :
    changingTasteValue fishMenu = 2 ∧ changingTasteValue fishChicken = 2 ∧
      changingTasteValue chickenMenu = 1 ∧ changingTasteValue allMeals = 0 ∧
      changingTasteValue fishSteak = 0 ∧ changingTasteValue chickenSteak = 0 ∧
      changingTasteValue steakMenu = 0 := by
  norm_num [changingTasteValue, strategicMealUtility, temptedMeal, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu]

/-- Current utility for the stronger-willed consumer, normalized to fish three and chicken two. -/
def selfControlUtility (x : Meal) : ℝ := if x = 2 then 3 else if x = 0 then 2 else 0

/-- The consumer chooses her preferred outcome, paying a cost when resisting available steak. -/
noncomputable def selfControlValue (s : Menu Meal) : ℝ :=
  menuValue selfControlUtility s - if 1 ∈ s.1 ∧ (2 ∈ s.1 ∨ 0 ∈ s.1) then 3 / 2 else 0

/-- The complete second displayed ranking on p. 157. -/
theorem self_control_literal_values :
    selfControlValue fishMenu = 3 ∧ selfControlValue fishChicken = 3 ∧
      selfControlValue chickenMenu = 2 ∧ selfControlValue allMeals = 3 / 2 ∧
      selfControlValue fishSteak = 3 / 2 ∧ selfControlValue chickenSteak = 1 / 2 ∧
      selfControlValue steakMenu = 0 := by
  norm_num [selfControlValue, selfControlUtility, menuValue, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu, Finset.sup'_insert]

/-- The anticipated state favors fish, while another state favors steak and never chicken. -/
def flexibilityStateUtility (unexpected : Bool) (x : Meal) : ℝ :=
  if unexpected then (if x = 1 then 1 else 0) else (if x = 2 then 2 else 0)

/-- Adding the two statewise optimal utilities represents the flexibility example. -/
noncomputable def flexibilityExampleValue (s : Menu Meal) : ℝ :=
  menuValue (flexibilityStateUtility false) s + menuValue (flexibilityStateUtility true) s

/-- The complete displayed preference-for-flexibility ranking on p. 158. -/
theorem flexibility_literal_values :
    flexibilityExampleValue allMeals = 3 ∧ flexibilityExampleValue fishSteak = 3 ∧
      flexibilityExampleValue fishChicken = 2 ∧ flexibilityExampleValue fishMenu = 2 ∧
      flexibilityExampleValue chickenSteak = 1 ∧ flexibilityExampleValue steakMenu = 1 ∧
      flexibilityExampleValue chickenMenu = 0 := by
  norm_num [flexibilityExampleValue, flexibilityStateUtility, menuValue, fishMenu, fishChicken,
    chickenMenu, allMeals, fishSteak, chickenSteak, steakMenu, singletonMenu, Finset.sup'_insert]

/-- The first-stage choices in all three examples are complete and transitive. -/
theorem alternative_examples_rational :
    Rational (UtilityPref changingTasteValue) ∧ Rational (UtilityPref selfControlValue) ∧
      Rational (UtilityPref flexibilityExampleValue) :=
  ⟨proposition_1_3a _, proposition_1_3a _, proposition_1_3a _⟩

/-- The changing-tastes consumer strictly prefers committing to fish over retaining steak. -/
theorem changing_tastes_not_standard : ¬ StandardMenuModel (UtilityPref changingTasteValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, changingTasteValue, strategicMealUtility, temptedMeal,
    fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, changingTasteValue, strategicMealUtility, temptedMeal,
    fishMenu, steakMenu, singletonMenu, menuUnion] at hi

/-- Costly self-control also violates the standard-model union axiom. -/
theorem self_control_not_standard : ¬ StandardMenuModel (UtilityPref selfControlValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, selfControlValue, selfControlUtility, menuValue,
    fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, selfControlValue, selfControlUtility, menuValue,
    fishMenu, steakMenu, singletonMenu, menuUnion, Finset.sup'_insert] at hi

/-- Strict preference for flexibility violates the axiom by raising the union value. -/
theorem flexibility_not_standard :
    ¬ StandardMenuModel (UtilityPref flexibilityExampleValue) := by
  intro h
  have ha := standardModel_axiom h fishMenu steakMenu
  have hi := ha (by norm_num [UtilityPref, flexibilityExampleValue, flexibilityStateUtility,
    menuValue, fishMenu, steakMenu, singletonMenu])
  norm_num [Indifferent, UtilityPref, flexibilityExampleValue, flexibilityStateUtility, menuValue,
    fishMenu, steakMenu, singletonMenu, menuUnion, Finset.sup'_insert] at hi

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subjective states and preference for flexibility

Kreps I, Problem 7.4, p. 165. Monotonicity and irrelevance of extra options generate
a finite subjective state space. Its binary state utilities record whether adding a
particular outcome improves a reference menu. The statewise maximum representation
has an aggregator strictly increasing on its actual range.
-/

namespace Kreps.DynamicChoice

universe u

variable {X : Type u}

/-- Increasing numerical preference for flexibility and irrelevance of valueless extra options. -/
def FlexibilityAxioms (U : Menu X → ℝ) : Prop :=
  (∀ s t, s.1 ⊆ t.1 → U s ≤ U t) ∧
    (∀ s t, s.1 ⊆ t.1 → U s = U t → ∀ v, U (menuUnion s v) = U (menuUnion t v))

/-- Union of menus is commutative. -/
theorem menuUnion_comm (s t : Menu X) : menuUnion s t = menuUnion t s := by
  classical
  apply Subtype.ext
  exact Finset.union_comm _ _

/-- Union of menus is associative. -/
theorem menuUnion_assoc (s t v : Menu X) :
    menuUnion (menuUnion s t) v = menuUnion s (menuUnion t v) := by
  classical
  apply Subtype.ext
  exact Finset.union_assoc _ _ _

/-- Joining a menu to itself adds no alternatives. -/
@[simp] theorem menuUnion_self (s : Menu X) : menuUnion s s = s := by
  classical
  apply Subtype.ext
  exact Finset.union_self _

/-- The first constituent is contained in the union. -/
theorem menu_subset_union_left (s t : Menu X) : s.1 ⊆ (menuUnion s t).1 := by
  classical
  exact Finset.subset_union_left

/-- The second constituent is contained in the union. -/
theorem menu_subset_union_right (s t : Menu X) : t.1 ⊆ (menuUnion s t).1 := by
  classical
  exact Finset.subset_union_right

/-- A collection adds no value exactly when none of its members individually adds value. -/
theorem union_no_gain_iff {U : Menu X → ℝ} (hU : FlexibilityAxioms U) (s t : Menu X) :
    U (menuUnion s t) = U t ↔
      ∀ x ∈ s.1, U (menuUnion (singletonMenu x) t) = U t := by
  classical
  constructor
  · intro h x hx
    apply le_antisymm
    · calc
        U (menuUnion (singletonMenu x) t) ≤ U (menuUnion s t) := hU.1 _ _ (by
          simpa [menuUnion, singletonMenu] using
            Finset.union_subset_union (Finset.singleton_subset_iff.mpr hx) (Finset.Subset.refl _))
        _ = U t := h
    · exact hU.1 _ _ (menu_subset_union_right _ _)
  · obtain ⟨s, hs⟩ := s
    induction s using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert x s hx ih =>
        intro h
        by_cases hn : s.Nonempty
        · let v : Menu X := ⟨s, hn⟩
          have hv : U (menuUnion v t) = U t :=
            ih hn (fun y hy => h y (Finset.mem_insert_of_mem hy))
          have hxv := h x (Finset.mem_insert_self _ _)
          have he := hU.2 t (menuUnion v t) (menu_subset_union_right _ _) hv.symm
            (singletonMenu x)
          have hs' : (⟨insert x s, hs⟩ : Menu X) = menuUnion (singletonMenu x) v := by
            apply Subtype.ext
            simp [menuUnion, singletonMenu, v]
          rw [hs']
          calc
            U (menuUnion (menuUnion (singletonMenu x) v) t) =
                U (menuUnion (menuUnion v t) (singletonMenu x)) := by
              congr 1
              apply Subtype.ext
              simp [menuUnion, Finset.union_assoc, Finset.union_comm]
            _ = U (menuUnion t (singletonMenu x)) := he.symm
            _ = U t := by rw [menuUnion_comm]; exact hxv
        · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
          subst s
          exact h x (by simp)

/-- At state `t`, an outcome has utility one precisely when it improves reference menu `t`. -/
noncomputable def flexibilitySignal (U : Menu X → ℝ) (x : X) (t : Menu X) : ℝ :=
  if U (menuUnion (singletonMenu x) t) = U t then 0 else 1

/-- The vector of statewise best utilities produced by a menu. -/
noncomputable def flexibilityVector (U : Menu X → ℝ) (s : Menu X) : Menu X → ℝ :=
  fun t => menuValue (fun x => flexibilitySignal U x t) s

/-- All state coordinates are nonnegative. -/
theorem flexibilityVector_nonneg (U : Menu X → ℝ) (s t : Menu X) :
    0 ≤ flexibilityVector U s t := by
  obtain ⟨x, hx⟩ := s.2
  exact le_trans (by unfold flexibilitySignal; split_ifs <;> norm_num)
    (Finset.le_sup' (fun y => flexibilitySignal U y t) hx)

/-- All state coordinates are bounded above by one. -/
theorem flexibilityVector_le_one (U : Menu X → ℝ) (s t : Menu X) :
    flexibilityVector U s t ≤ 1 := by
  apply Finset.sup'_le s.2
  intro x hx
  unfold flexibilitySignal
  split_ifs <;> norm_num

/-- A zero coordinate means that joining the menu to the reference menu adds no value. -/
theorem flexibilityVector_eq_zero_iff {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s t : Menu X) : flexibilityVector U s t = 0 ↔ U (menuUnion s t) = U t := by
  rw [union_no_gain_iff hU]
  constructor
  · intro h x hx
    have hle := Finset.le_sup' (fun y => flexibilitySignal U y t) hx
    change flexibilitySignal U x t ≤ flexibilityVector U s t at hle
    rw [h] at hle
    by_contra hn
    norm_num [flexibilitySignal, hn] at hle
  · intro h
    apply le_antisymm _ (flexibilityVector_nonneg U s t)
    apply Finset.sup'_le s.2
    intro x hx
    simp [flexibilitySignal, h x hx]

/-- The coordinate corresponding to the menu itself is zero. -/
@[simp] theorem flexibilityVector_self {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s : Menu X) : flexibilityVector U s s = 0 := by
  rw [flexibilityVector_eq_zero_iff hU, menuUnion_self]

/-- Coordinatewise vector dominance implies the corresponding menu ranking. -/
theorem flexibilityVector_order {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    {s t : Menu X} (h : flexibilityVector U s ≤ flexibilityVector U t) : U s ≤ U t := by
  have hz : flexibilityVector U s t = 0 :=
    le_antisymm ((h t).trans_eq (flexibilityVector_self hU t))
      (flexibilityVector_nonneg U s t)
  calc
    U s ≤ U (menuUnion s t) := hU.1 _ _ (menu_subset_union_left _ _)
    _ = U t := (flexibilityVector_eq_zero_iff hU s t).mp hz

/-- Tied menus with comparable vectors have identical statewise vectors. -/
theorem flexibilityVector_eq_of_comparable_tie {U : Menu X → ℝ}
    (hU : FlexibilityAxioms U) {s t : Menu X}
    (h : flexibilityVector U s ≤ flexibilityVector U t) (he : U s = U t) :
    flexibilityVector U s = flexibilityVector U t := by
  have hz : flexibilityVector U s t = 0 :=
    le_antisymm ((h t).trans_eq (flexibilityVector_self hU t))
      (flexibilityVector_nonneg U s t)
  have hst := (flexibilityVector_eq_zero_iff hU s t).mp hz
  have hs := hU.2 s (menuUnion s t) (menu_subset_union_left _ _) (he.trans hst.symm)
  have ht := hU.2 t (menuUnion s t) (menu_subset_union_right _ _) hst.symm
  funext v
  have huv : U (menuUnion s v) = U (menuUnion t v) := (hs v).trans (ht v).symm
  obtain ⟨x, hx, hxs⟩ := menuValue_attained (fun x => flexibilitySignal U x v) s
  obtain ⟨y, hy, hyt⟩ := menuValue_attained (fun x => flexibilitySignal U x v) t
  have hs0 := flexibilityVector_eq_zero_iff hU s v
  have ht0 := flexibilityVector_eq_zero_iff hU t v
  change flexibilityVector U s v = flexibilitySignal U x v at hxs
  change flexibilityVector U t v = flexibilitySignal U y v at hyt
  by_cases hx0 : U (menuUnion (singletonMenu x) v) = U v
  · have hsval : flexibilityVector U s v = 0 := by simp [hxs, flexibilitySignal, hx0]
    have htval := ht0.mpr (huv ▸ hs0.mp hsval)
    exact hsval.trans htval.symm
  · have hsval : flexibilityVector U s v = 1 := by simp [hxs, flexibilitySignal, hx0]
    have hy0 : U (menuUnion (singletonMenu y) v) ≠ U v := by
      intro hy0
      have htval : flexibilityVector U t v = 0 := by simp [hyt, flexibilitySignal, hy0]
      have hsval0 := hs0.mpr (huv.symm ▸ ht0.mp htval)
      linarith
    simp [hsval, hyt, flexibilitySignal, hy0]

/-- Strict vector dominance forces strict preference for the menu. -/
theorem flexibilityVector_strict {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    {s t : Menu X} (h : flexibilityVector U s < flexibilityVector U t) : U s < U t := by
  apply lt_of_le_of_ne (flexibilityVector_order hU h.le)
  intro he
  exact h.ne (flexibilityVector_eq_of_comparable_tie hU h.le he)

/-- A numerical aggregator on all vectors, selected from representatives on the actual range. -/
noncomputable def flexibilityAggregator (U : Menu X → ℝ) (v : Menu X → ℝ) : ℝ := by
  classical
  exact if h : ∃ s, flexibilityVector U s = v then U h.choose else 0

/-- The aggregator recovers the original menu valuation exactly. -/
theorem flexibilityAggregator_value {U : Menu X → ℝ} (hU : FlexibilityAxioms U)
    (s : Menu X) : flexibilityAggregator U (flexibilityVector U s) = U s := by
  classical
  unfold flexibilityAggregator
  split_ifs with h
  · have he := h.choose_spec
    exact le_antisymm (flexibilityVector_order hU he.le)
      (flexibilityVector_order hU he.ge)
  · exact False.elim (h ⟨s, rfl⟩)

/-- The aggregator is strictly increasing on the attainable vectors of statewise maxima. -/
theorem flexibilityAggregator_strictMonoOn {U : Menu X → ℝ} (hU : FlexibilityAxioms U) :
    StrictMonoOn (flexibilityAggregator U) (Set.range (flexibilityVector U)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [flexibilityAggregator_value hU, flexibilityAggregator_value hU]
  exact flexibilityVector_strict hU h

/-- Increasing statewise maximum representations satisfy both preference-for-flexibility axioms. -/
theorem statewise_representation_flexibility {S : Type*} (w : X → S → ℝ)
    (a : (S → ℝ) → ℝ)
    (ha : StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s))) :
    FlexibilityAxioms (fun s => a (fun k => menuValue (fun x => w x k) s)) := by
  let v : Menu X → S → ℝ := fun s k => menuValue (fun x => w x k) s
  have hmono : ∀ s t : Menu X, s.1 ⊆ t.1 → v s ≤ v t := by
    intro s t hst k
    exact menuValue_mono _ hst
  constructor
  · intro s t hst
    rcases lt_or_eq_of_le (hmono s t hst) with h | h
    · exact (ha ⟨s, rfl⟩ ⟨t, rfl⟩ h).le
    · exact (congrArg a h).le
  · intro s t hst he q
    have hveq : v s = v t := by
      rcases lt_or_eq_of_le (hmono s t hst) with h | h
      · exact False.elim ((ha ⟨s, rfl⟩ ⟨t, rfl⟩ h).ne he)
      · exact h
    apply congrArg a
    funext k
    rw [menuValue_union, menuValue_union]
    exact congrArg (fun z => max z (menuValue (fun x => w x k) q)) (congrFun hveq k)

/-- The numerical version of Problem 7.4, with a finite state space and exact recovery of values. -/
theorem flexibility_representation [Finite X] (U : Menu X → ℝ) :
    FlexibilityAxioms U ↔
      ∃ (S : Type u) (_ : Finite S) (w : X → S → ℝ) (a : (S → ℝ) → ℝ),
        (∀ s, a (fun k => menuValue (fun x => w x k) s) = U s) ∧
        StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s)) := by
  constructor
  · intro h
    exact ⟨Menu X, inferInstance, flexibilitySignal U, flexibilityAggregator U,
      flexibilityAggregator_value h, flexibilityAggregator_strictMonoOn h⟩
  · rintro ⟨S, _, w, a, hval, ha⟩
    have he : (fun s => a (fun k => menuValue (fun x => w x k) s)) = U := funext hval
    exact he ▸ statewise_representation_flexibility w a ha

/-- The two preference axioms printed in Problem 7.4. -/
def MenuFlexibility (r : Menu X → Menu X → Prop) : Prop :=
  (∀ s t, s.1 ⊆ t.1 → r t s) ∧
    (∀ s t, s.1 ⊆ t.1 → Indifferent r t s →
      ∀ v, Indifferent r (menuUnion s v) (menuUnion t v))

/-- **Problem 7.4**, p. 165. Rational preference has the finite subjective-state representation. -/
theorem problem_7_4 [Finite X] (r : Menu X → Menu X → Prop) (hr : Rational r) :
    MenuFlexibility r ↔
      ∃ (S : Type u) (_ : Finite S) (w : X → S → ℝ) (a : (S → ℝ) → ℝ),
        Represents (fun s => a (fun k => menuValue (fun x => w x k) s)) r ∧
        StrictMonoOn a (Set.range (fun s : Menu X => fun k => menuValue (fun x => w x k) s)) := by
  constructor
  · intro h
    let U := FiniteUtility r
    have hrep : Represents U r := proposition_1_8 hr
    have hU : FlexibilityAxioms U := by
      constructor
      · intro s t hst
        exact (hrep t s).mp (h.1 s t hst)
      · intro s t hst he v
        have hi : Indifferent r t s :=
          ⟨(hrep t s).mpr he.le, (hrep s t).mpr he.ge⟩
        have hu := h.2 s t hst hi v
        exact le_antisymm ((hrep _ _).mp hu.2) ((hrep _ _).mp hu.1)
    obtain ⟨S, hS, w, a, hval, hmono⟩ := (flexibility_representation U).mp hU
    refine ⟨S, hS, w, a, ?_, hmono⟩
    intro s t
    dsimp only
    rw [hval, hval]
    exact hrep s t
  · rintro ⟨S, _, w, a, hrep, hmono⟩
    have hU := statewise_representation_flexibility w a hmono
    constructor
    · intro s t hst
      exact (hrep t s).mpr (hU.1 s t hst)
    · intro s t hst hi v
      have he := le_antisymm ((hrep t s).mp hi.1) ((hrep s t).mp hi.2)
      have hv := hU.2 s t hst he v
      exact ⟨(hrep _ _).mpr hv.ge, (hrep _ _).mpr hv.le⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Logarithmic consumption allocation

Kreps I, Problem 7.1, pp. 162–163. Logarithmic utility is extended by negative infinity
at the boundary, so the nonnegative consumption constraint retains its endpoints.
The supporting inequality supplies global rather than merely first-order optimality.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Real-valued weighted logarithmic utility on the positive orthant. -/
noncomputable def logAllocationUtility (w x : I → ℝ) : ℝ :=
  ∑ i, w i * Real.log (x i)

/-- Its extended-real version assigns negative infinity to boundary consumption. -/
noncomputable def extendedLogUtility (w x : I → ℝ) : EReal := by
  classical
  exact if ∀ i, 0 < x i then (logAllocationUtility w x : EReal) else ⊥

omit [Fintype I] in
/-- The tangent line globally bounds the logarithm at any positive reference point. -/
theorem log_tangent_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  convert h using 1
  field_simp

/-- Utility weights proportional to consumption characterize a global budget optimum. -/
theorem logAllocation_optimal (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k) (hscale : ∀ i, w i = k * y i)
    (x : I → ℝ) (hx : ∀ i, 0 < x i) (hbudget : (∑ i, x i) ≤ ∑ i, y i) :
    logAllocationUtility w x ≤ logAllocationUtility w y := by
  have hsum : (∑ i, w i * (Real.log (x i) - Real.log (y i))) ≤
      ∑ i, k * (x i - y i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (log_tangent_bound (hx i) (hy i)) (hw i)
    convert h using 1
    rw [hscale i]
    field_simp [(hy i).ne']
  have hb : k * ((∑ i, x i) - ∑ i, y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hbudget)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold logAllocationUtility
  linarith

/-- The same optimum dominates all boundary allocations as well. -/
theorem extendedLogUtility_optimal (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k) (hscale : ∀ i, w i = k * y i)
    (x : I → ℝ) (hbudget : (∑ i, x i) ≤ ∑ i, y i) :
    extendedLogUtility w x ≤ extendedLogUtility w y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · simpa [extendedLogUtility, hx, hy] using EReal.coe_le_coe
      (logAllocation_optimal w y hw hy hk hscale x hx hbudget)
  · simp [extendedLogUtility, hx]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stable and changing tastes for vegetables

Kreps I, Problem 7.1, pp. 162–163. Coordinates of a full plan are asparagus today,
asparagus tomorrow, broccoli today, broccoli tomorrow. Zero consumption receives
negative-infinite logarithmic utility, preserving the book's nonnegative domain.
-/

namespace Kreps.DynamicChoice

/-- The stable-taste commitment plan spends 25 on each of the four goods. -/
def stableVegetables : Fin 4 → ℝ := fun _ => 25

/-- Stable tastes give each of the four log consumptions unit weight. -/
def stableVegetableWeights : Fin 4 → ℝ := fun _ => 1

/-- The stable commitment plan exhausts the literal 100-dollar budget. -/
theorem stableVegetables_budget : (∑ i, stableVegetables i) = 100 := by
  norm_num [stableVegetables, Fin.sum_univ_succ]

/-- Problem 7.1(a): the equal allocation is globally optimal, including the boundary. -/
theorem problem_7_1a (x : Fin 4 → ℝ) (hbudget : (∑ i, x i) ≤ 100) :
    extendedLogUtility stableVegetableWeights x ≤
      extendedLogUtility stableVegetableWeights stableVegetables := by
  apply extendedLogUtility_optimal _ _ (by intro i; norm_num [stableVegetableWeights])
    (by intro i; norm_num [stableVegetables]) (k := 1 / 25) (by norm_num)
    (by intro i; norm_num [stableVegetableWeights, stableVegetables])
  simpa [stableVegetables_budget] using hbudget

/-- A two-good future allocation with acquired-taste coefficient determined by today's asparagus. -/
noncomputable def futureVegetables (a s : ℝ) : Fin 2 → ℝ :=
  ![s * (25 + a) / (50 + a), s * 25 / (50 + a)]

/-- The later self weights asparagus by 1 plus one twenty-fifth of earlier consumption. -/
noncomputable def futureVegetableWeights (a : ℝ) : Fin 2 → ℝ := ![1 + a / 25, 1]

/-- The acquired-taste future allocation exhausts savings. -/
theorem futureVegetables_budget {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    (∑ i, futureVegetables a s i) = s := by
  have hn : 50 + a ≠ 0 := by linarith
  simp [futureVegetables, Fin.sum_univ_succ]
  field_simp
  ring

/-- Every future consumption is positive when savings are positive. -/
theorem futureVegetables_pos {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ∀ i, 0 < futureVegetables a s i := by
  intro i
  fin_cases i
  · change 0 < s * (25 + a) / (50 + a)
    positivity
  · change 0 < s * 25 / (50 + a)
    positivity

/-- The optimal future allocation follows from a global logarithmic supporting inequality. -/
theorem futureVegetables_optimal {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (x : Fin 2 → ℝ) (hbudget : (∑ i, x i) ≤ s) :
    extendedLogUtility (futureVegetableWeights a) x ≤
      extendedLogUtility (futureVegetableWeights a) (futureVegetables a s) := by
  have hd : 50 + a ≠ 0 := by linarith
  refine extendedLogUtility_optimal _ _ ?_ (futureVegetables_pos ha hs)
    (k := (50 + a) / (25 * s)) (by positivity) ?_ x ?_
  · intro i
    fin_cases i
    · change 0 ≤ 1 + a / 25
      positivity
    · norm_num [futureVegetableWeights]
  · intro i
    fin_cases i <;> simp [futureVegetableWeights, futureVegetables] <;>
      field_simp [hd, hs.ne']
  · simpa [futureVegetables_budget ha] using hbudget

/-- At zero savings, the only nonnegative feasible future plan is zero consumption. -/
theorem zero_savings_plan (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ 0) : x = futureVegetables 0 0 := by
  simp [Fin.sum_univ_succ] at hb
  funext i
  fin_cases i <;> simp [futureVegetables] <;> linarith [hx 0, hx 1]

/-- Stable future tastes split savings equally. -/
theorem stable_future_optimal {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℝ)
    (hbudget : (∑ i, x i) ≤ s) :
    extendedLogUtility (fun _ : Fin 2 => 1) x ≤
      extendedLogUtility (fun _ : Fin 2 => 1) (fun _ => s / 2) := by
  convert futureVegetables_optimal (a := 0) (by norm_num) hs x hbudget using 1 <;>
    congr 1 <;> funext i <;> fin_cases i <;>
      norm_num [futureVegetableWeights, futureVegetables] <;> ring

/-- A feasible sequential plan determines a feasible full consumption vector. -/
theorem sequentialVegetables_budget {a b s a' b' : ℝ}
    (hfirst : a + b + s ≤ 100) (hlater : a' + b' ≤ s) :
    (∑ i, (![a, a', b, b'] : Fin 4 → ℝ) i) ≤ 100 := by
  simp [Fin.sum_univ_succ]
  linarith

/-- Problem 7.1(b): saving 50, consuming 25 of each good in each period is optimal. -/
theorem problem_7_1b {a b s a' b' : ℝ}
    (hfirst : a + b + s ≤ 100) (hlater : a' + b' ≤ s) :
    extendedLogUtility stableVegetableWeights ![a, a', b, b'] ≤
      extendedLogUtility stableVegetableWeights stableVegetables ∧
    (25 : ℝ) + 25 + 50 = 100 ∧ (25 : ℝ) + 25 = 50 := by
  exact ⟨problem_7_1a _ (sequentialVegetables_budget hfirst hlater), by norm_num⟩

/-- The naive consumer saves 50 as planned, but the later self reallocates it. -/
noncomputable def naiveVegetables : Fin 4 → ℝ := ![25, 100 / 3, 25, 50 / 3]

/-- Problem 7.1(d): naive behavior and its actual later optimum, with exact budget accounting. -/
theorem problem_7_1d :
    naiveVegetables 0 = stableVegetables 0 ∧
    naiveVegetables 2 = stableVegetables 2 ∧
    (![naiveVegetables 1, naiveVegetables 3] : Fin 2 → ℝ) = futureVegetables 25 50 ∧
    (∑ i, naiveVegetables i) = 100 ∧
    (∀ x : Fin 2 → ℝ, (∑ i, x i) ≤ 50 →
      extendedLogUtility (futureVegetableWeights 25) x ≤
      extendedLogUtility (futureVegetableWeights 25)
        ![naiveVegetables 1, naiveVegetables 3]) := by
  have he : (![naiveVegetables 1, naiveVegetables 3] : Fin 2 → ℝ) =
      futureVegetables 25 50 := by
    funext i
    fin_cases i <;> norm_num [naiveVegetables, futureVegetables]
  refine ⟨rfl, rfl, he, by norm_num [naiveVegetables, Fin.sum_univ_succ], ?_⟩
  intro x hx
  rw [he]
  exact futureVegetables_optimal (by norm_num) (by norm_num) x hx

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sophisticated vegetable consumption

Kreps I, Problem 7.1(e), p. 163. Anticipating acquired future tastes reduces the
initial problem to maximizing a rational function. Its maximizer is specified exactly
as a root of a cubic and is certified to lie between 22 and 23.
-/

namespace Kreps.DynamicChoice

open Set

/-- Cubic determining the sophisticated consumer's first asparagus consumption. -/
def sophisticatedVegetablePolynomial (a : ℝ) : ℝ :=
  125000 + 2500 * a - 300 * a ^ 2 - 3 * a ^ 3

/-- The exact cubic has a root in the certified one-dollar interval. -/
theorem sophisticatedVegetable_root_exists :
    ∃ a ∈ Icc (22 : ℝ) 23, sophisticatedVegetablePolynomial a = 0 := by
  have hc : Continuous sophisticatedVegetablePolynomial := by
    unfold sophisticatedVegetablePolynomial
    fun_prop
  exact intermediate_value_Icc' (by norm_num : (22 : ℝ) ≤ 23) hc.continuousOn
    (by norm_num [sophisticatedVegetablePolynomial])

/-- The exact optimal first-period asparagus amount. -/
noncomputable def sophisticatedAsparagus : ℝ :=
  Classical.choose sophisticatedVegetable_root_exists

/-- The selected root satisfies both the equation and its certified bounds. -/
theorem sophisticatedAsparagus_spec :
    sophisticatedAsparagus ∈ Icc (22 : ℝ) 23 ∧
      sophisticatedVegetablePolynomial sophisticatedAsparagus = 0 :=
  Classical.choose_spec sophisticatedVegetable_root_exists

/-- The reduced product of consumptions, up to a positive constant. -/
noncomputable def sophisticatedVegetableProduct (a : ℝ) : ℝ :=
  a * (25 + a) * (100 - a) ^ 3 / (50 + a) ^ 2

/-- An algebraic factorization determines the cubic's sign on both sides of its root. -/
theorem sophisticatedVegetablePolynomial_difference (x a : ℝ) :
    sophisticatedVegetablePolynomial x - sophisticatedVegetablePolynomial a =
      (x - a) * (2500 - 300 * (x + a) - 3 * (x ^ 2 + x * a + a ^ 2)) := by
  unfold sophisticatedVegetablePolynomial
  ring

/-- The polynomial's cofactor is strictly negative for all nonnegative alternatives. -/
theorem sophisticatedVegetable_cofactor_neg {x : ℝ} (hx : 0 ≤ x) :
    2500 - 300 * (x + sophisticatedAsparagus) -
      3 * (x ^ 2 + x * sophisticatedAsparagus + sophisticatedAsparagus ^ 2) < 0 := by
  have ha := sophisticatedAsparagus_spec.1.1
  have hxa : 0 ≤ x * sophisticatedAsparagus := mul_nonneg hx (by linarith)
  nlinarith [sq_nonneg x, sq_nonneg sophisticatedAsparagus]

/-- Derivative of the reduced objective with all rational factors explicit. -/
theorem sophisticatedVegetableProduct_hasDerivAt {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt sophisticatedVegetableProduct
      ((100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3) a := by
  have hn : 50 + a ≠ 0 := by linarith
  convert (((hasDerivAt_id a).mul ((hasDerivAt_id a).const_add 25)).mul
    (((hasDerivAt_id a).const_sub 100).pow 3)).div
    (((hasDerivAt_id a).const_add 50).pow 2) (pow_ne_zero 2 hn) using 1
  · rfl
  · dsimp [sophisticatedVegetablePolynomial]
    field_simp
    ring

/-- The reduced objective has a global maximum at the selected cubic root. -/
theorem sophisticatedVegetableProduct_optimal {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 100) :
    sophisticatedVegetableProduct x ≤
      sophisticatedVegetableProduct sophisticatedAsparagus := by
  obtain ⟨ha0, ha1⟩ := sophisticatedAsparagus_spec.1
  have hz := sophisticatedAsparagus_spec.2
  have hder := @sophisticatedVegetableProduct_hasDerivAt
  have hc : ContinuousOn sophisticatedVegetableProduct (Icc (0 : ℝ) 100) := by
    intro a ha
    exact (hder ha.1).continuousAt.continuousWithinAt
  rcases le_total x sophisticatedAsparagus with h | h
  · have hm : MonotoneOn sophisticatedVegetableProduct (Icc (0 : ℝ) sophisticatedAsparagus) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun a => (100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3)
        (hc.mono (by intro a ha'; exact ⟨ha'.1, ha'.2.trans (by linarith)⟩)) ?_ ?_
      · intro a ha'
        exact (hder (interior_subset ha').1).hasDerivWithinAt
      · intro a ha'
        have ham := interior_subset ha'
        have hp : 0 ≤ sophisticatedVegetablePolynomial a := by
          have hf := sophisticatedVegetablePolynomial_difference a sophisticatedAsparagus
          rw [hz, sub_zero] at hf
          rw [hf]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ham.2)
            (sophisticatedVegetable_cofactor_neg ham.1).le
        exact div_nonneg (mul_nonneg (sq_nonneg _) hp)
          (pow_nonneg (add_nonneg (by norm_num) ham.1) _)
    exact hm ⟨hx.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · have hm : AntitoneOn sophisticatedVegetableProduct (Icc sophisticatedAsparagus 100) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun a => (100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3)
        (hc.mono (by intro a ha'; exact ⟨by linarith [ha'.1], ha'.2⟩)) ?_ ?_
      · intro a ha'
        exact (hder (by linarith [(interior_subset ha').1])).hasDerivWithinAt
      · intro a ha'
        have ham := interior_subset ha'
        have han : 0 ≤ a := by linarith [ham.1]
        have hp : sophisticatedVegetablePolynomial a ≤ 0 := by
          have hf := sophisticatedVegetablePolynomial_difference a sophisticatedAsparagus
          rw [hz, sub_zero] at hf
          rw [hf]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ham.1)
            (sophisticatedVegetable_cofactor_neg han).le
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp) (by positivity)
    exact hm ⟨le_rfl, by linarith⟩ ⟨h, hx.2⟩ h

/-- The full consumption plan induced by initial choices and the later self's optimum. -/
noncomputable def sophisticatedSequentialPlan (a b s : ℝ) : Fin 4 → ℝ :=
  ![a, futureVegetables a s 0, b, futureVegetables a s 1]

/-- The sophisticated optimum, with savings twice initial broccoli consumption. -/
noncomputable def sophisticatedVegetables : Fin 4 → ℝ :=
  sophisticatedSequentialPlan sophisticatedAsparagus ((100 - sophisticatedAsparagus) / 3)
    (2 * (100 - sophisticatedAsparagus) / 3)

/-- The induced plan spends exactly the initial consumption plus savings. -/
theorem sophisticatedSequentialPlan_budget {a : ℝ} (ha : 0 ≤ a) (b s : ℝ) :
    (∑ i, sophisticatedSequentialPlan a b s i) = a + b + s := by
  have hf := futureVegetables_budget ha s
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hf
  change futureVegetables a s 0 + futureVegetables a s 1 = s at hf
  simp [sophisticatedSequentialPlan, Fin.sum_univ_succ]
  linarith

/-- The exact sophisticated plan has positive consumption in all four coordinates. -/
theorem sophisticatedVegetables_pos : ∀ i, 0 < sophisticatedVegetables i := by
  obtain ⟨ha0, ha1⟩ := sophisticatedAsparagus_spec.1
  have hf := futureVegetables_pos (a := sophisticatedAsparagus)
    (s := 2 * (100 - sophisticatedAsparagus) / 3) (by linarith) (by linarith)
  intro i
  fin_cases i
  · change 0 < sophisticatedAsparagus
    linarith
  · exact hf 0
  · change 0 < (100 - sophisticatedAsparagus) / 3
    linarith
  · exact hf 1

/-- The sophisticated plan exhausts the original 100-dollar budget. -/
theorem sophisticatedVegetables_budget : (∑ i, sophisticatedVegetables i) = 100 := by
  unfold sophisticatedVegetables
  rw [sophisticatedSequentialPlan_budget (by linarith [sophisticatedAsparagus_spec.1.1])]
  ring

/-- A polynomial identity gives the optimal broccoli/savings split for each initial asparagus. -/
theorem broccoli_savings_product_bound {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    b * s ^ 2 ≤ 4 * (b + s) ^ 3 / 27 := by
  have h := mul_nonneg (sq_nonneg (s - 2 * b)) (show 0 ≤ 4 * s + b by linarith)
  nlinarith

/-- Full-plan consumption products reduce to the one-variable objective. -/
theorem sophisticatedSequentialPlan_product_bound {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hbudget : a + b + s ≤ 100) :
    (∏ i, sophisticatedSequentialPlan a b s i) ≤
      (100 / 27) * sophisticatedVegetableProduct a := by
  have hn : 50 + a ≠ 0 := by linarith
  have hc : (b + s) ^ 3 ≤ (100 - a) ^ 3 := by
    gcongr
    linarith
  have hbs : b * s ^ 2 ≤ 4 * (100 - a) ^ 3 / 27 :=
    (broccoli_savings_product_bound hb hs).trans (by linarith)
  have hf : 0 ≤ 25 * a * (25 + a) / (50 + a) ^ 2 := by positivity
  have hp := mul_le_mul_of_nonneg_left hbs hf
  convert hp using 1 <;>
    simp [sophisticatedSequentialPlan, futureVegetables, Fin.prod_univ_succ,
      sophisticatedVegetableProduct]
  all_goals field_simp
  all_goals ring

/-- The chosen broccoli/savings split attains the reduced product bound. -/
theorem sophisticatedVegetables_product : (∏ i, sophisticatedVegetables i) =
    (100 / 27) * sophisticatedVegetableProduct sophisticatedAsparagus := by
  have hn : 50 + sophisticatedAsparagus ≠ 0 := by
    linarith [sophisticatedAsparagus_spec.1.1]
  simp [sophisticatedVegetables, sophisticatedSequentialPlan, futureVegetables,
    Fin.prod_univ_succ, sophisticatedVegetableProduct]
  field_simp
  ring

/-- Under stable logarithmic tastes, comparing products compares total utility. -/
theorem stableVegetableUtility_product_order (x y : Fin 4 → ℝ)
    (hy : ∀ i, 0 < y i) (hp : (∏ i, x i) ≤ ∏ i, y i) :
    extendedLogUtility stableVegetableWeights x ≤
      extendedLogUtility stableVegetableWeights y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · have hlog := Real.log_le_log (Finset.prod_pos (fun i _ => hx i)) hp
    rw [Real.log_prod (fun i _ => (hx i).ne'), Real.log_prod (fun i _ => (hy i).ne')]
      at hlog
    simpa [extendedLogUtility, hx, hy, logAllocationUtility, stableVegetableWeights]
      using EReal.coe_le_coe hlog
  · simp [extendedLogUtility, hx]

/-- Problem 7.1(e): the exact cubic-root plan is globally optimal for the sophisticated self. -/
theorem problem_7_1e {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hbudget : a + b + s ≤ 100) :
    extendedLogUtility stableVegetableWeights (sophisticatedSequentialPlan a b s) ≤
      extendedLogUtility stableVegetableWeights sophisticatedVegetables := by
  apply stableVegetableUtility_product_order _ _ sophisticatedVegetables_pos
  rw [sophisticatedVegetables_product]
  exact (sophisticatedSequentialPlan_product_bound ha hb hs hbudget).trans
    (mul_le_mul_of_nonneg_left
      (sophisticatedVegetableProduct_optimal ⟨ha, by linarith⟩) (by norm_num))

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Acquired tastes with stable preferences

Kreps I, Problem 7.1(c), pp. 162–163. The stable acquired-taste objective differs
from both naive and sophisticated changing tastes. Conditional allocation reduces
the problem to a strictly concave one-variable objective.
-/

namespace Kreps.DynamicChoice

open Set

/-- The reduced acquired-taste value, with its constant `2 log 25` omitted. -/
noncomputable def acquiredTasteValue (a : ℝ) : ℝ :=
  Real.log a + (75 + a) / 25 * Real.log (100 - a) +
    (25 + a) / 25 * Real.log (25 + a) - (75 + a) / 25 * Real.log (75 + a)

/-- The marginal value of initial asparagus after optimizing all remaining consumption. -/
noncomputable def acquiredTasteMarginal (a : ℝ) : ℝ :=
  1 / a + (Real.log (100 - a) + Real.log (25 + a) - Real.log (75 + a)) / 25 -
    (75 + a) / (25 * (100 - a))

/-- Derivative of the reduced objective on its entire interior domain. -/
theorem acquiredTasteValue_hasDerivAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    HasDerivAt acquiredTasteValue (acquiredTasteMarginal a) a := by
  have h0 := ha.1.ne'
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  have hd := ((Real.hasDerivAt_log h0).add
    ((((hasDerivAt_id a).const_add 75).div_const 25).mul
      (((hasDerivAt_id a).const_sub 100).log h100))).add
    ((((hasDerivAt_id a).const_add 25).div_const 25).mul
      (((hasDerivAt_id a).const_add 25).log h25))
  convert hd.sub ((((hasDerivAt_id a).const_add 75).div_const 25).mul
    (((hasDerivAt_id a).const_add 75).log h75)) using 1
  · rfl
  · dsimp [acquiredTasteMarginal]
    field_simp
    ring

/-- The second derivative is strictly negative even near either consumption boundary. -/
theorem acquiredTasteMarginal_hasDerivAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    HasDerivAt acquiredTasteMarginal
      (-(1 / a ^ 2) + 2 / ((25 + a) * (75 + a)) -
        1 / (25 * (100 - a)) - 7 / (100 - a) ^ 2) a := by
  have h0 := ha.1.ne'
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  have hd := ((hasDerivAt_const a (1 : ℝ)).div (hasDerivAt_id a) h0).add
    ((((((hasDerivAt_id a).const_sub 100).log h100).add
      (((hasDerivAt_id a).const_add 25).log h25)).sub
      (((hasDerivAt_id a).const_add 75).log h75)).div_const 25)
  convert hd.sub (((hasDerivAt_id a).const_add 75).div
    (((hasDerivAt_id a).const_sub 100).const_mul 25) (mul_ne_zero (by norm_num) h100))
    using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- A useful reciprocal bound controls the sole positive term in the second derivative. -/
theorem acquiredTaste_reciprocal_bound {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    2 / ((25 + a) * (75 + a)) < 1 / a ^ 2 := by
  apply (div_lt_div_iff₀ (by nlinarith [ha.1] : 0 < (25 + a) * (75 + a))
    (sq_pos_of_pos ha.1)).mpr
  nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]

/-- Strictly decreasing marginal value gives a unique interior optimum. -/
theorem acquiredTasteMarginal_strictAnti :
    StrictAntiOn acquiredTasteMarginal (Ioo (0 : ℝ) 100) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    (f' := fun a => -(1 / a ^ 2) + 2 / ((25 + a) * (75 + a)) -
      1 / (25 * (100 - a)) - 7 / (100 - a) ^ 2) ?_ ?_ ?_
  · intro a ha
    exact (acquiredTasteMarginal_hasDerivAt ha).continuousAt.continuousWithinAt
  · intro a ha
    exact (acquiredTasteMarginal_hasDerivAt (interior_subset ha)).hasDerivWithinAt
  · intro a ha
    have ham := interior_subset ha
    have h := acquiredTaste_reciprocal_bound ham
    have h1 : 0 < 1 / (25 * (100 - a)) := by
      have := ham.2
      positivity
    have h2 : 0 ≤ 7 / (100 - a) ^ 2 := by positivity
    linarith

/-- The logarithmic term can be written as the log of optimal future asparagus. -/
theorem acquiredTasteMarginal_log_form {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    acquiredTasteMarginal a =
      1 / a + Real.log ((25 + a) * (100 - a) / (75 + a)) / 25 -
        (75 + a) / (25 * (100 - a)) := by
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  rw [Real.log_div (mul_ne_zero h25 h100) h75, Real.log_mul h25 h100]
  unfold acquiredTasteMarginal
  ring

/-- The marginal value is positive at 25; the proof uses a certified logarithm lower bound. -/
theorem acquiredTasteMarginal_at_25 : 0 < acquiredTasteMarginal 25 := by
  rw [acquiredTasteMarginal_log_form (by norm_num)]
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 75 / 2)
  norm_num at h ⊢
  linarith

/-- The marginal value is negative at 90; the proof uses a certified logarithm upper bound. -/
theorem acquiredTasteMarginal_at_90 : acquiredTasteMarginal 90 < 0 := by
  rw [acquiredTasteMarginal_log_form (by norm_num)]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 230 / 33)
  norm_num at h ⊢
  linarith

/-- An exact interior root exists, without assuming first-order conditions are solvable. -/
theorem acquiredTaste_root_exists : ∃ a ∈ Icc (25 : ℝ) 90, acquiredTasteMarginal a = 0 := by
  have hc : ContinuousOn acquiredTasteMarginal (Icc (25 : ℝ) 90) := by
    intro a ha
    exact (acquiredTasteMarginal_hasDerivAt
      ⟨by linarith [ha.1], by linarith [ha.2]⟩).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (by norm_num : (25 : ℝ) ≤ 90) hc
    ⟨acquiredTasteMarginal_at_90.le, acquiredTasteMarginal_at_25.le⟩

/-- Exact initial asparagus in the acquired-taste optimum. -/
noncomputable def acquiredAsparagus : ℝ := Classical.choose acquiredTaste_root_exists

/-- The optimal initial asparagus satisfies the root equation and certified bounds. -/
theorem acquiredAsparagus_spec : acquiredAsparagus ∈ Icc (25 : ℝ) 90 ∧
    acquiredTasteMarginal acquiredAsparagus = 0 :=
  Classical.choose_spec acquiredTaste_root_exists

/-- The reduced acquired-taste objective is globally maximized by the constructed root. -/
theorem acquiredTasteValue_optimal {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 100) :
    acquiredTasteValue x ≤ acquiredTasteValue acquiredAsparagus := by
  obtain ⟨ha0, ha1⟩ := acquiredAsparagus_spec.1
  have ha : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 := ⟨by linarith, by linarith⟩
  have hz := acquiredAsparagus_spec.2
  have hanti := acquiredTasteMarginal_strictAnti.antitoneOn
  rcases le_total x acquiredAsparagus with h | h
  · have hsub : Icc x acquiredAsparagus ⊆ Ioo (0 : ℝ) 100 := by
      intro a ha'
      exact ⟨hx.1.trans_le ha'.1, ha'.2.trans_lt ha.2⟩
    have hm : MonotoneOn acquiredTasteValue (Icc x acquiredAsparagus) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := acquiredTasteMarginal) ?_ ?_ ?_
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub ha')).continuousAt.continuousWithinAt
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub (interior_subset ha'))).hasDerivWithinAt
      · intro a ha'
        have hi := interior_subset ha'
        simpa [hz] using hanti (hsub hi) ha hi.2
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hsub : Icc acquiredAsparagus x ⊆ Ioo (0 : ℝ) 100 := by
      intro a ha'
      exact ⟨ha.1.trans_le ha'.1, ha'.2.trans_lt hx.2⟩
    have hm : AntitoneOn acquiredTasteValue (Icc acquiredAsparagus x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := acquiredTasteMarginal) ?_ ?_ ?_
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub ha')).continuousAt.continuousWithinAt
      · intro a ha'
        exact (acquiredTasteValue_hasDerivAt (hsub (interior_subset ha'))).hasDerivWithinAt
      · intro a ha'
        have hi := interior_subset ha'
        simpa [hz] using hanti ha (hsub hi) hi.1
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

/-- Conditional taste weights on future asparagus, current broccoli and future broccoli. -/
noncomputable def acquiredTailWeights (a : ℝ) : Fin 3 → ℝ := ![1 + a / 25, 1, 1]

/-- Optimal remaining purchases after fixing initial asparagus. -/
noncomputable def acquiredTail (a : ℝ) : Fin 3 → ℝ :=
  ![(25 + a) * (100 - a) / (75 + a),
    25 * (100 - a) / (75 + a), 25 * (100 - a) / (75 + a)]

/-- Conditional allocation is strictly positive on the whole economically relevant interior. -/
theorem acquiredTail_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    ∀ i, 0 < acquiredTail a i := by
  have h0 := ha.1
  have h100 : 0 < 100 - a := sub_pos.mpr ha.2
  intro i
  fin_cases i
  · change 0 < (25 + a) * (100 - a) / (75 + a)
    positivity
  · change 0 < 25 * (100 - a) / (75 + a)
    positivity
  · change 0 < 25 * (100 - a) / (75 + a)
    positivity

/-- Conditional purchases exhaust the remaining wealth. -/
theorem acquiredTail_budget {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, acquiredTail a i) = 100 - a := by
  have hn : 75 + a ≠ 0 := by linarith
  simp [acquiredTail, Fin.sum_univ_succ]
  field_simp
  ring

/-- The conditional allocation is a global logarithmic optimum. -/
theorem acquiredTail_optimal {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hbudget : (∑ i, x i) ≤ 100 - a) :
    logAllocationUtility (acquiredTailWeights a) x ≤
      logAllocationUtility (acquiredTailWeights a) (acquiredTail a) := by
  have h0 := ha.1
  have h100 : 0 < 100 - a := sub_pos.mpr ha.2
  have hn : 75 + a ≠ 0 := by linarith
  refine logAllocation_optimal _ _ ?_ (acquiredTail_pos ha)
    (k := (75 + a) / (25 * (100 - a))) (by positivity) ?_ x hx ?_
  · intro i
    fin_cases i
    · change 0 ≤ 1 + a / 25
      positivity
    · norm_num [acquiredTailWeights]
    · norm_num [acquiredTailWeights]
  · intro i
    fin_cases i <;> simp [acquiredTailWeights, acquiredTail] <;> field_simp
  · simpa [acquiredTail_budget ha.1.le] using hbudget

/-- The full plan at a given initial asparagus quantity. -/
noncomputable def acquiredPlan (a : ℝ) : Fin 4 → ℝ :=
  ![a, acquiredTail a 0, acquiredTail a 1, acquiredTail a 2]

/-- The acquired-taste utility weights of a full consumption vector. -/
noncomputable def acquiredWeights (a : ℝ) : Fin 4 → ℝ := ![1, 1 + a / 25, 1, 1]

/-- The acquired-taste utility extends to the boundary by negative infinity. -/
noncomputable def acquiredVegetableUtility (x : Fin 4 → ℝ) : EReal :=
  extendedLogUtility (acquiredWeights (x 0)) x

/-- The reduced objective exactly equals optimized full-plan utility, up to its stated constant. -/
theorem acquiredPlan_value {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 100) :
    logAllocationUtility (acquiredWeights a) (acquiredPlan a) =
      acquiredTasteValue a + 2 * Real.log 25 := by
  have h100 : 100 - a ≠ 0 := by linarith [ha.2]
  have h25 : 25 + a ≠ 0 := by linarith [ha.1]
  have h75 : 75 + a ≠ 0 := by linarith [ha.1]
  simp [logAllocationUtility, acquiredWeights, acquiredPlan, acquiredTail,
    Fin.sum_univ_succ, Real.log_div (mul_ne_zero h25 h100) h75,
    Real.log_div (mul_ne_zero (by norm_num : (25 : ℝ) ≠ 0) h100) h75,
    Real.log_mul h25 h100, Real.log_mul (by norm_num : (25 : ℝ) ≠ 0) h100,
    acquiredTasteValue]
  ring

/-- The exact acquired-taste optimum consumes the chosen root initially. -/
noncomputable def acquiredVegetables : Fin 4 → ℝ := acquiredPlan acquiredAsparagus

/-- The full acquired-taste optimum has no zero-consumption coordinates. -/
theorem acquiredVegetables_pos : ∀ i, 0 < acquiredVegetables i := by
  obtain ⟨ha0, ha1⟩ := acquiredAsparagus_spec.1
  have ha : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 := ⟨by linarith, by linarith⟩
  have ht := acquiredTail_pos ha
  intro i
  fin_cases i
  · exact ha.1
  · exact ht 0
  · exact ht 1
  · exact ht 2

/-- Commitment and sequential consumption use exactly the original budget. -/
theorem acquiredVegetables_budget : (∑ i, acquiredVegetables i) = 100 := by
  have ht := acquiredTail_budget (a := acquiredAsparagus)
    (by linarith [acquiredAsparagus_spec.1.1])
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  change acquiredTail acquiredAsparagus 0 +
    (acquiredTail acquiredAsparagus 1 + acquiredTail acquiredAsparagus 2) =
      100 - acquiredAsparagus at ht
  simp [acquiredVegetables, acquiredPlan, Fin.sum_univ_succ]
  linarith

/-- Global commitment optimality for every feasible full consumption vector. -/
theorem acquiredVegetables_optimal (x : Fin 4 → ℝ) (hbudget : (∑ i, x i) ≤ 100) :
    acquiredVegetableUtility x ≤ acquiredVegetableUtility acquiredVegetables := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · have hsum : x 0 + (x 1 + (x 2 + x 3)) ≤ 100 := by
      simpa [Fin.sum_univ_succ] using hbudget
    have ha : x 0 ∈ Ioo (0 : ℝ) 100 :=
      ⟨hx 0, by linarith [hx 1, hx 2, hx 3]⟩
    have ht := acquiredTail_optimal ha (![x 1, x 2, x 3])
      (by
        intro i
        fin_cases i
        · exact hx 1
        · exact hx 2
        · exact hx 3)
      (by simpa [Fin.sum_univ_succ] using (show x 1 + (x 2 + x 3) ≤ 100 - x 0 by
        linarith))
    have hc : logAllocationUtility (acquiredWeights (x 0)) x ≤
        logAllocationUtility (acquiredWeights (x 0)) (acquiredPlan (x 0)) := by
      simp [logAllocationUtility, acquiredTailWeights, Fin.sum_univ_succ] at ht
      simp [logAllocationUtility, acquiredWeights, acquiredPlan, Fin.sum_univ_succ]
      linarith
    have har : acquiredAsparagus ∈ Ioo (0 : ℝ) 100 :=
      ⟨by linarith [acquiredAsparagus_spec.1.1], by linarith [acquiredAsparagus_spec.1.2]⟩
    have hv : logAllocationUtility (acquiredWeights (x 0)) (acquiredPlan (x 0)) ≤
        logAllocationUtility (acquiredWeights acquiredAsparagus)
          (acquiredPlan acquiredAsparagus) := by
      rw [acquiredPlan_value ha, acquiredPlan_value har]
      linarith [acquiredTasteValue_optimal ha]
    have hpos : ∀ i, 0 < acquiredPlan acquiredAsparagus i := acquiredVegetables_pos
    change extendedLogUtility (acquiredWeights (x 0)) x ≤
      extendedLogUtility (acquiredWeights acquiredAsparagus) (acquiredPlan acquiredAsparagus)
    simpa [extendedLogUtility, hx, hpos] using EReal.coe_le_coe (hc.trans hv)
  · simp [acquiredVegetableUtility, extendedLogUtility, hx]

/-- The commitment optimum prescribes exactly the later self's optimum from its savings. -/
theorem acquiredVegetables_sequential :
    futureVegetables (acquiredVegetables 0)
      (acquiredVegetables 1 + acquiredVegetables 3) =
        ![acquiredVegetables 1, acquiredVegetables 3] := by
  have h50 : 50 + acquiredAsparagus ≠ 0 := by
    linarith [acquiredAsparagus_spec.1.1]
  have h75 : 75 + acquiredAsparagus ≠ 0 := by
    linarith [acquiredAsparagus_spec.1.1]
  funext i
  fin_cases i <;>
    simp [futureVegetables, acquiredVegetables, acquiredPlan, acquiredTail] <;> field_simp
  all_goals ring

/-- Problem 7.1(c): stable acquired tastes yield a globally optimal, dynamically consistent plan. -/
theorem problem_7_1c :
    (∀ x : Fin 4 → ℝ, (∑ i, x i) ≤ 100 →
      acquiredVegetableUtility x ≤ acquiredVegetableUtility acquiredVegetables) ∧
    (∑ i, acquiredVegetables i) = 100 ∧
    futureVegetables (acquiredVegetables 0)
      (acquiredVegetables 1 + acquiredVegetables 3) =
        ![acquiredVegetables 1, acquiredVegetables 3] :=
  ⟨acquiredVegetables_optimal, acquiredVegetables_budget, acquiredVegetables_sequential⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Allocating consumption with square-root utility

Kreps I, Problem 7.2, pp. 163–164. A direct sum-of-squares argument proves global
optimality, including boundary allocations, for the weighted square-root problems
that occur in commitment and later-self optimization.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Weighted square-root utility of an intertemporal consumption vector. -/
noncomputable def sqrtAllocationUtility (w x : I → ℝ) : ℝ := ∑ i, w i * Real.sqrt (x i)

/-- The candidate allocation makes consumption proportional to squared utility weights. -/
def sqrtAllocation (w : I → ℝ) (k : ℝ) : I → ℝ := fun i => (k * w i) ^ 2

omit [Fintype I] in
/-- The candidate is feasible on the nonnegative orthant. -/
theorem sqrtAllocation_nonneg (w : I → ℝ) (k : ℝ) (i : I) :
    0 ≤ sqrtAllocation w k i := sq_nonneg _

omit [Fintype I] in
/-- The square-root identity at the candidate. -/
theorem sqrtAllocation_sqrt (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 ≤ k)
    (i : I) : Real.sqrt (sqrtAllocation w k i) = k * w i := by
  rw [sqrtAllocation, Real.sqrt_sq (mul_nonneg hk (hw i))]

/-- Total expenditure at the candidate allocation. -/
theorem sqrtAllocation_budget (w : I → ℝ) (k : ℝ) :
    (∑ i, sqrtAllocation w k i) = k ^ 2 * ∑ i, (w i) ^ 2 := by
  simp [sqrtAllocation, mul_pow, Finset.mul_sum]

/-- Utility at the candidate is the scale times the sum of squared weights. -/
theorem sqrtAllocation_utility (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 ≤ k) :
    sqrtAllocationUtility w (sqrtAllocation w k) = k * ∑ i, (w i) ^ 2 := by
  simp only [sqrtAllocationUtility, sqrtAllocation_sqrt w hw hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A global bound follows from a sum of nonnegative squared deviations. -/
theorem sqrtAllocation_support (w x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℝ) :
    2 * k * sqrtAllocationUtility w x ≤ (∑ i, x i) + k ^ 2 * ∑ i, (w i) ^ 2 := by
  have hsum : (∑ i, 2 * k * (w i * Real.sqrt (x i))) ≤
      ∑ i, (x i + k ^ 2 * (w i) ^ 2) := by
    apply Finset.sum_le_sum
    intro i hi
    have hs := sq_nonneg (Real.sqrt (x i) - k * w i)
    have hr := Real.sq_sqrt (hx i)
    nlinarith
  simpa [sqrtAllocationUtility, Finset.sum_add_distrib, Finset.mul_sum] using hsum

/-- Global optimality among every nonnegative allocation within the budget. -/
theorem sqrtAllocation_optimal (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 < k)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hbudget : (∑ i, x i) ≤ ∑ i, sqrtAllocation w k i) :
    sqrtAllocationUtility w x ≤ sqrtAllocationUtility w (sqrtAllocation w k) := by
  have hs := sqrtAllocation_support w x hx k
  rw [sqrtAllocation_budget] at hbudget
  rw [sqrtAllocation_utility w hw hk.le]
  nlinarith

/-- Strict optimality when the alternative differs from the candidate in any coordinate. -/
theorem sqrtAllocation_strict_optimal (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {k : ℝ} (hk : 0 < k) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hbudget : (∑ i, x i) ≤ ∑ i, sqrtAllocation w k i) (hne : x ≠ sqrtAllocation w k) :
    sqrtAllocationUtility w x < sqrtAllocationUtility w (sqrtAllocation w k) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hroot : Real.sqrt (x j) - k * w j ≠ 0 := by
    intro he
    have he' : Real.sqrt (x j) = k * w j := sub_eq_zero.mp he
    have hr := Real.sq_sqrt (hx j)
    rw [he'] at hr
    exact hj hr.symm
  have hsum : (∑ i, 2 * k * (w i * Real.sqrt (x i))) <
      ∑ i, (x i + k ^ 2 * (w i) ^ 2) := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hs := sq_nonneg (Real.sqrt (x i) - k * w i)
      have hr := Real.sq_sqrt (hx i)
      nlinarith
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have hs := sq_pos_of_ne_zero hroot
      have hr := Real.sq_sqrt (hx j)
      nlinarith
  have hs : 2 * k * sqrtAllocationUtility w x <
      (∑ i, x i) + k ^ 2 * ∑ i, (w i) ^ 2 := by
    simpa [sqrtAllocationUtility, Finset.sum_add_distrib, Finset.mul_sum] using hsum
  rw [sqrtAllocation_budget] at hbudget
  rw [sqrtAllocation_utility w hw hk.le]
  nlinarith

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hyperbolic discounting with square-root utility

Kreps I, Problem 7.2, pp. 163–164. The commitment weights are exactly 1, 0.5 and
0.4. At date one, the relative weights become 1 and 0.5. Global optimization of
both problems is obtained from the square-root allocation theorem.
-/

namespace Kreps.DynamicChoice

/-- Time-zero discount weights in the printed example. -/
noncomputable def initialDiscountWeights : Fin 3 → ℝ := ![1, 1 / 2, 2 / 5]

/-- The exact commitment consumption plan. -/
noncomputable def commitmentConsumption : Fin 3 → ℝ := ![10000 / 141, 2500 / 141, 1600 / 141]

/-- The square-root scale associated with commitment. -/
noncomputable def commitmentScale : ℝ := 100 / Real.sqrt 141

/-- The commitment scale is strictly positive. -/
theorem commitmentScale_pos : 0 < commitmentScale := by
  unfold commitmentScale
  positivity

/-- The closed-form plan is the square-root optimizer for the printed weights. -/
theorem commitmentConsumption_eq_allocation :
    commitmentConsumption = sqrtAllocation initialDiscountWeights commitmentScale := by
  funext i
  have hr : (Real.sqrt 141) ^ 2 = 141 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 141 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;> norm_num [commitmentConsumption, sqrtAllocation, initialDiscountWeights,
    commitmentScale] <;> field_simp <;> nlinarith

/-- The exact commitment plan exhausts the 100-dollar budget. -/
theorem commitmentConsumption_budget : (∑ i, commitmentConsumption i) = 100 := by
  norm_num [commitmentConsumption, Fin.sum_univ_succ]

/-- **Problem 7.2(a)**. The commitment plan is the unique global optimizer. -/
theorem problem_7_2a (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ 100) :
    sqrtAllocationUtility initialDiscountWeights x ≤
      sqrtAllocationUtility initialDiscountWeights commitmentConsumption ∧
      (x ≠ commitmentConsumption → sqrtAllocationUtility initialDiscountWeights x <
        sqrtAllocationUtility initialDiscountWeights commitmentConsumption) := by
  have hw : ∀ i, 0 ≤ initialDiscountWeights i := by
    intro i
    fin_cases i <;> norm_num [initialDiscountWeights]
  have hb' : (∑ i, x i) ≤ ∑ i, sqrtAllocation initialDiscountWeights commitmentScale i := by
    rw [← commitmentConsumption_eq_allocation, commitmentConsumption_budget]
    exact hb
  rw [commitmentConsumption_eq_allocation]
  exact ⟨sqrtAllocation_optimal _ hw commitmentScale_pos _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw commitmentScale_pos _ hx hb' h⟩

/-- The date-one utility weights after the change in intertemporal tastes. -/
noncomputable def laterDiscountWeights : Fin 2 → ℝ := ![1, 1 / 2]

/-- Optimal date-one division of savings between dates one and two. -/
noncomputable def laterConsumption (s : ℝ) : Fin 2 → ℝ := ![4 * s / 5, s / 5]

/-- The future self spends all remaining wealth. -/
theorem laterConsumption_budget (s : ℝ) : (∑ i, laterConsumption s i) = s := by
  simp [laterConsumption, Fin.sum_univ_succ]
  ring

/-- The future self's exact solution at every strictly positive savings level. -/
theorem laterConsumption_optimal {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ s) :
    sqrtAllocationUtility laterDiscountWeights x ≤
      sqrtAllocationUtility laterDiscountWeights (laterConsumption s) ∧
      (x ≠ laterConsumption s → sqrtAllocationUtility laterDiscountWeights x <
        sqrtAllocationUtility laterDiscountWeights (laterConsumption s)) := by
  let k := 2 * Real.sqrt (s / 5)
  have hk : 0 < k := by dsimp [k]; positivity
  have hw : ∀ i, 0 ≤ laterDiscountWeights i := by
    intro i
    fin_cases i <;> norm_num [laterDiscountWeights]
  have he : laterConsumption s = sqrtAllocation laterDiscountWeights k := by
    funext i
    have hr := Real.sq_sqrt (show 0 ≤ s / 5 by positivity)
    fin_cases i
    · change 4 * s / 5 = (2 * Real.sqrt (s / 5) * 1) ^ 2
      nlinarith
    · change s / 5 = (2 * Real.sqrt (s / 5) * (1 / 2)) ^ 2
      nlinarith
  have hb' : (∑ i, x i) ≤ ∑ i, sqrtAllocation laterDiscountWeights k i := by
    rw [← he, laterConsumption_budget]
    exact hb
  rw [he]
  exact ⟨sqrtAllocation_optimal _ hw hk _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw hk _ hx hb' h⟩

/-- The exact realized plan when the decision maker naively anticipates her initial tastes. -/
noncomputable def naiveConsumption : Fin 3 → ℝ := ![10000 / 141, 3280 / 141, 820 / 141]

/-- **Problem 7.2(b)**. The initial choice follows commitment, and later savings are reallocated. -/
theorem problem_7_2b :
    naiveConsumption 0 = commitmentConsumption 0 ∧
      (fun i : Fin 2 => naiveConsumption i.succ) =
        laterConsumption (100 - commitmentConsumption 0) ∧
      (∑ i, naiveConsumption i) = 100 ∧ naiveConsumption ≠ commitmentConsumption := by
  refine ⟨by norm_num [naiveConsumption, commitmentConsumption], ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [naiveConsumption, commitmentConsumption, laterConsumption]
  · norm_num [naiveConsumption, Fin.sum_univ_succ]
  · intro h
    have he := congrFun h 1
    norm_num [naiveConsumption, commitmentConsumption] at he

/-- The effective time-zero weight on savings when later behavior is anticipated. -/
noncomputable def sophisticatedSavingsWeight : ℝ := 7 / (5 * Real.sqrt 5)

/-- Anticipating the later self yields a two-good square-root problem. -/
noncomputable def sophisticatedWeights : Fin 2 → ℝ := ![1, sophisticatedSavingsWeight]

/-- Time-zero consumption and savings under sophisticated behavior. -/
noncomputable def sophisticatedInitialPlan : Fin 2 → ℝ := ![6250 / 87, 2450 / 87]

/-- The resulting exact three-date consumption plan. -/
noncomputable def sophisticatedConsumption : Fin 3 → ℝ := ![6250 / 87, 1960 / 87, 490 / 87]

/-- The squared effective weight is exactly 49/125. -/
theorem sophisticatedSavingsWeight_sq : sophisticatedSavingsWeight ^ 2 = 49 / 125 := by
  have hr : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold sophisticatedSavingsWeight
  field_simp
  nlinarith

/-- The reduced plan is exactly the square-root allocation for the effective weights. -/
theorem sophisticatedInitialPlan_eq_allocation :
    sophisticatedInitialPlan = sqrtAllocation sophisticatedWeights (Real.sqrt (6250 / 87)) := by
  funext i
  have hr : (Real.sqrt (6250 / 87)) ^ 2 = 6250 / 87 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · change 6250 / 87 = (Real.sqrt (6250 / 87) * 1) ^ 2
    simpa using hr.symm
  · change 2450 / 87 = (Real.sqrt (6250 / 87) * sophisticatedSavingsWeight) ^ 2
    rw [mul_pow, hr, sophisticatedSavingsWeight_sq]
    norm_num

/-- The reduced plan uses exactly the initial 100 dollars. -/
theorem sophisticatedInitialPlan_budget : (∑ i, sophisticatedInitialPlan i) = 100 := by
  norm_num [sophisticatedInitialPlan, Fin.sum_univ_succ]

/-- Substituting the later self's optimal allocation gives the reduced time-zero objective. -/
theorem sophisticated_utility_reduction (c s : ℝ) :
    sqrtAllocationUtility initialDiscountWeights ![c, 4 * s / 5, s / 5] =
      sqrtAllocationUtility sophisticatedWeights ![c, s] := by
  have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  norm_num [sqrtAllocationUtility, initialDiscountWeights, sophisticatedWeights,
    sophisticatedSavingsWeight, Fin.sum_univ_succ, Real.sqrt_div, Real.sqrt_mul (by norm_num :
      (0 : ℝ) ≤ 4)]
  field_simp
  ring

/-- The sophisticated date-zero plan is the unique optimizer of the anticipated objective. -/
theorem sophisticatedInitialPlan_optimal (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ 100) :
    sqrtAllocationUtility sophisticatedWeights x ≤
      sqrtAllocationUtility sophisticatedWeights sophisticatedInitialPlan ∧
      (x ≠ sophisticatedInitialPlan → sqrtAllocationUtility sophisticatedWeights x <
        sqrtAllocationUtility sophisticatedWeights sophisticatedInitialPlan) := by
  have hw : ∀ i, 0 ≤ sophisticatedWeights i := by
    intro i
    fin_cases i
    · norm_num [sophisticatedWeights]
    · dsimp [sophisticatedWeights, sophisticatedSavingsWeight]
      positivity
  have hk : 0 < Real.sqrt (6250 / 87) := Real.sqrt_pos.mpr (by norm_num)
  have hb' : (∑ i, x i) ≤
      ∑ i, sqrtAllocation sophisticatedWeights (Real.sqrt (6250 / 87)) i := by
    rw [← sophisticatedInitialPlan_eq_allocation, sophisticatedInitialPlan_budget]
    exact hb
  rw [sophisticatedInitialPlan_eq_allocation]
  exact ⟨sqrtAllocation_optimal _ hw hk _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw hk _ hx hb' h⟩

/-- The eventual consumption plan follows the optimal later allocation of anticipated savings. -/
theorem sophisticated_plan_consistency :
    sophisticatedConsumption 0 = sophisticatedInitialPlan 0 ∧
      (fun i : Fin 2 => sophisticatedConsumption i.succ) =
        laterConsumption (sophisticatedInitialPlan 1) ∧
      (∑ i, sophisticatedConsumption i) = 100 := by
  refine ⟨by norm_num [sophisticatedConsumption, sophisticatedInitialPlan], ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [sophisticatedConsumption, sophisticatedInitialPlan, laterConsumption]
  · norm_num [sophisticatedConsumption, Fin.sum_univ_succ]

/-- **Problem 7.2(c)**. Anticipating changing tastes gives the optimal sophisticated plan. -/
theorem problem_7_2c (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hb : c + s ≤ 100) :
    sqrtAllocationUtility initialDiscountWeights ![c, 4 * s / 5, s / 5] ≤
      sqrtAllocationUtility initialDiscountWeights sophisticatedConsumption := by
  have hx : ∀ i, 0 ≤ (![c, s] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> assumption
  have hbudget : (∑ i, (![c, s] : Fin 2 → ℝ) i) ≤ 100 := by
    simpa [Fin.sum_univ_succ] using hb
  have h := (sophisticatedInitialPlan_optimal ![c, s] hx hbudget).1
  rw [sophisticated_utility_reduction c s]
  have he : sophisticatedConsumption =
      ![6250 / 87, 4 * (2450 / 87) / 5, (2450 / 87) / 5] := by
    funext i
    fin_cases i <;> norm_num [sophisticatedConsumption]
  rw [he, sophisticated_utility_reduction]
  exact h

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Discrete expectations and contingent optimization

Kreps I, Appendix 6, pp. 491–495. The expectation of a nonnegative extended-valued
continuation is a weighted infinite sum. Pointwise selection of continuations commutes
with the supremum and this expectation. No boundedness, finite state space, finite
action space, attainment or discount factor is imposed.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H I : Type*}

/-- Expectation with discrete masses, including infinite nonnegative expectations. -/
noncomputable def discreteExpectation (p : H → ℝ≥0∞) (f : H → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' h, p h * f h

/-- Discrete expectation preserves pointwise inequalities. -/
theorem discreteExpectation_mono (p : H → ℝ≥0∞) {f g : H → ℝ≥0∞} (h : f ≤ g) :
    discreteExpectation p f ≤ discreteExpectation p g :=
  ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (h i)

/-- A probability mass function assigns expectation one to the constant one. -/
theorem discreteExpectation_one (p : H → ℝ≥0∞) (hp : ∑' h, p h = 1) :
    discreteExpectation p (fun _ => 1) = 1 := by
  simpa [discreteExpectation] using hp

/-- A deterministic transition evaluates the continuation at its unique successor. -/
theorem discreteExpectation_point [DecidableEq H] (h : H) (f : H → ℝ≥0∞) :
    discreteExpectation (fun k => if k = h then 1 else 0) f = f h := by
  classical
  simp [discreteExpectation, ite_mul]

/-- Directed suprema commute with nonnegative infinite sums. -/
theorem tsum_iSup_directed (f : H → I → ℝ≥0∞)
    (hf : ∀ i j, ∃ k, ∀ h, f h i ≤ f h k ∧ f h j ≤ f h k) :
    (∑' h, ⨆ i, f h i) = ⨆ i, ∑' h, f h i := by
  simp_rw [ENNReal.tsum_eq_iSup_sum, ENNReal.finsetSum_iSup hf]
  exact iSup_comm

/-- Contingent selection allows a different continuation at each realized next history. -/
theorem contingent_expectation_sup [Nonempty I] (p : H → ℝ≥0∞)
    (f : I → H → ℝ≥0∞) :
    discreteExpectation p (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, discreteExpectation p (fun h => f (c h) h) := by
  classical
  have hpoint : ∀ h, (⨆ c : H → I, f (c h) h) = ⨆ i, f i h := by
    intro h
    apply le_antisymm
    · exact iSup_le fun c => le_iSup (fun i => f i h) (c h)
    · exact iSup_le fun i => le_iSup_of_le (fun _ => i) le_rfl
  have hdir : ∀ c d : H → I, ∃ e : H → I, ∀ h,
      p h * f (c h) h ≤ p h * f (e h) h ∧ p h * f (d h) h ≤ p h * f (e h) h := by
    intro c d
    refine ⟨fun h => if f (c h) h ≤ f (d h) h then d h else c h, ?_⟩
    intro h
    dsimp
    split_ifs with hc
    · exact ⟨mul_le_mul' le_rfl hc, le_rfl⟩
    · exact ⟨le_rfl, mul_le_mul' le_rfl (le_of_not_ge hc)⟩
  unfold discreteExpectation
  rw [← tsum_iSup_directed _ hdir]
  congr 1
  funext h
  rw [← ENNReal.mul_iSup, hpoint]

/-- Increasing sequences commute with discrete nonnegative expectation. -/
theorem discreteExpectation_iSup (p : H → ℝ≥0∞) (f : ℕ → H → ℝ≥0∞)
    (hf : Monotone f) :
    discreteExpectation p (fun h => ⨆ n, f n h) =
      ⨆ n, discreteExpectation p (f n) := by
  unfold discreteExpectation
  simp_rw [ENNReal.mul_iSup]
  apply tsum_iSup_directed
  intro i j
  refine ⟨max i j, fun h => ?_⟩
  exact ⟨mul_le_mul' le_rfl (hf (le_max_left _ _) h),
    mul_le_mul' le_rfl (hf (le_max_right _ _) h)⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The principle of optimality for contingent strategies

Kreps I, Appendix 6, pp. 491–497. The interface below isolates the conditional
expectation recursion and contingent pasting needed in the book's proof of Bellman's
equation. Histories and strategy spaces can be infinite. Values may be positive infinity.
The Bellman equation is derived from these primitive consistency and pasting laws.

This module covers discrete transition laws and nonnegative extended utility. Constructing
these laws from path measures, and the negative-utility case, are separate obligations.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H P : Type*}

/-- Strategy values, next-history probabilities, the tower law and contingent strategy pasting. -/
structure DiscreteDecisionProblem (H P : Type*) where
  value : P → ℕ → H → ℝ≥0∞
  transition : P → ℕ → H → H → ℝ≥0∞
  probability : ∀ σ t h, ∑' k, transition σ t h k = 1
  tower : ∀ σ t h, value σ t h =
    discreteExpectation (transition σ t h) (value σ (t + 1))
  paste : ∀ π t h (continuation : H → P), ∃ σ,
    value σ t h = discreteExpectation (transition π t h)
      (fun k => value (continuation k) (t + 1) k)

/-- The supremum over all feasible strategies, whether or not it is attained. -/
noncomputable def optimalValue (D : DiscreteDecisionProblem H P) (t : ℕ) (h : H) : ℝ≥0∞ :=
  ⨆ σ, D.value σ t h

/-- One round of conditional expectation using a specified strategy's action. -/
noncomputable def oneStep (D : DiscreteDecisionProblem H P) (σ : P) (t : ℕ)
    (f : H → ℝ≥0∞) (h : H) : ℝ≥0∞ := discreteExpectation (D.transition σ t h) f

/-- Every strategy's value is bounded by the supremum over strategies. -/
theorem value_le_optimal (D : DiscreteDecisionProblem H P) (σ : P) (t : ℕ) (h : H) :
    D.value σ t h ≤ optimalValue D t h := le_iSup (fun π => D.value π t h) σ

/-- **Proposition A6.1**, nonnegative discrete form, allowing unattained suprema. -/
theorem bellman_nonnegative [Nonempty P] (D : DiscreteDecisionProblem H P) (t : ℕ) (h : H) :
    optimalValue D t h = ⨆ σ, oneStep D σ t (optimalValue D (t + 1)) h := by
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [D.tower σ t h]
    exact le_iSup_of_le σ (discreteExpectation_mono _ fun k => value_le_optimal D σ _ k)
  · apply iSup_le
    intro π
    unfold oneStep optimalValue
    rw [contingent_expectation_sup]
    apply iSup_le
    intro c
    obtain ⟨σ, hσ⟩ := D.paste π t h c
    rw [← hσ]
    exact le_iSup (fun π => D.value π t h) σ

/-- A strategy is optimal from every history and every date. -/
def EverywhereOptimal (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, D.value σ t h = optimalValue D t h

/-- **Definition A6.2**. A conserving strategy preserves the optimal continuation value. -/
def Conserving (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, optimalValue D t h = oneStep D σ t (optimalValue D (t + 1)) h

/-- **Definition A6.3**. The strategy's own value solves the Bellman maximization. -/
def Unimprovable (D : DiscreteDecisionProblem H P) (σ : P) : Prop :=
  ∀ t h, D.value σ t h = ⨆ π, oneStep D π t (D.value σ (t + 1)) h

/-- **Proposition A6.4**. Everywhere-optimal strategies are conserving and unimprovable. -/
theorem optimal_conserving_unimprovable [Nonempty P] (D : DiscreteDecisionProblem H P)
    {σ : P} (hσ : EverywhereOptimal D σ) : Conserving D σ ∧ Unimprovable D σ := by
  have he : ∀ t, D.value σ t = optimalValue D t := fun t => funext (hσ t)
  constructor
  · intro t h
    rw [← hσ t h, D.tower, he]
    rfl
  · intro t h
    rw [he, he, bellman_nonnegative]

/-- Unimprovability is precisely the absence of a profitable one-period deviation. -/
theorem unimprovable_iff_oneStep (D : DiscreteDecisionProblem H P) (σ : P) :
    Unimprovable D σ ↔ ∀ π t h, oneStep D π t (D.value σ (t + 1)) h ≤ D.value σ t h := by
  constructor
  · intro h π t hst
    rw [h t hst]
    exact le_iSup (fun τ => oneStep D τ t (D.value σ (t + 1)) hst) π
  · intro h t hst
    apply le_antisymm
    · rw [D.tower σ t hst]
      exact le_iSup (fun τ => oneStep D τ t (D.value σ (t + 1)) hst) σ
    · exact iSup_le fun π => h π t hst

/-- Iterating the transition law for a finite number of rounds. -/
noncomputable def transitionIterate (D : DiscreteDecisionProblem H P) (σ : P) :
    ℕ → ℕ → (H → ℝ≥0∞) → H → ℝ≥0∞
  | 0, _, f => f
  | n + 1, t, f => oneStep D σ t (transitionIterate D σ n (t + 1) f)

/-- Finite transition iteration preserves inequalities. -/
theorem transitionIterate_mono (D : DiscreteDecisionProblem H P) (σ : P) (n t : ℕ)
    {f g : H → ℝ≥0∞} (h : f ≤ g) :
    transitionIterate D σ n t f ≤ transitionIterate D σ n t g := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact fun _ => discreteExpectation_mono _ (ih _)

/-- The tower law iterates for any finite horizon. -/
theorem value_transitionIterate (D : DiscreteDecisionProblem H P) (σ : P) (n t : ℕ) :
    D.value σ t = transitionIterate D σ n t (D.value σ (t + n)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      funext h
      rw [D.tower σ t h, ih (t + 1)]
      simp [transitionIterate, oneStep, Nat.add_comm, Nat.add_left_comm]

/-- Equation A6.3. Conserving preserves optimal value through every finite number of rounds. -/
theorem conserving_transitionIterate (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Conserving D σ) (n t : ℕ) :
    optimalValue D t = transitionIterate D σ n t (optimalValue D (t + n)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      funext h
      rw [hσ t h, ih (t + 1)]
      simp [transitionIterate, Nat.add_comm, Nat.add_left_comm]

/-- Equation A6.4. No finite block of deviations improves an unimprovable strategy. -/
theorem unimprovable_transitionIterate (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Unimprovable D σ) (π : P) (n t : ℕ) :
    transitionIterate D π n t (D.value σ (t + n)) ≤ D.value σ t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
      intro h
      have hnext : transitionIterate D π n (t + 1) (D.value σ (t + (n + 1))) ≤
          D.value σ (t + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t + 1)
      exact (discreteExpectation_mono _ hnext).trans
        ((unimprovable_iff_oneStep D σ).mp hσ π t h)

/-- **Proposition A6.5**, conserving direction with a common terminal payoff. -/
theorem conserving_optimal_finite (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Conserving D σ) (T : ℕ) (terminal : H → ℝ≥0∞)
    (hT : ∀ π, D.value π T = terminal) {t : ℕ} (ht : t ≤ T) :
    D.value σ t = optimalValue D t := by
  let : Nonempty P := ⟨σ⟩
  have hopt : optimalValue D T = terminal := by
    funext h
    simp [optimalValue, hT]
  rw [value_transitionIterate D σ (T - t) t,
    conserving_transitionIterate D hσ (T - t) t, Nat.add_sub_of_le ht, hT, hopt]

/-- **Proposition A6.5**, unimprovable direction with a common terminal payoff. -/
theorem unimprovable_optimal_finite (D : DiscreteDecisionProblem H P) {σ : P}
    (hσ : Unimprovable D σ) (T : ℕ) (terminal : H → ℝ≥0∞)
    (hT : ∀ π, D.value π T = terminal) {t : ℕ} (ht : t ≤ T) :
    D.value σ t = optimalValue D t := by
  funext h
  apply le_antisymm (value_le_optimal D σ t h)
  apply iSup_le
  intro π
  have he := unimprovable_transitionIterate D hσ π (T - t) t h
  rw [Nat.add_sub_of_le ht, hT σ] at he
  have hp := congrFun (value_transitionIterate D π (T - t) t) h
  rw [Nat.add_sub_of_le ht, hT π] at hp
  exact hp.trans_le he

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A concrete instance of the contingent-strategy interface

A decision maker chooses an outcome at time zero and then remains in the terminal
history. This verifies the probability, tower and pasting requirements directly.
It also connects the abstract Bellman supremum to ordinary maximization over outcomes.
-/

namespace Kreps.DynamicChoice

open scoped ENNReal

variable {H : Type*}

/-- Choose an outcome at date zero, then receive its fixed terminal utility forever. -/
noncomputable def onePeriodProblem (u : H → ℝ≥0∞) : DiscreteDecisionProblem H (H → H) := by
  classical
  exact {
    value := fun σ t h => if t = 0 then u (σ h) else u h
    transition := fun σ t h k => if k = (if t = 0 then σ h else h) then 1 else 0
    probability := by
      intro σ t h
      simp
    tower := by
      intro σ t h
      rw [discreteExpectation_point]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      split_ifs <;> rfl
    paste := by
      intro π t h c
      refine ⟨π, ?_⟩
      rw [discreteExpectation_point]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      split_ifs <;> rfl
  }

/-- The time-zero Bellman value is precisely the supremum of outcome utilities. -/
theorem onePeriod_initial_value (u : H → ℝ≥0∞) (h : H) :
    optimalValue (onePeriodProblem u) 0 h = ⨆ x, u x := by
  change (⨆ σ : H → H, u (σ h)) = ⨆ x, u x
  apply le_antisymm
  · exact iSup_le fun σ => le_iSup u (σ h)
  · exact iSup_le fun x => le_iSup_of_le (fun _ => x) le_rfl

/-- Every strategy has the same value after the initial decision. -/
theorem onePeriod_terminal_value (u : H → ℝ≥0∞) {t : ℕ} (ht : t ≠ 0) (h : H) :
    optimalValue (onePeriodProblem u) t h = u h := by
  let : Nonempty (H → H) := ⟨id⟩
  simp [optimalValue, onePeriodProblem, ht]

/-- An outcome maximizing utility induces an everywhere-optimal complete strategy. -/
theorem onePeriod_optimal (u : H → ℝ≥0∞) (x : H) (hx : ∀ y, u y ≤ u x) :
    EverywhereOptimal (onePeriodProblem u) (fun _ => x) := by
  intro t h
  by_cases ht : t = 0
  · subst t
    rw [onePeriod_initial_value]
    change u x = ⨆ y, u y
    exact le_antisymm (le_iSup u x) (iSup_le hx)
  · rw [onePeriod_terminal_value u ht]
    simp [onePeriodProblem, ht]

/-- The nontrivial two-outcome model realizes optimal, conserving and unimprovable behavior. -/
theorem binary_onePeriod_example :
    EverywhereOptimal (onePeriodProblem (fun b : Bool => if b then 1 else 0))
        (fun _ => true) ∧
      Conserving (onePeriodProblem (fun b : Bool => if b then 1 else 0)) (fun _ => true) ∧
      Unimprovable (onePeriodProblem (fun b : Bool => if b then 1 else 0)) (fun _ => true) := by
  have ho := onePeriod_optimal (fun b : Bool => if b then (1 : ℝ≥0∞) else 0) true
    (by intro b; cases b <;> simp)
  exact ⟨ho, optimal_conserving_unimprovable _ ho⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Positive rewards and infinite-horizon value iteration

Kreps I, Appendix 6, Propositions A6.11 and A6.12, pp. 519–521. On arbitrary
measurable path spaces, nonnegative rewards yield convergence of truncated strategy
values and optimal values. Infinite expectations are retained. The lower-bound result
for optimal truncated values needs only convergence for each fixed strategy.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω P : Type*}

/-- Sum of the first `n` nonnegative path rewards, with any discounting included in the rewards. -/
noncomputable def truncatedReward (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, r k ω

/-- The infinite-horizon path reward, including positive infinity. -/
noncomputable def totalReward (r : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := ∑' n, r n ω

variable [MeasurableSpace Ω]

/-- Expected truncated path reward under the strategy's induced probability law. -/
noncomputable def truncatedRewardValue (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, truncatedReward r n ω ∂μ

/-- Expected infinite-horizon reward, with no finiteness assumption. -/
noncomputable def totalRewardValue (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, totalReward r ω ∂μ

omit [MeasurableSpace Ω] in
/-- Extending the horizon weakly increases a nonnegative path reward. -/
theorem truncatedReward_monotone (r : ℕ → Ω → ℝ≥0∞) : Monotone (truncatedReward r) := by
  intro m n h ω
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

omit [MeasurableSpace Ω] in
/-- The infinite path reward is the supremum of its finite truncations. -/
theorem totalReward_eq_iSup (r : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    totalReward r ω = ⨆ n, truncatedReward r n ω := ENNReal.tsum_eq_iSup_nat

/-- Truncated rewards are measurable whenever the individual rewards are measurable. -/
theorem truncatedReward_measurable {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) (n : ℕ) : Measurable (truncatedReward r n) := by
  apply Finset.measurable_sum
  intro k hk
  exact hr k

/-- Truncated expected rewards increase with the horizon. -/
theorem truncatedRewardValue_monotone (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) :
    Monotone (truncatedRewardValue μ r) := by
  intro m n h
  exact lintegral_mono (truncatedReward_monotone r h)

/-- Monotone convergence identifies the expectation of the infinite reward. -/
theorem totalRewardValue_eq_iSup (μ : Measure Ω) {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) :
    totalRewardValue μ r = ⨆ n, truncatedRewardValue μ r n := by
  unfold totalRewardValue
  simp_rw [totalReward_eq_iSup]
  exact lintegral_iSup (truncatedReward_measurable hr) (truncatedReward_monotone r)

/-- **Proposition A6.11**, nonnegative-reward case on general measurable path spaces. -/
theorem positive_strategy_value_converges (μ : Measure Ω) {r : ℕ → Ω → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) :
    Tendsto (truncatedRewardValue μ r) atTop (𝓝 (totalRewardValue μ r)) := by
  rw [totalRewardValue_eq_iSup μ hr]
  exact tendsto_atTop_iSup (truncatedRewardValue_monotone μ r)

/-- **Proposition A6.12a** for nonnegative extended values, without monotonicity of truncations. -/
theorem optimal_value_le_liminf (v : P → ℕ → ℝ≥0∞) (V : P → ℝ≥0∞)
    (hv : ∀ σ, Tendsto (v σ) atTop (𝓝 (V σ))) :
    (⨆ σ, V σ) ≤ liminf (fun n => ⨆ σ, v σ n) atTop := by
  have he : (fun σ => liminf (v σ) atTop) = V := funext fun σ => (hv σ).liminf_eq
  rw [← he]
  exact iSup_liminf_le_liminf_iSup

/-- The infinite positive-reward optimum is the supremum of the finite-horizon optima. -/
theorem positive_optimal_value_eq_iSup (μ : P → Measure Ω) (r : P → ℕ → Ω → ℝ≥0∞)
    (hr : ∀ σ n, Measurable (r σ n)) :
    (⨆ σ, totalRewardValue (μ σ) (r σ)) =
      ⨆ n, ⨆ σ, truncatedRewardValue (μ σ) (r σ) n := by
  simp_rw [totalRewardValue_eq_iSup _ (hr _)]
  exact iSup_comm

/-- **Proposition A6.12b**, the positive-reward case, including infinite optimal values. -/
theorem positive_optimal_value_converges (μ : P → Measure Ω) (r : P → ℕ → Ω → ℝ≥0∞)
    (hr : ∀ σ n, Measurable (r σ n)) :
    Tendsto (fun n => ⨆ σ, truncatedRewardValue (μ σ) (r σ) n) atTop
      (𝓝 (⨆ σ, totalRewardValue (μ σ) (r σ))) := by
  rw [positive_optimal_value_eq_iSup μ r hr]
  apply tendsto_atTop_iSup
  intro m n h
  exact iSup_mono fun σ => truncatedRewardValue_monotone (μ σ) (r σ) h

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quasi-integrable extended expectation

Kreps I, Appendix 6, pp. 491–494 and Proposition A6.11, pp. 519–520. Expectations
of signed extended utility are differences of positive and negative Lebesgue integrals.
The decomposition theorem permits any nonnegative decomposition with at least one
finite expected component, rather than assuming absolute integrability.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended expectation by positive and negative parts; used under quasi-integrability. -/
noncomputable def extendedExpectation (μ : Measure Ω) (f : Ω → EReal) : EReal :=
  ((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal)

/-- At least one of the positive and negative expected parts is finite. -/
def QuasiIntegrable (μ : Measure Ω) (f : Ω → EReal) : Prop :=
  (∫⁻ ω, (f ω).toENNReal ∂μ) ≠ ∞ ∨ (∫⁻ ω, (-f ω).toENNReal ∂μ) ≠ ∞

/-- A finite nonnegative integral is almost surely finite. -/
theorem finite_component_ae {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, f ω ≠ ∞ ∨ g ω ≠ ∞ := by
  rcases hfin with hf' | hg'
  · exact (ae_lt_top hf hf').mono fun _ h => Or.inl h.ne
  · exact (ae_lt_top hg hg').mono fun _ h => Or.inr h.ne

/-- Negating a well-defined difference exchanges its two nonnegative components. -/
theorem ennreal_difference_neg {a b : ℝ≥0∞} (h : a ≠ ∞ ∨ b ≠ ∞) :
    -((a : EReal) - b) = (b : EReal) - a := by
  have htop : (a : EReal) ≠ ⊤ ∨ (b : EReal) ≠ ⊤ := by
    simpa only [ne_eq, EReal.coe_ennreal_eq_top_iff] using h
  rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) htop,
    sub_eq_add_neg, add_comm]

/-- A common finite nonnegative summand cancels from an extended-real difference. -/
theorem ennreal_difference_cancel (a b c : ℝ≥0∞) (hc : c ≠ ∞) :
    ((a + c : ℝ≥0∞) : EReal) - ((b + c : ℝ≥0∞) : EReal) =
      (a : EReal) - b := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    EReal.add_sub_add_comm (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (EReal.coe_ennreal_ne_bot _)),
    EReal.sub_self (by simpa only [ne_eq, EReal.coe_ennreal_eq_top_iff] using hc)
      (EReal.coe_ennreal_ne_bot _), add_zero]

/-- The extended expectation of a difference is the difference of the component integrals. -/
theorem extendedExpectation_difference {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    extendedExpectation μ (fun ω => (f ω : EReal) - g ω) =
      ((∫⁻ ω, f ω ∂μ) : EReal) - ((∫⁻ ω, g ω ∂μ) : EReal) := by
  have hmin : (∫⁻ ω, min (f ω) (g ω) ∂μ) ≠ ∞ := by
    rcases hfin with h | h
    · exact ne_top_of_le_ne_top h (lintegral_mono fun ω => min_le_left _ _)
    · exact ne_top_of_le_ne_top h (lintegral_mono fun ω => min_le_right _ _)
  have hfdecomp : (∫⁻ ω, f ω ∂μ) =
      (∫⁻ ω, f ω - g ω ∂μ) + (∫⁻ ω, min (f ω) (g ω) ∂μ) := by
    calc
      _ = ∫⁻ ω, (f ω - g ω) + min (f ω) (g ω) ∂μ :=
        lintegral_congr fun ω => tsub_add_min.symm
      _ = _ := lintegral_add_left (hf.sub hg) _
  have hgdecomp : (∫⁻ ω, g ω ∂μ) =
      (∫⁻ ω, g ω - f ω ∂μ) + (∫⁻ ω, min (f ω) (g ω) ∂μ) := by
    calc
      _ = ∫⁻ ω, (g ω - f ω) + min (f ω) (g ω) ∂μ :=
        lintegral_congr fun ω => by rw [min_comm, tsub_add_min]
      _ = _ := lintegral_add_left (hg.sub hf) _
  have hneg : (∫⁻ ω, (-((f ω : EReal) - g ω)).toENNReal ∂μ) =
      ∫⁻ ω, g ω - f ω ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [finite_component_ae hf hg hfin] with ω hω
    rw [ennreal_difference_neg hω, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
  unfold extendedExpectation
  simp_rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe]
  rw [hneg, hfdecomp, hgdecomp, ennreal_difference_cancel _ _ _ hmin]

/-- A nonnegative decomposition with one finite expected part is quasi-integrable. -/
theorem quasiIntegrable_difference {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞ ∨ (∫⁻ ω, g ω ∂μ) ≠ ∞) :
    QuasiIntegrable μ (fun ω => (f ω : EReal) - g ω) := by
  rcases hfin with hp | hn
  · left
    apply ne_top_of_le_ne_top hp
    apply lintegral_mono
    intro ω
    dsimp only
    rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
    exact tsub_le_self
  · right
    apply ne_top_of_le_ne_top hn
    apply lintegral_mono_ae
    filter_upwards [finite_component_ae hf hg (Or.inr hn)] with ω hω
    rw [ennreal_difference_neg hω, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
    exact tsub_le_self

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signed rewards and one-sided convergence

Kreps I, Proposition A6.11, pp. 519–520. Discount factors are absorbed into the real
per-period rewards. Neither histories nor individual rewards need be bounded or finite
in number. A finite expected positive or negative total is sufficient; the book's
one-sided uniform path bound implies this condition under every probability law.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-- Positive part of each possibly signed period reward. -/
noncomputable def positiveReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (r n ω)

/-- Magnitude of the negative part of each period reward. -/
noncomputable def negativeReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (-r n ω)

/-- The literal finite sum of real rewards, embedded in the extended real line. -/
noncomputable def signedTruncatedReward (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EReal :=
  (∑ k ∈ Finset.range n, r k ω : ℝ)

/-- Infinite additive utility, defined by its positive and negative reward totals. -/
noncomputable def signedTotalReward (r : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  (totalReward (positiveReward r) ω : EReal) - (totalReward (negativeReward r) ω : EReal)

/-- The positive and negative parts recover the original real reward. -/
theorem real_reward_decomposition (x : ℝ) :
    (ENNReal.ofReal x : EReal) - (ENNReal.ofReal (-x) : EReal) = (x : EReal) := by
  by_cases hx : 0 ≤ x
  · have hn : ENNReal.ofReal (-x) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hn, EReal.coe_ennreal_zero, sub_zero, EReal.coe_ennreal_ofReal,
      max_eq_left hx]
  · have hp : ENNReal.ofReal x = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hp, EReal.coe_ennreal_zero, zero_sub, EReal.coe_ennreal_ofReal,
      max_eq_left (by linarith : 0 ≤ -x), ← EReal.coe_neg, neg_neg]

/-- Finite signed sums equal the difference of the two cumulative reward parts. -/
theorem signedTruncatedReward_decomposition (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    signedTruncatedReward r n ω =
      (truncatedReward (positiveReward r) n ω : EReal) -
        (truncatedReward (negativeReward r) n ω : EReal) := by
  induction n with
  | zero => simp [signedTruncatedReward, truncatedReward]
  | succ n ih =>
    dsimp only [signedTruncatedReward, truncatedReward] at ih
    simp only [signedTruncatedReward, truncatedReward, Finset.sum_range_succ,
      EReal.coe_add, EReal.coe_ennreal_add]
    rw [EReal.add_sub_add_comm (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inr (EReal.coe_ennreal_ne_bot _))]
    rw [← ih]
    congr 1
    exact (real_reward_decomposition (r n ω)).symm

variable [MeasurableSpace Ω]

/-- The positive period reward is measurable. -/
theorem positiveReward_measurable {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (n : ℕ) :
    Measurable (positiveReward r n) := (hr n).ennreal_ofReal

/-- The negative period reward magnitude is measurable. -/
theorem negativeReward_measurable {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (n : ℕ) :
    Measurable (negativeReward r n) := (hr n).neg.ennreal_ofReal

omit [MeasurableSpace Ω] in
/-- A nonnegative truncated reward is bounded by the corresponding total reward. -/
theorem truncatedReward_le_total (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    truncatedReward r n ω ≤ totalReward r ω := by
  rw [totalReward_eq_iSup]
  exact le_iSup (fun k => truncatedReward r k ω) n

/-- The same bound holds for expected rewards. -/
theorem truncatedRewardValue_le_total (μ : Measure Ω) (r : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    truncatedRewardValue μ r n ≤ totalRewardValue μ r :=
  lintegral_mono (truncatedReward_le_total r n)

/-- A finite expected positive or negative cumulative reward makes truncations well-defined. -/
theorem signedTruncatedValue_decomposition {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) (n : ℕ) :
    extendedExpectation μ (signedTruncatedReward r n) =
      (truncatedRewardValue μ (positiveReward r) n : EReal) -
        (truncatedRewardValue μ (negativeReward r) n : EReal) := by
  have he : signedTruncatedReward r n = fun ω =>
      (truncatedReward (positiveReward r) n ω : EReal) -
        (truncatedReward (negativeReward r) n ω : EReal) :=
    funext (signedTruncatedReward_decomposition r n)
  rw [he]
  apply extendedExpectation_difference
    (truncatedReward_measurable (positiveReward_measurable hr) n)
    (truncatedReward_measurable (negativeReward_measurable hr) n)
  rcases hfin with hp | hn
  · exact Or.inl (ne_top_of_le_ne_top hp (truncatedRewardValue_le_total μ _ n))
  · exact Or.inr (ne_top_of_le_ne_top hn (truncatedRewardValue_le_total μ _ n))

/-- Expected infinite utility agrees with the difference of the expected cumulative parts. -/
theorem signedTotalValue_decomposition {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    extendedExpectation μ (signedTotalReward r) =
      (totalRewardValue μ (positiveReward r) : EReal) -
        (totalRewardValue μ (negativeReward r) : EReal) := by
  exact extendedExpectation_difference
    (.tsum (positiveReward_measurable hr))
    (.tsum (negativeReward_measurable hr)) hfin

/-- Signed strategy values converge whenever one cumulative expected part is finite. -/
theorem signed_strategy_value_converges {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  simp_rw [signedTruncatedValue_decomposition hr hfin]
  rw [signedTotalValue_decomposition hr hfin]
  have hp := continuous_coe_ennreal_ereal.tendsto
    (totalRewardValue μ (positiveReward r)) |>.comp
      (positive_strategy_value_converges μ (positiveReward_measurable hr))
  have hn := continuous_coe_ennreal_ereal.tendsto
    (totalRewardValue μ (negativeReward r)) |>.comp
      (positive_strategy_value_converges μ (negativeReward_measurable hr))
  have htop : (totalRewardValue μ (positiveReward r) : EReal) ≠ ⊤ ∨
      -(totalRewardValue μ (negativeReward r) : EReal) ≠ ⊥ := by
    simpa only [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] using hfin
  exact (EReal.continuousAt_add htop (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (by rw [nhds_prod_eq]; exact hp.prodMk hn.neg)

/-- The infinite additive utility is quasi-integrable under the one-sided expectation bound. -/
theorem signedTotalReward_quasiIntegrable {μ : Measure Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hfin : totalRewardValue μ (positiveReward r) ≠ ∞ ∨
      totalRewardValue μ (negativeReward r) ≠ ∞) :
    QuasiIntegrable μ (signedTotalReward r) :=
  quasiIntegrable_difference (.tsum (positiveReward_measurable hr))
    (.tsum (negativeReward_measurable hr)) hfin

omit [MeasurableSpace Ω] in
/-- The extended additive utility is the actual limit of finite real reward sums. -/
theorem signed_reward_path_converges (r : ℕ → Ω → ℝ) (ω : Ω)
    (hfin : totalReward (positiveReward r) ω ≠ ∞ ∨ totalReward (negativeReward r) ω ≠ ∞) :
    Tendsto (fun n => signedTruncatedReward r n ω) atTop (𝓝 (signedTotalReward r ω)) := by
  have hpos : Tendsto (fun n => truncatedReward (positiveReward r) n ω) atTop
      (𝓝 (totalReward (positiveReward r) ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone _ h ω)
  have hneg : Tendsto (fun n => truncatedReward (negativeReward r) n ω) atTop
      (𝓝 (totalReward (negativeReward r) ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone _ h ω)
  have hp := continuous_coe_ennreal_ereal.tendsto
    (totalReward (positiveReward r) ω) |>.comp hpos
  have hn := continuous_coe_ennreal_ereal.tendsto
    (totalReward (negativeReward r) ω) |>.comp hneg
  have htop : (totalReward (positiveReward r) ω : EReal) ≠ ⊤ ∨
      -(totalReward (negativeReward r) ω : EReal) ≠ ⊥ := by
    simpa only [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] using hfin
  simp_rw [signedTruncatedReward_decomposition]
  exact (EReal.continuousAt_add htop (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (by rw [nhds_prod_eq]; exact hp.prodMk hn.neg)

/-- A uniform finite bound on pathwise nonnegative totals bounds their expectation. -/
theorem totalRewardValue_finite_of_uniform_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → Ω → ℝ≥0∞) {C : ℝ≥0} (hC : ∀ ω, totalReward r ω ≤ C) :
    totalRewardValue μ r ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (C : ℝ≥0∞) ≠ ∞)
  calc
    totalRewardValue μ r ≤ ∫⁻ _ : Ω, (C : ℝ≥0∞) ∂μ := lintegral_mono hC
    _ = C := by simp

/-- **Proposition A6.11**, pp. 519–520: the source's one-sided uniform path bound suffices. -/
theorem proposition_A6_11 (μ : Measure Ω) [IsProbabilityMeasure μ] {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C)) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply signed_strategy_value_converges hr
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · exact Or.inl (totalRewardValue_finite_of_uniform_bound μ _ hC)
  · exact Or.inr (totalRewardValue_finite_of_uniform_bound μ _ hC)

/-- **Proposition A6.12(a)** with both infinite endpoints and arbitrary signed values. -/
theorem proposition_A6_12a {P : Type*} (v : P → ℕ → EReal) (V : P → EReal)
    (hv : ∀ σ, Tendsto (v σ) atTop (𝓝 (V σ))) :
    (⨆ σ, V σ) ≤ liminf (fun n => ⨆ σ, v σ n) atTop := by
  have he : (fun σ => liminf (v σ) atTop) = V := funext fun σ => (hv σ).liminf_eq
  rw [← he]
  exact iSup_liminf_le_liminf_iSup

omit [MeasurableSpace Ω] in
/-- Removing an initial segment can only reduce a nonnegative cumulative path reward. -/
theorem totalReward_shift_le (r : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) :
    totalReward (fun n => r (n + t)) ω ≤ totalReward r ω :=
  ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
    (fun n => r n ω)

/-- A6.11 applies at every starting date and under any chosen conditional probability law. -/
theorem signed_strategy_value_converges_from_date (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C)) (t : ℕ) :
    Tendsto (fun n => extendedExpectation μ
      (signedTruncatedReward (fun k => r (k + t)) n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward (fun k => r (k + t))))) := by
  apply proposition_A6_11 μ (fun n => hr (n + t))
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · exact Or.inl ⟨C, fun ω => (totalReward_shift_le (positiveReward r) t ω).trans (hC ω)⟩
  · exact Or.inr ⟨C, fun ω => (totalReward_shift_le (negativeReward r) t ω).trans (hC ω)⟩

omit [MeasurableSpace Ω] in
/-- Rescaling and shifting discounted rewards preserves a bound on either cumulative part. -/
theorem signed_parts_scaled_shift_bound (r : ℕ → Ω → ℝ) (t : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (ω : Ω) :
    totalReward (positiveReward (fun n ω => c * r (n + t) ω)) ω ≤
      ENNReal.ofReal c * totalReward (positiveReward r) ω ∧
    totalReward (negativeReward (fun n ω => c * r (n + t) ω)) ω ≤
      ENNReal.ofReal c * totalReward (negativeReward r) ω := by
  constructor
  · simp only [totalReward, positiveReward, ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (totalReward_shift_le (positiveReward r) t ω)
  · simp only [totalReward, negativeReward, ← mul_neg, ENNReal.ofReal_mul hc,
      ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (totalReward_shift_le (negativeReward r) t ω)

/-- Every date's relative discount normalization is permitted, with `c = δ⁻ᵗ` when `δ > 0`. -/
theorem signed_strategy_value_converges_scaled_from_date (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n))
    (hbound : (∃ C : ℝ≥0, ∀ ω, totalReward (positiveReward r) ω ≤ C) ∨
      (∃ C : ℝ≥0, ∀ ω, totalReward (negativeReward r) ω ≤ C))
    (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n => extendedExpectation μ
      (signedTruncatedReward (fun k ω => c * r (k + t) ω) n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward (fun k ω => c * r (k + t) ω)))) := by
  apply signed_strategy_value_converges (fun n => measurable_const.mul (hr (n + t)))
  rcases hbound with ⟨C, hC⟩ | ⟨C, hC⟩
  · left
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * (C : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal c * (C : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro ω
        exact (signed_parts_scaled_shift_bound r t hc ω).1.trans
          (mul_le_mul' le_rfl (hC ω))
      _ = _ := by simp
  · right
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal c * (C : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal c * (C : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro ω
        exact (signed_parts_scaled_shift_bound r t hc ω).2.trans
          (mul_le_mul' le_rfl (hC ω))
      _ = _ := by simp

/-- The source's nonnegative special case retains positive-infinite expected utility. -/
theorem nonnegative_signed_strategy_value_converges (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (hpos : ∀ n ω, 0 ≤ r n ω) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply proposition_A6_11 μ hr
  right
  refine ⟨0, fun ω => ?_⟩
  simp [totalReward, negativeReward, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hpos _ _))]

/-- The source's nonpositive special case retains negative-infinite expected utility. -/
theorem nonpositive_signed_strategy_value_converges (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ} (hr : ∀ n, Measurable (r n)) (hneg : ∀ n ω, r n ω ≤ 0) :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward r n)) atTop
      (𝓝 (extendedExpectation μ (signedTotalReward r))) := by
  apply proposition_A6_11 μ hr
  left
  refine ⟨0, fun ω => ?_⟩
  simp [totalReward, positiveReward, ENNReal.ofReal_eq_zero.mpr (hneg _ _)]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A mixed-sign witness with infinite loss

Supplementary nonvacuity check for Proposition A6.11. Receiving one unit initially
and losing one unit at every later date satisfies the positive-total bound, although
total utility and its expectation are negative infinity. This is a witness for the
general theorem's hypotheses, not a substitute for any literal Appendix 6 application.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-- A positive initial reward followed by an unending sequence of negative rewards. -/
def mixedInfiniteLoss (n : ℕ) (_ω : Ω) : ℝ := if n = 0 then 1 else -1

/-- The positive part is one at the first date and zero thereafter. -/
theorem mixedInfiniteLoss_positive (n : ℕ) (ω : Ω) :
    positiveReward mixedInfiniteLoss n ω = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0 <;> simp [positiveReward, mixedInfiniteLoss, hn]

/-- The negative part is zero initially and one thereafter. -/
theorem mixedInfiniteLoss_negative (n : ℕ) (ω : Ω) :
    negativeReward mixedInfiniteLoss n ω = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0 <;> simp [negativeReward, mixedInfiniteLoss, hn]

/-- The uniform positive-total bound is exactly one. -/
theorem mixedInfiniteLoss_positive_total (ω : Ω) :
    totalReward (positiveReward mixedInfiniteLoss) ω = 1 := by
  simp [totalReward, mixedInfiniteLoss_positive]

/-- The negative cumulative magnitude is infinite. -/
theorem mixedInfiniteLoss_negative_total (ω : Ω) :
    totalReward (negativeReward mixedInfiniteLoss) ω = ∞ := by
  unfold totalReward
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [mixedInfiniteLoss_negative, ↓reduceIte, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, zero_add]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Consequently the full path utility is negative infinity. -/
theorem mixedInfiniteLoss_total (ω : Ω) : signedTotalReward mixedInfiniteLoss ω = ⊥ := by
  simp [signedTotalReward, mixedInfiniteLoss_positive_total, mixedInfiniteLoss_negative_total]

variable [MeasurableSpace Ω]

/-- Every period reward in the witness is measurable under any measurable path structure. -/
theorem mixedInfiniteLoss_measurable (n : ℕ) : Measurable (mixedInfiniteLoss n : Ω → ℝ) :=
  measurable_const

/-- The canonical expected value retains the negative-infinite endpoint. -/
theorem mixedInfiniteLoss_expectation (μ : Measure Ω) [IsProbabilityMeasure μ] :
    extendedExpectation μ (signedTotalReward mixedInfiniteLoss) = ⊥ := by
  simp [extendedExpectation, mixedInfiniteLoss_total]

/-- A6.11 gives convergence in this mixed-sign example without absolute integrability. -/
theorem mixedInfiniteLoss_values_converge (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto (fun n => extendedExpectation μ (signedTruncatedReward mixedInfiniteLoss n)) atTop
      (𝓝 (⊥ : EReal)) := by
  rw [← mixedInfiniteLoss_expectation μ]
  apply proposition_A6_11 μ mixedInfiniteLoss_measurable
  exact Or.inl ⟨1, fun ω => by simp [mixedInfiniteLoss_positive_total]⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Upper and lower continuation envelopes

Kreps I, Definition A6.6 and Proposition A6.8(a), pp. 499–502. Envelopes range over
all complete histories sharing the currently observed partial history. Perfect recall
makes the upper envelopes decrease and the lower envelopes increase. Nonnegative
adapted rewards imply lower convergence, even when total utility is infinite.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped ENNReal Topology

variable {Ω H V : Type*} [CompleteLattice V]

/-- Later histories retain all information recorded earlier. -/
def HistoryRefines (history : ℕ → Ω → H) : Prop :=
  ∀ s t, s ≤ t → ∀ ω η, history t ω = history t η → history s ω = history s η

/-- Best utility still compatible with the observed partial history. -/
noncomputable def upperHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : V := ⨆ η, ⨆ (_ : history t η = history t ω), u η

/-- Worst utility still compatible with the observed partial history. -/
noncomputable def lowerHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : V := ⨅ η, ⨅ (_ : history t η = history t ω), u η

/-- Realized utility always lies below its upper continuation envelope. -/
theorem utility_le_upperHistoryEnvelope (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : u ω ≤ upperHistoryEnvelope history u t ω :=
  le_iSup_of_le ω (le_iSup_of_le rfl le_rfl)

/-- Realized utility always lies above its lower continuation envelope. -/
theorem lowerHistoryEnvelope_le_utility (history : ℕ → Ω → H) (u : Ω → V)
    (t : ℕ) (ω : Ω) : lowerHistoryEnvelope history u t ω ≤ u ω :=
  iInf_le_of_le ω (iInf_le_of_le rfl le_rfl)

/-- Information accumulation decreases the upper continuation envelope. -/
theorem upperHistoryEnvelope_antitone (history : ℕ → Ω → H) (hh : HistoryRefines history)
    (u : Ω → V) (ω : Ω) : Antitone (fun t => upperHistoryEnvelope history u t ω) := by
  intro s t hst
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  exact le_iSup_of_le η (le_iSup_of_le (hh s t hst η ω he) le_rfl)

/-- Information accumulation increases the lower continuation envelope. -/
theorem lowerHistoryEnvelope_monotone (history : ℕ → Ω → H) (hh : HistoryRefines history)
    (u : Ω → V) (ω : Ω) : Monotone (fun t => lowerHistoryEnvelope history u t ω) := by
  intro s t hst
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  exact iInf_le_of_le η (iInf_le_of_le (hh s t hst η ω he) le_rfl)

/-- A bound on all possible histories bounds every upper continuation envelope. -/
theorem upperHistoryEnvelope_le (history : ℕ → Ω → H) (u : Ω → V) {b : V}
    (hu : ∀ ω, u ω ≤ b) (t : ℕ) (ω : Ω) : upperHistoryEnvelope history u t ω ≤ b := by
  exact iSup_le fun η => iSup_le fun _ => hu η

/-- Reward at index `n` is known by every history strictly later than `n`. -/
def RewardAdapted (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ n t, n < t → ∀ ω η, history t ω = history t η → r n ω = r n η

/-- Every realized partial reward is a lower bound for all compatible complete histories. -/
theorem truncatedReward_le_lowerEnvelope (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞)
    (hr : RewardAdapted history r) (t : ℕ) (ω : Ω) :
    truncatedReward r t ω ≤ lowerHistoryEnvelope history (totalReward r) t ω := by
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  have hsum : truncatedReward r t ω = truncatedReward r t η := by
    apply Finset.sum_congr rfl
    intro n hn
    exact hr n t (Finset.mem_range.mp hn) ω η he.symm
  rw [hsum]
  exact ENNReal.sum_le_tsum (Finset.range t)

/-- **Proposition A6.8(a)**. Nonnegative adapted rewards have lower-convergent total utility. -/
theorem positive_rewards_lower_envelope (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ≥0∞)
    (hr : RewardAdapted history r) (ω : Ω) :
    (⨆ t, lowerHistoryEnvelope history (totalReward r) t ω) = totalReward r ω := by
  apply le_antisymm
  · exact iSup_le fun t => lowerHistoryEnvelope_le_utility history (totalReward r) t ω
  · rw [totalReward_eq_iSup]
    exact iSup_mono fun t => truncatedReward_le_lowerEnvelope history r hr t ω

/-- The envelope converges in the extended-real topology, including at positive infinity. -/
theorem positive_rewards_lower_convergence (history : ℕ → Ω → H)
    (hh : HistoryRefines history) (r : ℕ → Ω → ℝ≥0∞) (hr : RewardAdapted history r)
    (ω : Ω) : Tendsto (fun t => lowerHistoryEnvelope history (totalReward r) t ω) atTop
      (𝓝 (totalReward r ω)) := by
  rw [← positive_rewards_lower_envelope history r hr ω]
  exact tendsto_atTop_iSup (lowerHistoryEnvelope_monotone history hh (totalReward r) ω)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniformly bounded discounted rewards

Kreps I, Proposition A6.8(c), p. 502, and Proposition A6.12(b), pp. 520–521.
Uniform geometric tail estimates hold over arbitrary complete history spaces.
The discount factor may be zero; no finite-state or attainment hypothesis is used.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*}

/-- Real infinite-horizon discounted utility under uniform boundedness. -/
noncomputable def discountedTotal (δ : ℝ) (r : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' n, δ ^ n * r n ω

/-- Literal discounted utility accumulated before horizon `N`. -/
noncomputable def discountedTruncation (δ : ℝ) (r : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * r n ω

/-- Geometric summability dominates every path's bounded discounted reward series. -/
theorem discountedReward_summable {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Summable (fun n => δ ^ n * r n ω) := by
  apply ((summable_geometric_of_lt_one hδ hδ').mul_right M).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (hr n ω) (pow_nonneg hδ n)

/-- The absolute value of each full path utility is bounded by the geometric majorant. -/
theorem discountedTotal_norm_le {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    ‖discountedTotal δ r ω‖ ≤ M / (1 - δ) := by
  have hg := (summable_geometric_of_lt_one hδ hδ').mul_right M
  have hb : ∀ n, ‖δ ^ n * r n ω‖ ≤ δ ^ n * M := by
    intro n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hr n ω) (pow_nonneg hδ n)
  have hn : Summable (fun n => ‖δ ^ n * r n ω‖) :=
    hg.of_norm_bounded (fun n => by simpa only [norm_norm] using hb n)
  calc
    ‖discountedTotal δ r ω‖ ≤ ∑' n, ‖δ ^ n * r n ω‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, δ ^ n * M := hn.tsum_le_tsum hb hg
    _ = M / (1 - δ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hδ hδ']
      ring

/-- The infinite utility decomposes exactly into its initial segment and discounted tail. -/
theorem discountedTotal_split {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) (ω : Ω) :
    discountedTotal δ r ω = discountedTruncation δ r N ω +
      δ ^ N * discountedTotal δ (fun n => r (n + N)) ω := by
  have hs := discountedReward_summable hδ hδ' r hr ω
  rw [discountedTotal, ← hs.sum_add_tsum_nat_add N]
  congr 1
  simp only [pow_add, discountedTotal, ← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

/-- The uniform geometric tail bound, including the zero-discount endpoint. -/
theorem discounted_tail_bound {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) (ω : Ω) :
    ‖discountedTotal δ r ω - discountedTruncation δ r N ω‖ ≤
      δ ^ N * (M / (1 - δ)) := by
  rw [discountedTotal_split hδ hδ' r hr N ω, add_sub_cancel_left,
    norm_mul, norm_pow, Real.norm_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left
    (discountedTotal_norm_le hδ hδ' _ (fun n ω => hr (n + N) ω) ω) (pow_nonneg hδ N)

variable [MeasurableSpace Ω]

/-- Infinite discounted utility is measurable when all period rewards are measurable. -/
theorem discountedTotal_measurable (δ : ℝ) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) : Measurable (discountedTotal δ r) :=
  Measurable.tsum (fun n => measurable_const.mul (hr n))

/-- Finite discounted utility is measurable under the same primitive assumption. -/
theorem discountedTruncation_measurable (δ : ℝ) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (N : ℕ) : Measurable (discountedTruncation δ r N) :=
  Finset.measurable_sum _ (fun n _ => measurable_const.mul (hr n))

/-- Bounded discounted total utility is integrable under every probability law. -/
theorem discountedTotal_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) :
    Integrable (discountedTotal δ r) μ :=
  (integrable_const (M / (1 - δ))).mono' (discountedTotal_measurable δ hr).aestronglyMeasurable
    (ae_of_all _ (discountedTotal_norm_le hδ hδ' r hbound))

/-- Every finite discounted utility is integrable under the same uniform reward bound. -/
theorem discountedTruncation_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    Integrable (discountedTruncation δ r N) μ := by
  have htotal := discountedTotal_integrable μ hδ hδ' hr hbound
  have htail := discountedTotal_integrable μ hδ hδ'
    (fun n => hr (n + N)) (fun n ω => hbound (n + N) ω)
  have he : discountedTruncation δ r N = fun ω =>
      discountedTotal δ r ω - δ ^ N * discountedTotal δ (fun n => r (n + N)) ω := by
    funext ω
    rw [discountedTotal_split hδ hδ' r hbound N ω]
    ring
  rw [he]
  exact htotal.sub (htail.const_mul _)

/-- Taking expectations preserves the same uniform tail estimate. -/
theorem discounted_expectation_tail_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    ‖(∫ ω, discountedTotal δ r ω ∂μ) - (∫ ω, discountedTruncation δ r N ω ∂μ)‖ ≤
      δ ^ N * (M / (1 - δ)) := by
  rw [← integral_sub (discountedTotal_integrable μ hδ hδ' hr hbound)
    (discountedTruncation_integrable μ hδ hδ' hr hbound N)]
  simpa using norm_integral_le_of_norm_le_const
    (ae_of_all μ (discounted_tail_bound hδ hδ' r hbound N))

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniform approximation and optimal discounted values

Kreps I, Proposition A6.12(b), pp. 520–521. Uniform tail bounds pass through the
supremum over arbitrary strategy spaces. Suprema need not be attained, and each
strategy may induce a different probability law on a different realized path.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter Set
open scoped Topology

variable {P Ω : Type*}

/-- Uniform closeness transfers an upper bound between arbitrary real-valued families. -/
theorem boundedAbove_of_uniform_distance (f g : P → ℝ) (hf : BddAbove (range f))
    {ε : ℝ} (h : ∀ p, ‖f p - g p‖ ≤ ε) : BddAbove (range g) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C + ε, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp := hC (mem_range_self p)
  have he := (abs_sub_le_iff.mp (h p)).2
  linarith

/-- The supremum over an arbitrary nonempty index set preserves a uniform error bound. -/
theorem supremum_uniform_distance [Nonempty P] (f g : P → ℝ)
    (hf : BddAbove (range f)) {ε : ℝ} (h : ∀ p, ‖f p - g p‖ ≤ ε) :
    ‖sSup (range f) - sSup (range g)‖ ≤ ε := by
  have hg := boundedAbove_of_uniform_distance f g hf h
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty f)
    rintro _ ⟨p, rfl⟩
    have he := (abs_sub_le_iff.mp (h p)).1
    have hp := le_csSup hg (mem_range_self p)
    linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty g)
    rintro _ ⟨p, rfl⟩
    have he := (abs_sub_le_iff.mp (h p)).2
    have hp := le_csSup hf (mem_range_self p)
    linarith

/-- Pointwise optimization commutes with a uniformly vanishing real-valued approximation error. -/
theorem optimal_values_converge_of_uniform_error [Nonempty P]
    (V : P → ℝ) (v : ℕ → P → ℝ) (hV : BddAbove (range V))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n p, ‖V p - v n p‖ ≤ ε n) :
    Tendsto (fun n => sSup (range (v n))) atTop (𝓝 (sSup (range V))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hε
  simpa only [norm_sub_rev] using supremum_uniform_distance V (v n) hV (hbound n)

variable [MeasurableSpace Ω]

/-- The expected discounted infinite utility of each strategy. -/
noncomputable def discountedStrategyValue (μ : P → Measure Ω)
    (δ : ℝ) (r : P → ℕ → Ω → ℝ) (σ : P) : ℝ :=
  ∫ ω, discountedTotal δ (r σ) ω ∂μ σ

/-- The expected discounted utility of each strategy truncated at a common horizon. -/
noncomputable def discountedTruncatedStrategyValue (μ : P → Measure Ω)
    (δ : ℝ) (r : P → ℕ → Ω → ℝ) (N : ℕ) (σ : P) : ℝ :=
  ∫ ω, discountedTruncation δ (r σ) N ω ∂μ σ

/-- Bounded rewards give an upper bound independent of the strategy and its probability law. -/
theorem discountedStrategyValues_bddAbove (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) :
    BddAbove (range (discountedStrategyValue μ δ r)) := by
  refine ⟨M / (1 - δ), ?_⟩
  rintro _ ⟨σ, rfl⟩
  have hn : ‖discountedStrategyValue μ δ r σ‖ ≤ M / (1 - δ) := by
    simpa [discountedStrategyValue] using norm_integral_le_of_norm_le_const
      (ae_of_all (μ σ) (discountedTotal_norm_le hδ hδ' (r σ) (hbound σ)))
  exact (le_abs_self _).trans hn

/-- The sharp geometric error bound also holds between the two optimal values. -/
theorem discounted_optimal_value_error [Nonempty P] (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hr : ∀ σ n, Measurable (r σ n))
    (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) (N : ℕ) :
    ‖sSup (range (discountedStrategyValue μ δ r)) -
      sSup (range (discountedTruncatedStrategyValue μ δ r N))‖ ≤ δ ^ N * (M / (1 - δ)) := by
  apply supremum_uniform_distance _ _ (discountedStrategyValues_bddAbove μ hδ hδ' r hbound)
  intro σ
  exact discounted_expectation_tail_bound (μ σ) hδ hδ' (hr σ) (hbound σ) N

/-- **Proposition A6.12(b)**, the bounded-discounted case on arbitrary strategy/path spaces. -/
theorem proposition_A6_12b_discounted [Nonempty P] (μ : P → Measure Ω)
    [∀ σ, IsProbabilityMeasure (μ σ)] {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : P → ℕ → Ω → ℝ) (hr : ∀ σ n, Measurable (r σ n))
    (hbound : ∀ σ n ω, ‖r σ n ω‖ ≤ M) :
    Tendsto (fun N => sSup (range (discountedTruncatedStrategyValue μ δ r N))) atTop
      (𝓝 (sSup (range (discountedStrategyValue μ δ r)))) := by
  apply optimal_values_converge_of_uniform_error _ _
    (discountedStrategyValues_bddAbove μ hδ hδ' r hbound)
    (fun N => δ ^ N * (M / (1 - δ)))
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const (M / (1 - δ))
  · intro N σ
    exact discounted_expectation_tail_bound (μ σ) hδ hδ' (hr σ) (hbound σ) N

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consistency of bounded and extended signed utility

Kreps I, Appendix 6, pp. 502–503 and 519–521. Bounded discounted utility is absolutely
summable and integrable. Its real value and expectation agree with the general signed
extended-real definitions used for one-sided convergence.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended expectation agrees with the Bochner integral whenever the latter is integrable. -/
theorem extendedExpectation_coe_integral {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    extendedExpectation μ (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  have hp : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ∞ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable hf.pos_part.aestronglyMeasurable
      (ae_of_all μ (fun ω => le_max_right (f ω) 0))).mpr hf.pos_part
    simpa using h
  have hn : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≠ ∞ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable hf.neg_part.aestronglyMeasurable
      (ae_of_all μ (fun ω => le_max_right (-f ω) 0))).mpr hf.neg_part
    simpa using h
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]
  simp [extendedExpectation, ← EReal.coe_neg]

omit [MeasurableSpace Ω] in
/-- Absolute summability identifies general signed path utility with the real series sum. -/
theorem signedTotalReward_eq_coe_tsum (r : ℕ → Ω → ℝ) (ω : Ω)
    (hs : Summable (fun n => r n ω)) :
    signedTotalReward r ω = ((∑' n, r n ω : ℝ) : EReal) := by
  have hfin : totalReward (positiveReward r) ω ≠ ∞ := hs.tsum_ofReal_ne_top
  have he := signed_reward_path_converges r ω (Or.inl hfin)
  have hr := continuous_coe_real_ereal.tendsto (∑' n, r n ω) |>.comp hs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique he hr

omit [MeasurableSpace Ω] in
/-- Uniform boundedness makes the extended and real discounted path utilities identical. -/
theorem signedDiscountedTotal_eq_real {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    signedTotalReward (fun n ω => δ ^ n * r n ω) ω = (discountedTotal δ r ω : EReal) :=
  signedTotalReward_eq_coe_tsum _ ω (discountedReward_summable hδ hδ' r hr ω)

/-- Infinite expected discounted values use the same semantics in the real and extended theories. -/
theorem signedDiscountedExpectation_eq_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) :
    extendedExpectation μ (signedTotalReward (fun n ω => δ ^ n * r n ω)) =
      ((∫ ω, discountedTotal δ r ω ∂μ : ℝ) : EReal) := by
  have he : signedTotalReward (fun n ω => δ ^ n * r n ω) =
      fun ω => (discountedTotal δ r ω : EReal) :=
    funext (signedDiscountedTotal_eq_real hδ hδ' r hbound)
  rw [he]
  exact extendedExpectation_coe_integral (discountedTotal_integrable μ hδ hδ' hr hbound)

/-- Finite expected discounted values also agree exactly with their extended counterparts. -/
theorem signedDiscountedTruncationExpectation_eq_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, Measurable (r n)) (hbound : ∀ n ω, ‖r n ω‖ ≤ M) (N : ℕ) :
    extendedExpectation μ (signedTruncatedReward (fun n ω => δ ^ n * r n ω) N) =
      ((∫ ω, discountedTruncation δ r N ω ∂μ : ℝ) : EReal) :=
  extendedExpectation_coe_integral (discountedTruncation_integrable μ hδ hδ' hr hbound N)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Upper and lower convergence for bounded discounted utility

Kreps I, Proposition A6.8(c), p. 502. Compatible histories have the same realized
initial rewards. Their remaining utilities differ by at most twice the geometric
tail bound. This proves upper and lower convergence on arbitrary history spaces.
The associated strategy-optimality implications also require Proposition A6.7.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology

variable {Ω H : Type*}

/-- Every signed reward is determined by the history after that reward is received. -/
def SignedRewardAdapted (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ) : Prop :=
  ∀ n t, n < t → ∀ ω η, history t ω = history t η → r n ω = r n η

/-- Compatible histories have exactly the same accumulated discounted rewards. -/
theorem discountedTruncation_eq_of_history (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (hr : SignedRewardAdapted history r) (δ : ℝ) {t : ℕ} {ω η : Ω}
    (he : history t ω = history t η) :
    discountedTruncation δ r t ω = discountedTruncation δ r t η := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [hr n t (Finset.mem_range.mp hn) ω η he]

/-- Compatible full histories differ only through two uniformly small continuation tails. -/
theorem discounted_compatible_history_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) {t : ℕ} {ω η : Ω}
    (he : history t ω = history t η) :
    ‖discountedTotal δ r η - discountedTotal δ r ω‖ ≤ 2 * δ ^ t * (M / (1 - δ)) := by
  have hω := discounted_tail_bound hδ hδ' r hb t ω
  have hη := discounted_tail_bound hδ hδ' r hb t η
  have hs := discountedTruncation_eq_of_history history r ha δ he
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (discountedTotal δ r η) (discountedTruncation δ r t ω)
    (discountedTotal δ r ω)
  rw [norm_sub_rev (discountedTruncation δ r t ω) (discountedTotal δ r ω)] at ht
  rw [← hs] at hη
  linarith

/-- The source's upper-envelope error bound, with extended suprema over all continuations. -/
theorem discounted_upper_envelope_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (t : ℕ) (ω : Ω) :
    upperHistoryEnvelope history (fun η => (discountedTotal δ r η : EReal)) t ω ≤
      ((discountedTotal δ r ω + 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal) := by
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  apply EReal.coe_le_coe
  have h := discounted_compatible_history_bound history r ha hδ hδ' hb he.symm
  have hp := (abs_le.mp h).2
  linarith

/-- The matching lower-envelope bound uses the same constant and retains all histories. -/
theorem discounted_lower_envelope_bound (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (t : ℕ) (ω : Ω) :
    ((discountedTotal δ r ω - 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal) ≤
      lowerHistoryEnvelope history (fun η => (discountedTotal δ r η : EReal)) t ω := by
  apply le_iInf
  intro η
  apply le_iInf
  intro he
  apply EReal.coe_le_coe
  have h := discounted_compatible_history_bound history r ha hδ hδ' hb he.symm
  have hp := (abs_le.mp h).1
  linarith

/-- **Proposition A6.8(c)**: the upper envelope converges to bounded discounted utility. -/
theorem discounted_upper_envelope_converges (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Tendsto (fun t => upperHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
  have he : Tendsto (fun t => 2 * δ ^ t * (M / (1 - δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').const_mul 2).mul_const
      (M / (1 - δ))
  have hu : Tendsto (fun t =>
      ((discountedTotal δ r ω + 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal)) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
    simpa only [Function.comp_def, add_zero] using
      continuous_coe_real_ereal.tendsto (discountedTotal δ r ω + 0) |>.comp
      (he.const_add (discountedTotal δ r ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun t => utility_le_upperHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω)
    (discounted_upper_envelope_bound history r ha hδ hδ' hb · ω)

/-- **Proposition A6.8(c)**: the lower envelope also converges to the same utility. -/
theorem discounted_lower_envelope_converges (history : ℕ → Ω → H) (r : ℕ → Ω → ℝ)
    (ha : SignedRewardAdapted history r) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : ∀ n ω, ‖r n ω‖ ≤ M) (ω : Ω) :
    Tendsto (fun t => lowerHistoryEnvelope history
      (fun η => (discountedTotal δ r η : EReal)) t ω) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
  have he : Tendsto (fun t => 2 * δ ^ t * (M / (1 - δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').const_mul 2).mul_const
      (M / (1 - δ))
  have hl : Tendsto (fun t =>
      ((discountedTotal δ r ω - 2 * δ ^ t * (M / (1 - δ)) : ℝ) : EReal)) atTop
      (𝓝 (discountedTotal δ r ω : EReal)) := by
    simpa only [Function.comp_def, sub_zero] using
      continuous_coe_real_ereal.tendsto (discountedTotal δ r ω - 0) |>.comp
      (he.const_sub (discountedTotal δ r ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (discounted_lower_envelope_bound history r ha hδ hδ' hb · ω)
    (fun t => lowerHistoryEnvelope_le_utility history
      (fun η => (discountedTotal δ r η : EReal)) t ω)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Delayed loss and failure of optimal-value iteration

Kreps I, Appendix 6, p. 520. Choosing a positive countdown length delays an unavoidable
loss of one. Every fixed strategy's finite-horizon value converges to minus one, but
each finite-horizon optimum is zero. The initial action `n` encodes countdown `n + 1`.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology

/-- No payment occurs except the loss when the countdown reaches zero. -/
def delayedLossReward (n t : ℕ) : ℝ := if t = n + 1 then -1 else 0

/-- Total reward up to the exclusive time bound `T`. -/
def delayedLossTruncation (n T : ℕ) : ℝ := ∑ t ∈ Finset.range T, delayedLossReward n t

/-- The infinite undiscounted value of a fixed countdown. -/
noncomputable def delayedLossTotal (n : ℕ) : ℝ := ∑' t, delayedLossReward n t

/-- The truncated value is minus one exactly when the loss falls inside the horizon. -/
theorem delayedLossTruncation_eq (n T : ℕ) :
    delayedLossTruncation n T = if n + 1 < T then -1 else 0 := by
  simp [delayedLossTruncation, delayedLossReward, Finset.mem_range]

/-- Every fixed countdown gives the undiscounted infinite-horizon payoff minus one. -/
theorem delayedLossTotal_eq (n : ℕ) : delayedLossTotal n = -1 := by
  simp [delayedLossTotal, delayedLossReward]

/-- Every fixed strategy's truncated payoff converges to its infinite-horizon payoff. -/
theorem delayedLoss_strategy_converges (n : ℕ) :
    Tendsto (delayedLossTruncation n) atTop (𝓝 (delayedLossTotal n)) := by
  rw [delayedLossTotal_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n + 2)] with T hT
  simp [delayedLossTruncation_eq, show n + 1 < T by omega]

/-- A sufficiently long countdown places the loss after any specified finite horizon. -/
theorem delayedLoss_avoids_finite_horizon (T : ℕ) : delayedLossTruncation T T = 0 := by
  simp [delayedLossTruncation_eq]

/-- Every finite-horizon optimum is exactly zero and is attained. -/
theorem delayedLoss_finite_optimum (T : ℕ) :
    IsGreatest (Set.range (fun n => delayedLossTruncation n T)) 0 := by
  refine ⟨⟨T, delayedLoss_avoids_finite_horizon T⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [delayedLossTruncation_eq]
  split_ifs <;> norm_num

/-- The infinite-horizon optimum is minus one, also attained by every strategy. -/
theorem delayedLoss_infinite_optimum : IsGreatest (Set.range delayedLossTotal) (-1) := by
  refine ⟨⟨0, delayedLossTotal_eq 0⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [delayedLossTotal_eq]

/-- The suprema of the finite-horizon problems converge to zero. -/
theorem delayedLoss_optima_converge_zero :
    Tendsto (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) atTop (𝓝 0) := by
  have he : (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) =
      (fun _ : ℕ => (0 : ℝ)) := funext fun T => (delayedLoss_finite_optimum T).csSup_eq
  rw [he]
  exact tendsto_const_nhds

/-- The limiting finite-horizon optimum differs from the true infinite-horizon optimum. -/
theorem delayedLoss_value_iteration_fails :
    ¬ Tendsto (fun T => sSup (Set.range (fun n => delayedLossTruncation n T))) atTop
      (𝓝 (sSup (Set.range delayedLossTotal))) := by
  intro h
  have he := tendsto_nhds_unique delayedLoss_optima_converge_zero h
  rw [delayedLoss_infinite_optimum.csSup_eq] at he
  norm_num at he

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One-sided convergence of signed extended expectations

Kreps I, Proposition A6.7, pp. 500–502. Monotone convergence remains valid when
utility is bounded on only one side. The other side can have infinite expectation.
Shifting by a finite constant reduces the argument to nonnegative integration.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite lower bound permits nonnegative integration after translation. -/
theorem extendedExpectation_lower_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    extendedExpectation μ f =
      ((∫⁻ ω, (f ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal) - (K : ℝ) := by
  have hn : ∀ ω, 0 ≤ f ω + ((K : ℝ) : EReal) := by
    intro ω
    have h := add_le_add (hb ω) (le_refl ((K : ℝ) : EReal))
    simpa only [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero] using h
  have he : f = fun ω =>
      ((f ω + ((K : ℝ) : EReal)).toENNReal : EReal) - ((K : ℝ≥0∞) : EReal) := by
    funext ω
    rw [EReal.coe_toENNReal (hn ω)]
    exact EReal.add_sub_cancel_right.symm
  calc
    _ = extendedExpectation μ (fun ω =>
        ((f ω + ((K : ℝ) : EReal)).toENNReal : EReal) - ((K : ℝ≥0∞) : EReal)) :=
      congrArg (extendedExpectation μ) he
    _ = _ := by
      rw [extendedExpectation_difference (f := fun ω =>
        (f ω + ((K : ℝ) : EReal)).toENNReal) (g := fun _ => (K : ℝ≥0∞))
        (EReal.continuous_toENNReal.measurable.comp (hf.add measurable_const))
        measurable_const (Or.inr (by simp))]
      simp only [lintegral_const, measure_univ, mul_one]
      congr 1

/-- Increasing utility with a common finite lower bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_monotone (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, -((K : ℝ) : EReal) ≤ f n ω)
    (hbu : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (hm : ∀ ω, Monotone (fun n => f n ω))
    (ht : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hshift (ω : Ω) :
      Tendsto (fun n => f n ω + ((K : ℝ) : EReal)) atTop
        (𝓝 (u ω + ((K : ℝ) : EReal))) := by
    exact (EReal.continuousAt_add (p := (u ω, ((K : ℝ) : EReal))) (Or.inr (by simp))
      (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]; exact (ht ω).prodMk tendsto_const_nhds)
  have hi := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (EReal.continuous_toENNReal.measurable.comp
      ((hf n).add measurable_const)).aemeasurable)
    (Eventually.of_forall (fun ω i j hij =>
      EReal.toENNReal_le_toENNReal (add_le_add (hm ω hij) le_rfl)))
    (Eventually.of_forall (fun ω =>
      EReal.continuous_toENNReal.tendsto _ |>.comp (hshift ω))) (μ := μ)
  simp_rw [extendedExpectation_lower_shift μ (hf _) K (hb _)]
  rw [extendedExpectation_lower_shift μ hu K hbu]
  exact (EReal.continuousAt_add (p :=
    (((∫⁻ ω, (u ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal), -((K : ℝ) : EReal)))
    (Or.inr (by simp))
    (Or.inr (by simp))).tendsto.comp
      (by rw [nhds_prod_eq]
          exact (continuous_coe_ennreal_ereal.tendsto _ |>.comp hi).prodMk
            tendsto_const_nhds)

/-- A uniform finite lower bound guarantees quasi-integrability. -/
theorem quasiIntegrable_of_lower_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (K : ℝ≥0) (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    QuasiIntegrable μ f := by
  right
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (K : ℝ≥0∞) ≠ ∞)
  calc
    _ ≤ ∫⁻ _ : Ω, (K : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      have h := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hb ω))
      simpa only [neg_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal] using h
    _ = _ := by simp

/-- Negation commutes with every well-defined signed extended expectation. -/
theorem extendedExpectation_neg (μ : Measure Ω) {f : Ω → EReal}
    (hf : QuasiIntegrable μ f) :
    extendedExpectation μ (fun ω => -f ω) = -extendedExpectation μ f := by
  unfold extendedExpectation
  simp only [neg_neg]
  exact (ennreal_difference_neg hf).symm

/-- A uniform finite upper bound guarantees quasi-integrability. -/
theorem quasiIntegrable_of_upper_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (K : ℝ≥0) (hb : ∀ ω, f ω ≤ ((K : ℝ) : EReal)) :
    QuasiIntegrable μ f := by
  left
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (K : ℝ≥0∞) ≠ ∞)
  calc
    _ ≤ ∫⁻ _ : Ω, (K : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      have h := EReal.toENNReal_le_toENNReal (hb ω)
      simpa only [EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal] using h
    _ = _ := by simp

/-- Order of payoffs passes to their signed extended expectations. -/
theorem extendedExpectation_mono (μ : Measure Ω) {f g : Ω → EReal}
    (h : ∀ ω, f ω ≤ g ω) : extendedExpectation μ f ≤ extendedExpectation μ g := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (h ω))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal
        (EReal.neg_le_neg_iff.mpr (h ω)))

/-- The extended expectation of a finite constant equals that constant. -/
theorem extendedExpectation_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    extendedExpectation μ (fun _ => (c : EReal)) = c := by
  simp only [extendedExpectation, lintegral_const, measure_univ, mul_one,
    EReal.real_coe_toENNReal, ← EReal.coe_neg, EReal.coe_ennreal_ofReal]
  rw [← EReal.coe_sub]
  congr 1
  rcases le_total 0 c with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Almost-sure payoff order suffices for comparison of extended expectations. -/
theorem extendedExpectation_mono_ae (μ : Measure Ω) {f g : Ω → EReal}
    (h : ∀ᵐ ω ∂μ, f ω ≤ g ω) : extendedExpectation μ f ≤ extendedExpectation μ g := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hw => EReal.toENNReal_le_toENNReal hw))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hw =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hw)))

/-- Almost-surely equal utility has the same extended expectation. -/
theorem extendedExpectation_congr_ae (μ : Measure Ω) {f g : Ω → EReal}
    (h : f =ᵐ[μ] g) : extendedExpectation μ f = extendedExpectation μ g :=
  le_antisymm (extendedExpectation_mono_ae μ (h.mono fun _ hw => hw.le))
    (extendedExpectation_mono_ae μ (h.mono fun _ hw => hw.ge))

/-- Probability expectations preserve constants, including both infinite endpoints. -/
theorem extendedExpectation_const_ereal (μ : Measure Ω) [IsProbabilityMeasure μ] (c : EReal) :
    extendedExpectation μ (fun _ => c) = c := by
  induction c using EReal.rec with
  | bot => simp [extendedExpectation]
  | coe r => exact extendedExpectation_const μ r
  | top => simp [extendedExpectation]

/-- Decreasing utility with a common finite upper bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_antitone (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, f n ω ≤ ((K : ℝ) : EReal))
    (hbu : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (hm : ∀ ω, Antitone (fun n => f n ω))
    (ht : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hl n ω := EReal.neg_le_neg_iff.mpr (hb n ω)
  have hlu ω := EReal.neg_le_neg_iff.mpr (hbu ω)
  have hc := extendedExpectation_tendsto_monotone μ (fun n => (hf n).neg) hu.neg K
    hl hlu (fun ω i j hij => EReal.neg_le_neg_iff.mpr (hm ω hij)) (fun ω => (ht ω).neg)
  have he n : extendedExpectation μ (f n) =
      -extendedExpectation μ (fun ω => -f n ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K (hl n))
    simpa only [neg_neg] using h
  have heu : extendedExpectation μ u = -extendedExpectation μ (fun ω => -u ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K hlu)
    simpa only [neg_neg] using h
  simp_rw [he]
  rw [heu]
  exact hc.neg

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Upper convergence of negative rewards

Kreps I, Proposition A6.8(b), p. 502. Nonpositive rewards are negatives of
nonnegative costs. Already incurred costs bound every compatible continuation,
including paths with infinite total cost and utility equal to minus infinity.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped ENNReal Topology

variable {Ω H : Type*}

/-- Incurred costs give an upper bound on the utility of every compatible continuation. -/
theorem negative_rewards_upper_envelope_bound (history : ℕ → Ω → H)
    (c : ℕ → Ω → ℝ≥0∞) (hc : RewardAdapted history c) (t : ℕ) (ω : Ω) :
    upperHistoryEnvelope history (fun η => -(totalReward c η : EReal)) t ω ≤
      -(truncatedReward c t ω : EReal) := by
  apply iSup_le
  intro η
  apply iSup_le
  intro he
  apply EReal.neg_le_neg_iff.mpr
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  have ht := truncatedReward_le_lowerEnvelope history c hc t ω
  exact ht.trans (iInf_le_of_le η (iInf_le_of_le he le_rfl))

/-- **Proposition A6.8(b)**: nonpositive adapted rewards have upper-convergent utility. -/
theorem negative_rewards_upper_convergence (history : ℕ → Ω → H)
    (c : ℕ → Ω → ℝ≥0∞) (hc : RewardAdapted history c) (ω : Ω) :
    Tendsto (fun t => upperHistoryEnvelope history
      (fun η => -(totalReward c η : EReal)) t ω) atTop
        (𝓝 (-(totalReward c ω : EReal))) := by
  have ht : Tendsto (fun t => truncatedReward c t ω) atTop (𝓝 (totalReward c ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone c h ω)
  have hn := (continuous_coe_ennreal_ereal.tendsto _ |>.comp ht).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun t => utility_le_upperHistoryEnvelope history
      (fun η => -(totalReward c η : EReal)) t ω)
    (fun t => negative_rewards_upper_envelope_bound history c hc t ω)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional probability laws on infinite histories

Kreps I, Appendix 6, pp. 492–494. Measurable history-dependent probability kernels
generate unique consistent probability laws on infinite histories. We use Mathlib's
Ionescu–Tulcea construction on arbitrary measurable coordinate spaces. This construction
does not assume finite or countable state spaces. Strategy selection and pasting remain
separate requirements: measurability of a given kernel is not a selection theorem.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- A finite lower bound permits the signed tower law, even at positive infinity. -/
theorem extendedExpectation_comp_lower (κ : Kernel A B) (η : Kernel B C)
    [IsMarkovKernel κ] [IsMarkovKernel η] (a : A) {u : C → EReal}
    (hu : Measurable u) (K : NNReal) (hb : ∀ c, -((K : ℝ) : EReal) ≤ u c) :
    extendedExpectation ((η ∘ₖ κ) a) u =
      extendedExpectation (κ a) (fun b => extendedExpectation (η b) u) := by
  have hg : Measurable (fun c => (u c + ((K : ℝ) : EReal)).toENNReal) :=
    EReal.continuous_toENNReal.measurable.comp (hu.add measurable_const)
  have he b := extendedExpectation_lower_shift (η b) hu K hb
  have hm : Measurable (fun b => extendedExpectation (η b) u) := by
    simp_rw [he]
    exact (continuous_coe_ennreal_ereal.measurable.comp hg.lintegral_kernel).sub measurable_const
  have hl b : -((K : ℝ) : EReal) ≤ extendedExpectation (η b) u := by
    have h := extendedExpectation_mono (η b) hb
    simpa only [← EReal.coe_neg, extendedExpectation_const] using h
  rw [extendedExpectation_lower_shift ((η ∘ₖ κ) a) hu K hb,
    extendedExpectation_lower_shift (κ a) hm K hl, Kernel.lintegral_comp η κ a hg]
  simp_rw [he, EReal.sub_add_cancel, EReal.toENNReal_coe]

/-- A finite upper bound permits the signed tower law, even at negative infinity. -/
theorem extendedExpectation_comp_upper (κ : Kernel A B) (η : Kernel B C)
    [IsMarkovKernel κ] [IsMarkovKernel η] (a : A) {u : C → EReal}
    (hu : Measurable u) (K : NNReal) (hb : ∀ c, u c ≤ ((K : ℝ) : EReal)) :
    extendedExpectation ((η ∘ₖ κ) a) u =
      extendedExpectation (κ a) (fun b => extendedExpectation (η b) u) := by
  have hl c := EReal.neg_le_neg_iff.mpr (hb c)
  have hi := extendedExpectation_comp_lower κ η a hu.neg K hl
  have hv b : extendedExpectation (η b) u ≤ ((K : ℝ) : EReal) := by
    have h := extendedExpectation_mono (η b) hb
    simpa only [extendedExpectation_const] using h
  calc
    _ = -extendedExpectation ((η ∘ₖ κ) a) (fun c => -u c) := by
      rw [extendedExpectation_neg _ (quasiIntegrable_of_upper_bound _ K hb), neg_neg]
    _ = -extendedExpectation (κ a) (fun b => extendedExpectation (η b) (fun c => -u c)) :=
      congrArg Neg.neg hi
    _ = _ := by
      simp_rw [extendedExpectation_neg _ (quasiIntegrable_of_upper_bound _ K hb)]
      rw [extendedExpectation_neg _ (quasiIntegrable_of_upper_bound _ K hv), neg_neg]

/-- A partial history records every coordinate up to and including the present date. -/
abbrev PartialHistory (X : ℕ → Type*) (t : ℕ) := (i : Iic t) → X i

/-- A measurable strategy induces a probability kernel for the next observed coordinate. -/
abbrev HistoryTransition (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)] :=
  (t : ℕ) → Kernel (PartialHistory X t) (X (t + 1))

/-- The probability law of the whole infinite history conditional on a partial history. -/
noncomputable def conditionalPathLaw (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ) : Kernel (PartialHistory X t) (∀ n, X n) :=
  Kernel.traj κ t

/-- Every constructed conditional path law is a probability kernel. -/
theorem conditionalPathLaw_isMarkov (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ) : IsMarkovKernel (conditionalPathLaw κ t) :=
  inferInstanceAs (IsMarkovKernel (Kernel.traj κ t))

attribute [instance] conditionalPathLaw_isMarkov

/-- Every finite-dimensional marginal is the law generated by finitely many transitions. -/
theorem conditionalPathLaw_marginal (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] (t s : ℕ) :
    (conditionalPathLaw κ t).map (frestrictLe s) = Kernel.partialTraj κ t s :=
  Kernel.traj_map_frestrictLe t s

/-- Conditioning keeps all coordinates of the observed history fixed. -/
theorem conditionalPathLaw_past (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] {s t : ℕ} (hst : s ≤ t) :
    (conditionalPathLaw κ t).map (frestrictLe s) =
      Kernel.deterministic (frestrictLe₂ hst) (measurable_frestrictLe₂ _) :=
  Kernel.traj_map_frestrictLe_of_le hst

/-- The first unobserved coordinate has exactly the prescribed transition distribution. -/
theorem conditionalPathLaw_next (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ) :
    (conditionalPathLaw κ t).map (fun ω => ω (t + 1)) = κ t :=
  Kernel.map_traj_succ_self

/-- Consistency of all finite marginals determines the conditional infinite-history law. -/
theorem conditionalPathLaw_unique (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ)
    (η : Kernel (PartialHistory X t) (∀ n, X n))
    (hη : ∀ s, η.map (frestrictLe s) = Kernel.partialTraj κ t s) :
    η = conditionalPathLaw κ t := Kernel.eq_traj κ η hη

/-- Evolving to an intermediate history and then continuing gives the original path law. -/
theorem conditionalPathLaw_comp (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] {s t : ℕ} (hst : s ≤ t) :
    (conditionalPathLaw κ t) ∘ₖ (Kernel.partialTraj κ s t) = conditionalPathLaw κ s :=
  Kernel.traj_comp_partialTraj hst

/-- Nonnegative conditional utility satisfies the tower law at every later finite date. -/
theorem conditionalPathLaw_lintegral (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] {s t : ℕ} (hst : s ≤ t)
    (h : PartialHistory X s) {u : (∀ n, X n) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ ω, u ω ∂conditionalPathLaw κ s h) =
      ∫⁻ k, ∫⁻ ω, u ω ∂conditionalPathLaw κ t k ∂Kernel.partialTraj κ s t h := by
  rw [← conditionalPathLaw_comp κ hst]
  exact Kernel.lintegral_comp _ _ _ hu

/-- Conditional signed utilities obey the tower law under the source's one-sided bound. -/
theorem conditionalPathLaw_expectation (κ : HistoryTransition X)
    [∀ t, IsMarkovKernel (κ t)] {s t : ℕ} (hst : s ≤ t)
    (h : PartialHistory X s) {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : NNReal)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    extendedExpectation (conditionalPathLaw κ s h) u =
      extendedExpectation (Kernel.partialTraj κ s t h)
        (fun k => extendedExpectation (conditionalPathLaw κ t k) u) := by
  rw [← conditionalPathLaw_comp κ hst]
  rcases hb with hl | hu'
  · exact extendedExpectation_comp_lower _ _ _ hu K hl
  · exact extendedExpectation_comp_upper _ _ _ hu K hu'

/-- The constructed path measure is supported on histories extending its conditioning history. -/
theorem conditionalPathLaw_support [∀ n, MeasurableSingletonClass (X n)]
    (κ : HistoryTransition X) [∀ t, IsMarkovKernel (κ t)] (t : ℕ)
    (h : PartialHistory X t) :
    ∀ᵐ ω ∂conditionalPathLaw κ t h, frestrictLe t ω = h := by
  have hm : (conditionalPathLaw κ t h).map (frestrictLe t) = Measure.dirac h := by
    rw [conditionalPathLaw, Kernel.traj_map_frestrictLe_apply,
      Kernel.partialTraj_self, Kernel.id_apply]
  apply ae_of_ae_map (μ := conditionalPathLaw κ t h) (p := fun k => k = h)
    (measurable_frestrictLe t).aemeasurable
  rw [hm]
  simpa only [Filter.EventuallyEq, Function.const_apply, id_eq] using (ae_eq_dirac (a := h) id)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signed optimality from upper and lower convergence

Kreps I, Proposition A6.7, pp. 499–501. Partial histories are countable, as in the
source's rigorous treatment on pp. 492–494; strategies and complete-history spaces
need not be finite. Conditional path kernels and their one-step composition law are
primitive inputs. Conservation is iterated from its one-step definition, not assumed
as a finite-horizon conclusion. Utility may reach either infinite endpoint.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

variable (Ω H P)

/-- Consistent conditional probability laws, observed histories and one-period transitions. -/
structure SignedPathProblem where
  path : P → (t : ℕ) → Kernel (H t) Ω
  next : P → (t : ℕ) → Kernel (H t) (H (t + 1))
  path_probability : ∀ σ t, IsMarkovKernel (path σ t)
  next_probability : ∀ σ t, IsMarkovKernel (next σ t)
  history : (t : ℕ) → Ω → H t
  history_measurable : ∀ t, Measurable (history t)
  support : ∀ σ t h, ∀ᵐ ω ∂path σ t h, history t ω = h
  tower : ∀ σ t, (path σ (t + 1)) ∘ₖ (next σ t) = path σ t

variable {Ω H P}

attribute [instance] SignedPathProblem.path_probability SignedPathProblem.next_probability

/-- Dating the observation places varying history spaces in one disjoint union. -/
def SignedPathProblem.record (D : SignedPathProblem Ω H P) (t : ℕ) (ω : Ω) : Sigma H :=
  ⟨t, D.history t ω⟩

/-- Conditional expected utility from a history under a given strategy. -/
noncomputable def signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (h : H t) : EReal := extendedExpectation (D.path σ t h) u

/-- The extended supremum of feasible conditional strategy values. -/
noncomputable def signedOptimalValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (t : ℕ) (h : H t) : EReal := ⨆ σ, signedPathValue D u σ t h

/-- Conservation preserves the optimal continuation value over one period. -/
def SignedConserving (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, signedOptimalValue D u t h =
    extendedExpectation (D.next σ t h) (signedOptimalValue D u (t + 1))

/-- Unimprovability rules out a profitable one-period deviation followed by the same plan. -/
def SignedUnimprovable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ π t h, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) ≤
    signedPathValue D u σ t h

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Signed strategy values satisfy one-step recursion under either uniform utility bound. -/
theorem signedPathValue_tower (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (σ : P) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h =
      extendedExpectation (D.next σ t h) (signedPathValue D u σ (t + 1)) := by
  unfold signedPathValue
  rw [← D.tower σ t]
  rcases hb with hl | hu'
  · exact extendedExpectation_comp_lower _ _ _ hu K hl
  · exact extendedExpectation_comp_upper _ _ _ hu K hu'

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- A6.4's conserving implication for optimal signed strategies on varying history spaces. -/
theorem signed_optimal_conserving (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    {σ : P} (hσ : ∀ t h, signedPathValue D u σ t h = signedOptimalValue D u t h) :
    SignedConserving D u σ := by
  have he t : signedPathValue D u σ t = signedOptimalValue D u t := funext (hσ t)
  intro t h
  rw [← hσ t h, signedPathValue_tower D hu K hb, he]

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- The one-period inequality is exactly the source's maximization equality for unimprovability. -/
theorem signedUnimprovable_iff_maximum (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (σ : P) : SignedUnimprovable D u σ ↔ ∀ t h,
      signedPathValue D u σ t h =
        ⨆ π, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) := by
  constructor
  · intro hs t h
    apply le_antisymm
    · rw [signedPathValue_tower D hu K hb]
      exact le_iSup (fun π => extendedExpectation (D.next π t h)
        (signedPathValue D u σ (t + 1))) σ
    · exact iSup_le fun π => hs π t h
  · intro hs π t h
    rw [hs t h]
    exact le_iSup (fun τ => extendedExpectation (D.next τ t h)
      (signedPathValue D u σ (t + 1))) π

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- The conditional expectation of an already observed quantity is that quantity. -/
theorem observed_expectation (D : SignedPathProblem Ω H P) (σ : P) (t : ℕ)
    (h : H t) (v : H t → EReal) :
    extendedExpectation (D.path σ t h) (fun ω => v (D.history t ω)) = v h := by
  calc
    _ = extendedExpectation (D.path σ t h) (fun _ => v h) :=
      extendedExpectation_congr_ae _ ((D.support σ t h).mono fun _ he => congrArg v he)
    _ = _ := extendedExpectation_const_ereal _ _

/-- One-step conservation iterates through every finite number of periods. -/
theorem signed_conservation_iterates (D : SignedPathProblem Ω H P) (σ : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, v t h = extendedExpectation (D.next σ t h) (v (t + 1)))
    (n t : ℕ) (h : H t) :
    v t h = extendedExpectation (D.path σ t h) (fun ω => v (t + n) (D.history (t + n) ω)) := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D σ t h (v t)).symm
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path σ (t + 1) ∘ₖ D.next σ t) h) f =
          extendedExpectation (D.next σ t h) (fun k =>
            extendedExpectation (D.path σ (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht, hc t h]
      apply congrArg (extendedExpectation (D.next σ t h))
      funext k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

/-- One-step no-improvement iterates through every finite block of deviations. -/
theorem signed_no_improvement_iterates (D : SignedPathProblem Ω H P) (π : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, extendedExpectation (D.next π t h) (v (t + 1)) ≤ v t h)
    (n t : ℕ) (h : H t) :
    extendedExpectation (D.path π t h) (fun ω => v (t + n) (D.history (t + n) ω)) ≤ v t h := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D π t h (v t)).le
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path π (t + 1) ∘ₖ D.next π t) h) f =
          extendedExpectation (D.next π t h) (fun k =>
            extendedExpectation (D.path π (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht]
      apply le_trans (extendedExpectation_mono _ ?_) (hc t h)
      intro k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Conditional expected utility cannot exceed the best compatible complete-history utility. -/
theorem signedPathValue_le_upperEnvelope (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    signedPathValue D u σ t (D.history t ω) ≤ upperHistoryEnvelope D.record u t ω := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      le_iSup_of_le η (le_iSup_of_le (congrArg (Sigma.mk t) he) le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), u η ≤ upperHistoryEnvelope D.record u t ω)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Conditional expected utility cannot fall below the worst compatible utility. -/
theorem lowerEnvelope_le_signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    lowerHistoryEnvelope D.record u t ω ≤ signedPathValue D u σ t (D.history t ω) := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      iInf_le_of_le η (iInf_le_of_le (congrArg (Sigma.mk t) he) le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), lowerHistoryEnvelope D.record u t ω ≤ u η)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

/-- Countable partial histories make upper envelopes measurable without selecting a maximizer. -/
theorem upperEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (upperHistoryEnvelope D.record u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h : H t => ⨆ η, ⨆ (_ : D.record t η = Sigma.mk t h), u η)).comp
      (D.history_measurable t)

/-- Countable partial histories also make lower envelopes measurable. -/
theorem lowerEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (lowerHistoryEnvelope D.record u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h : H t => ⨅ η, ⨅ (_ : D.record t η = Sigma.mk t h), u η)).comp
      (D.history_measurable t)

/-- **Proposition A6.7**, upper-convergent case: conserving strategies are optimal. -/
theorem conserving_optimal_upper_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    apply iSup_le
    intro π
    have hp := extendedExpectation_mono (D.path π s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  have hlim := extendedExpectation_tendsto_antitone (D.path σ t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  change signedOptimalValue D u t h ≤ extendedExpectation (D.path σ t h) u
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [signed_conservation_iterates D σ (signedOptimalValue D u) K (Or.inr hv) hσ n t h]
  apply extendedExpectation_mono
  intro ω
  exact iSup_le fun π => signedPathValue_le_upperEnvelope D u π (t + n) ω

/-- **Proposition A6.7**, lower-convergent case: unimprovable strategies are optimal. -/
theorem unimprovable_optimal_lower_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω, Tendsto (fun n => lowerHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedUnimprovable D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hp
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  apply iSup_le
  intro π
  have hl n ω : -((K : ℝ) : EReal) ≤ lowerHistoryEnvelope D.record u (t + n) ω :=
    le_iInf fun η => le_iInf fun _ => hb η
  have hlim := extendedExpectation_tendsto_monotone (D.path π t h)
    (fun n => lowerEnvelope_measurable D u (t + n)) hu K hl hb
    (fun ω i j hij => lowerHistoryEnvelope_monotone D.record hh u ω
      (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  change extendedExpectation (D.path π t h) u ≤ signedPathValue D u σ t h
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hi := signed_no_improvement_iterates D π (signedPathValue D u σ) K (Or.inl hv)
    (hσ π) n t h
  exact (extendedExpectation_mono _ fun ω =>
    lowerEnvelope_le_signedPathValue D u σ (t + n) ω).trans hi

/-- A fully observed persistent state supplies a nonvacuous conditional-kernel model. -/
noncomputable def fullyObservedProblem {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] : SignedPathProblem S (fun _ => S) P where
  path := fun _ _ => Kernel.id
  next := fun _ _ => Kernel.id
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := fun _ => id
  history_measurable := fun _ => measurable_id
  support := fun _ _ h => by
    simpa only [Kernel.id_apply, Filter.EventuallyEq, Function.const_apply, id_eq] using
      (ae_eq_dirac (a := h) id)
  tower := fun _ _ => Kernel.id_comp Kernel.id

/-- In the fully observed model the conditional value is exactly the observed utility. -/
theorem fullyObservedProblem_value {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (u : S → EReal) (σ : P) (t : ℕ) (h : S) :
    signedPathValue fullyObservedProblem u σ t h = u h :=
  observed_expectation fullyObservedProblem σ t h u

/-- The model's optimal value is also the observed utility, on arbitrary states. -/
theorem fullyObservedProblem_optimal {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nonempty P] (u : S → EReal) (t : ℕ) (h : S) :
    signedOptimalValue (fullyObservedProblem : SignedPathProblem S (fun _ => S) P) u t h = u h := by
  simp only [signedOptimalValue, fullyObservedProblem_value, iSup_const]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reward conditions implying optimality

Kreps I, Proposition A6.8, pp. 501–504. The history-envelope convergence results
combine with the signed verification theorem. Infinite cumulative rewards and losses
remain in the domain; no bounded or finite-state replacement is made.
-/

namespace Kreps.DynamicChoice

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {Ω S P : Type*}

/-- Positive rewards have lower-convergent utility in the signed extended-real domain. -/
theorem positive_rewards_ereal_lower_convergence (history : ℕ → Ω → S)
    (r : ℕ → Ω → ℝ≥0∞) (hr : RewardAdapted history r) (ω : Ω) :
    Tendsto (fun t => lowerHistoryEnvelope history
      (fun η => (totalReward r η : EReal)) t ω) atTop (𝓝 (totalReward r ω : EReal)) := by
  have ht : Tendsto (fun t => truncatedReward r t ω) atTop (𝓝 (totalReward r ω)) := by
    rw [totalReward_eq_iSup]
    exact tendsto_atTop_iSup (fun _ _ h => truncatedReward_monotone r h ω)
  have hp := continuous_coe_ennreal_ereal.tendsto _ |>.comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hp tendsto_const_nhds
  · intro t
    apply le_iInf
    intro η
    apply le_iInf
    intro he
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact (truncatedReward_le_lowerEnvelope history r hr t ω).trans
      (iInf_le_of_le η (iInf_le_of_le he le_rfl))
  · exact fun t => lowerHistoryEnvelope_le_utility history
      (fun η => (totalReward r η : EReal)) t ω

variable {H : ℕ → Type*} [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- **Proposition A6.8(a)**: with positive rewards, every unimprovable strategy is optimal. -/
theorem proposition_A6_8a (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (r : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (r n)) (hr : RewardAdapted D.record r)
    {σ : P} (hσ : SignedUnimprovable D (fun ω => (totalReward r ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => (totalReward r ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => (totalReward r ω : EReal)) t h := by
  have hu : Measurable (fun ω => (totalReward r ω : EReal)) :=
    continuous_coe_ennreal_ereal.measurable.comp (Measurable.tsum hm)
  apply unimprovable_optimal_lower_convergent D hh hu 0
  · intro ω
    simpa only [NNReal.coe_zero, EReal.coe_zero, neg_zero] using
      EReal.coe_ennreal_nonneg (totalReward r ω)
  · exact positive_rewards_ereal_lower_convergence D.record r hr
  · exact hσ

/-- **Proposition A6.8(b)**: with negative rewards, every conserving strategy is optimal. -/
theorem proposition_A6_8b (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (c : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (c n)) (hc : RewardAdapted D.record c)
    {σ : P} (hσ : SignedConserving D (fun ω => -(totalReward c ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => -(totalReward c ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => -(totalReward c ω : EReal)) t h := by
  have hu : Measurable (fun ω => -(totalReward c ω : EReal)) :=
    (continuous_coe_ennreal_ereal.measurable.comp (Measurable.tsum hm)).neg
  apply conserving_optimal_upper_convergent D hh hu 0
  · intro ω
    simpa only [NNReal.coe_zero, EReal.coe_zero, EReal.neg_le_zero] using
      EReal.coe_ennreal_nonneg (totalReward c ω)
  · exact negative_rewards_upper_convergence D.record c hc
  · exact hσ

/-- **Proposition A6.8(c)**: either verification condition suffices for bounded discounting. -/
theorem proposition_A6_8c (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (r : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (r n)) (hr : SignedRewardAdapted D.record r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (M : ℝ≥0)
    (hb : ∀ n ω, ‖r n ω‖ ≤ (M : ℝ)) {σ : P}
    (hσ : SignedConserving D (fun ω => (discountedTotal δ r ω : EReal)) σ ∨
      SignedUnimprovable D (fun ω => (discountedTotal δ r ω : EReal)) σ)
    (t : ℕ) (h : H t) :
    signedPathValue D (fun ω => (discountedTotal δ r ω : EReal)) σ t h =
      signedOptimalValue D (fun ω => (discountedTotal δ r ω : EReal)) t h := by
  let K : ℝ≥0 := ⟨(M : ℝ) / (1 - δ), div_nonneg M.coe_nonneg (sub_pos.mpr hδ').le⟩
  have hu : Measurable (fun ω => (discountedTotal δ r ω : EReal)) :=
    continuous_coe_real_ereal.measurable.comp (discountedTotal_measurable δ hm)
  have hp ω : (discountedTotal δ r ω : EReal) ≤ ((K : ℝ) : EReal) :=
    EReal.coe_le_coe (abs_le.mp (discountedTotal_norm_le hδ hδ' r hb ω)).2
  have hn ω : -((K : ℝ) : EReal) ≤ (discountedTotal δ r ω : EReal) := by
    rw [← EReal.coe_neg]
    exact EReal.coe_le_coe (abs_le.mp (discountedTotal_norm_le hδ hδ' r hb ω)).1
  rcases hσ with hc | hi
  · exact conserving_optimal_upper_convergent D hh hu K hp
      (discounted_upper_envelope_converges D.record r hr hδ hδ' hb) hc t h
  · exact unimprovable_optimal_lower_convergent D hh hu K hn
      (discounted_lower_envelope_converges D.record r hr hδ hδ' hb) hi t h

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimality on constructed infinite trajectories

Kreps I, Appendix 6, pp. 492–501. The Ionescu–Tulcea path laws supply the
dependent-history signed verification interface. Support and composition are proved
from the construction, rather than imposed on the utility or optimal value. Partial
histories can have different types at every date, and complete paths can be uncountable.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder Filter
open scoped NNReal Topology

variable {X : ℕ → Type*} {P : Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSingletonClass (X n)]

/-- A family of measurable strategy transitions generates a consistent signed path problem. -/
noncomputable def trajectoryProblem (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] :
    SignedPathProblem (∀ n, X n) (PartialHistory X) P where
  path := fun σ t => conditionalPathLaw (κ σ) t
  next := fun σ t => Kernel.partialTraj (κ σ) t (t + 1)
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := frestrictLe
  history_measurable := measurable_frestrictLe
  support := fun σ t h => conditionalPathLaw_support (κ σ) t h
  tower := fun σ t => conditionalPathLaw_comp (κ σ) (Nat.le_succ t)

/-- Prefix observations retain every previously observed coordinate. -/
theorem trajectoryProblem_perfect_recall (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] : HistoryRefines (trajectoryProblem κ).record := by
  intro s t hst ω η he
  change (⟨t, frestrictLe t ω⟩ : Sigma (PartialHistory X)) = ⟨t, frestrictLe t η⟩ at he
  have hp := sigma_mk_injective he
  change (⟨s, frestrictLe s ω⟩ : Sigma (PartialHistory X)) = ⟨s, frestrictLe s η⟩
  apply congrArg (Sigma.mk s)
  funext i
  exact congrFun hp ⟨i.val, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.property).trans hst)⟩

/-- The verification value is precisely expectation under the constructed strategy law. -/
theorem trajectoryProblem_value (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] (u : (∀ n, X n) → EReal) (σ : P) (t : ℕ)
    (h : PartialHistory X t) :
    signedPathValue (trajectoryProblem κ) u σ t h =
      extendedExpectation (conditionalPathLaw (κ σ) t h) u := rfl

variable [∀ n, Countable (X n)]

/-- A6.7's conserving implication, with all conditional laws constructed from transitions. -/
theorem constructed_conserving_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] {u : (∀ n, X n) → EReal}
    (hu : Measurable u) (K : ℝ≥0) (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope (trajectoryProblem κ).record u n ω)
      atTop (𝓝 (u ω))) {σ : P} (hσ : SignedConserving (trajectoryProblem κ) u σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h) u =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h) u :=
  conserving_optimal_upper_convergent (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    hu K hb ht hσ t h

/-- A6.7's unimprovable implication on the same constructed infinite-history laws. -/
theorem constructed_unimprovable_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] {u : (∀ n, X n) → EReal}
    (hu : Measurable u) (K : ℝ≥0) (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω, Tendsto (fun n => lowerHistoryEnvelope (trajectoryProblem κ).record u n ω)
      atTop (𝓝 (u ω))) {σ : P} (hσ : SignedUnimprovable (trajectoryProblem κ) u σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h) u =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h) u :=
  unimprovable_optimal_lower_convergent (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    hu K hb ht hσ t h

/-- Bounded discounted verification on actual constructed strategy-dependent path laws. -/
theorem constructed_discounted_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] (r : ℕ → (∀ n, X n) → ℝ)
    (hm : ∀ n, Measurable (r n)) (hr : SignedRewardAdapted (trajectoryProblem κ).record r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (M : ℝ≥0)
    (hb : ∀ n ω, ‖r n ω‖ ≤ (M : ℝ)) {σ : P}
    (hσ : SignedConserving (trajectoryProblem κ) (fun ω => (discountedTotal δ r ω : EReal)) σ ∨
      SignedUnimprovable (trajectoryProblem κ) (fun ω => (discountedTotal δ r ω : EReal)) σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h)
      (fun ω => (discountedTotal δ r ω : EReal)) =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h)
        (fun ω => (discountedTotal δ r ω : EReal)) :=
  proposition_A6_8c (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    r hm hr hδ hδ' M hb hσ t h

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite translations of one-sided extended expectations

Kreps I, Appendix 6, pp. 494–495. Uniform epsilon-optimal continuation choices
are compared by translating conditional utility by a finite constant. The identities
below retain an infinite expected utility on the unbounded side.
-/

namespace Kreps.DynamicChoice

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Adding a nonnegative finite constant preserves a uniform lower bound. -/
theorem ereal_add_preserves_lower_bound {f : Ω → EReal} (K ε : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    ∀ ω, -((K : ℝ) : EReal) ≤ f ω + ((ε : ℝ) : EReal) := by
  intro ω
  apply (hb ω).trans
  have h := add_le_add (le_refl (f ω)) (EReal.coe_nonneg.mpr ε.coe_nonneg)
  simpa only [EReal.coe_zero, add_zero] using h

/-- Finite nonnegative increments commute with expectation for lower-bounded utility. -/
theorem extendedExpectation_add_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K ε : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ f ω) :
    extendedExpectation μ (fun ω => f ω + ((ε : ℝ) : EReal)) =
      extendedExpectation μ f + ((ε : ℝ) : EReal) := by
  have hn ω : 0 ≤ f ω + ((K : ℝ) : EReal) := by
    have h := add_le_add (hb ω) (le_refl ((K : ℝ) : EReal))
    simpa only [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero] using h
  have he ω : (f ω + ((ε : ℝ) : EReal) + ((K : ℝ) : EReal)).toENNReal =
      (f ω + ((K : ℝ) : EReal)).toENNReal + (ε : ℝ≥0∞) := by
    rw [add_right_comm, EReal.toENNReal_add (hn ω) (EReal.coe_nonneg.mpr ε.coe_nonneg)]
    simp only [EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal]
  rw [extendedExpectation_lower_shift μ (f := fun ω => f ω + ((ε : ℝ) : EReal))
    (hf.add measurable_const) K
    (ereal_add_preserves_lower_bound K ε hb), extendedExpectation_lower_shift μ hf K hb]
  simp_rw [he]
  rw [lintegral_add_left (f := fun ω => (f ω + ((K : ℝ) : EReal)).toENNReal)
    (EReal.continuous_toENNReal.measurable.comp (hf.add measurable_const)), lintegral_const,
    measure_univ, mul_one, EReal.coe_ennreal_add, EReal.coe_nnreal_eq_coe_real]
  simp only [sub_eq_add_neg, add_comm, add_left_comm]

/-- Finite nonnegative deductions commute with expectation for upper-bounded utility. -/
theorem extendedExpectation_sub_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EReal} (hf : Measurable f) (K ε : ℝ≥0)
    (hb : ∀ ω, f ω ≤ ((K : ℝ) : EReal)) :
    extendedExpectation μ (fun ω => f ω - ((ε : ℝ) : EReal)) =
      extendedExpectation μ f - ((ε : ℝ) : EReal) := by
  have hl ω := EReal.neg_le_neg_iff.mpr (hb ω)
  have he : (fun ω => f ω - ((ε : ℝ) : EReal)) =
      fun ω => -(-f ω + ((ε : ℝ) : EReal)) := by
    funext ω
    rw [EReal.neg_add (Or.inr (by simp)) (Or.inr (by simp)), neg_neg, sub_eq_add_neg]
  rw [he, extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K
    (ereal_add_preserves_lower_bound K ε hl)),
    extendedExpectation_add_lower μ (f := fun ω => -f ω) hf.neg K ε hl,
    extendedExpectation_neg μ (quasiIntegrable_of_upper_bound μ K hb)]
  rw [EReal.neg_add (Or.inr (by simp)) (Or.inr (by simp)), neg_neg, sub_eq_add_neg]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Contingent selection for signed extended utility

Kreps I, Proposition A6.1, pp. 494–495. At every countable next-history state,
the continuation can be chosen independently. The upper-bounded case uses uniform
epsilon-optimal choices, because increasing convergence alone is insufficient when
negative expectations are infinite. Neither suprema nor optimal strategies need be attained.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped NNReal Topology

variable {H I : Type*} [Nonempty I]

/-- A bounded supremum admits an epsilon-optimal choice, including the all-minus-infinity case. -/
theorem exists_signed_epsilon_choice (f : I → EReal) (K ε : ℝ≥0)
    (hb : ∀ i, f i ≤ ((K : ℝ) : EReal)) (hε : 0 < (ε : ℝ)) :
    ∃ i, (⨆ j, f j) - ((ε : ℝ) : EReal) ≤ f i := by
  by_cases hbot : (⨆ j, f j) = ⊥
  · exact ⟨Classical.arbitrary I, by simp [hbot]⟩
  · have htop : (⨆ j, f j) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (K : ℝ)) (iSup_le hb)
    have hlt : (⨆ j, f j) - ((ε : ℝ) : EReal) < ⨆ j, f j := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hlt
    exact ⟨i, hi.le⟩

/-- Every family of extended-real values has a monotone sequence cofinal in its supremum. -/
theorem exists_signed_cofinal_sequence (f : I → EReal) :
    ∃ c : ℕ → I, Monotone (fun n => f (c n)) ∧
      Tendsto (fun n => f (c n)) atTop (𝓝 (⨆ i, f i)) := by
  obtain ⟨v, hv, ht, hm⟩ := exists_seq_tendsto_sSup (Set.range_nonempty f)
    (OrderTop.bddAbove (Set.range f))
  choose c hc using hm
  refine ⟨c, ?_, ?_⟩
  · simpa only [hc] using hv
  · simpa only [hc, sSup_range] using ht

variable [MeasurableSpace H] [Countable H] [MeasurableSingletonClass H]

/-- With a common finite lower bound, contingent signed expectation commutes with the supremum. -/
theorem signed_contingent_sup_lower (μ : Measure H) [IsProbabilityMeasure μ]
    (f : I → H → EReal) (K : ℝ≥0) (hb : ∀ i h, -((K : ℝ) : EReal) ≤ f i h) :
    extendedExpectation μ (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, extendedExpectation μ (fun h => f (c h) h) := by
  classical
  choose c hm ht using (fun h => exists_signed_cofinal_sequence (fun i => f i h))
  have hl h : -((K : ℝ) : EReal) ≤ ⨆ i, f i h :=
    (hb (Classical.arbitrary I) h).trans (le_iSup (fun i => f i h) _)
  have hlim := extendedExpectation_tendsto_monotone μ
    (fun n => measurable_of_countable (fun h => f (c h n) h))
    (measurable_of_countable _) K (fun n h => hb (c h n) h) hl hm ht
  apply le_antisymm
  · apply le_of_tendsto hlim
    exact Eventually.of_forall fun n => le_iSup_of_le (fun h => c h n) le_rfl
  · exact iSup_le fun c => extendedExpectation_mono μ fun h => le_iSup (fun i => f i h) (c h)

/-- Uniform epsilon choices yield the supremum identity for upper-bounded signed utility. -/
theorem signed_contingent_sup_upper (μ : Measure H) [IsProbabilityMeasure μ]
    (f : I → H → EReal) (K : ℝ≥0) (hb : ∀ i h, f i h ≤ ((K : ℝ) : EReal)) :
    extendedExpectation μ (fun h => ⨆ i, f i h) =
      ⨆ c : H → I, extendedExpectation μ (fun h => f (c h) h) := by
  classical
  let ε (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hε (n : ℕ) : 0 < (ε n : ℝ) := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  choose c hc using (fun n h => exists_signed_epsilon_choice (fun i => f i h) K (ε n)
    (fun i => hb i h) (hε n))
  have hu h : (⨆ i, f i h) ≤ ((K : ℝ) : EReal) := iSup_le fun i => hb i h
  have hl n : extendedExpectation μ (fun h => ⨆ i, f i h) - ((ε n : ℝ) : EReal) ≤
      ⨆ d : H → I, extendedExpectation μ (fun h => f (d h) h) := by
    rw [← extendedExpectation_sub_upper μ (measurable_of_countable _) K (ε n) hu]
    exact (extendedExpectation_mono μ (hc n)).trans
      (le_iSup (fun d : H → I => extendedExpectation μ (fun h => f (d h) h)) (c n))
  have he : Tendsto (fun n => ((ε n : ℝ) : EReal)) atTop (𝓝 0) := by
    exact continuous_coe_real_ereal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => extendedExpectation μ (fun h => ⨆ i, f i h) -
      ((ε n : ℝ) : EReal)) atTop (𝓝 (extendedExpectation μ (fun h => ⨆ i, f i h))) := by
    have h := (EReal.continuousAt_add (p :=
      (extendedExpectation μ (fun h => ⨆ i, f i h), 0))
      (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]
            exact tendsto_const_nhds.prodMk (by simpa only [neg_zero] using he.neg))
    simpa only [Function.comp_def, sub_eq_add_neg, neg_zero, add_zero] using h
  apply le_antisymm (le_of_tendsto ht (Eventually.of_forall hl))
  exact iSup_le fun c => extendedExpectation_mono μ fun h => le_iSup (fun i => f i h) (c h)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signed Bellman principle under contingent kernel pasting

Kreps I, Proposition A6.1 and Proposition A6.4, pp. 494–497. The Bellman equation
follows from the conditional tower law and closure of strategy path kernels under
contingent pasting. Epsilon selection handles upper-bounded negative-infinite values;
monotone selection handles lower-bounded positive-infinite values.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Choose an entire continuation strategy separately at every next partial history. -/
noncomputable def continuationKernel (D : SignedPathProblem Ω H P) (t : ℕ)
    (c : H (t + 1) → P) : Kernel (H (t + 1)) Ω where
  toFun := fun h => D.path (c h) (t + 1) h
  measurable' := measurable_of_countable _

/-- Contingent continuation kernels preserve probability. -/
theorem continuationKernel_isMarkov (D : SignedPathProblem Ω H P) (t : ℕ)
    (c : H (t + 1) → P) : IsMarkovKernel (continuationKernel D t c) :=
  ⟨fun h => inferInstanceAs (IsProbabilityMeasure (D.path (c h) (t + 1) h))⟩

attribute [instance] continuationKernel_isMarkov

/-- Feasible strategy laws are closed under choosing a continuation after the next observation. -/
def KernelPasting (D : SignedPathProblem Ω H P) : Prop :=
  ∀ π t (c : H (t + 1) → P), ∃ σ,
    D.path σ t = (continuationKernel D t c) ∘ₖ (D.next π t)

/-- Kernel pasting yields the required conditional payoff equality, including infinite values. -/
theorem kernelPasting_values (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (π : P) (t : ℕ) (h : H t) (c : H (t + 1) → P) :
    ∃ σ, signedPathValue D u σ t h = extendedExpectation (D.next π t h)
      (fun k => signedPathValue D u (c k) (t + 1) k) := by
  obtain ⟨σ, hσ⟩ := hp π t c
  refine ⟨σ, ?_⟩
  unfold signedPathValue
  rw [hσ]
  rcases hb with hl | hu'
  · exact extendedExpectation_comp_lower _ _ _ hu K hl
  · exact extendedExpectation_comp_upper _ _ _ hu K hu'

/-- **Proposition A6.1** on signed, one-sided bounded utilities and countable partial histories. -/
theorem bellman_signed [Nonempty P] (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : H t) :
    signedOptimalValue D u t h =
      ⨆ π, extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) := by
  have hs π : extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) =
      ⨆ c : H (t + 1) → P, extendedExpectation (D.next π t h)
        (fun k => signedPathValue D u (c k) (t + 1) k) := by
    rcases hb with hl | hu'
    · apply signed_contingent_sup_lower _ (fun σ k => signedPathValue D u σ (t + 1) k) K
      intro σ k
      have hh := extendedExpectation_mono (D.path σ (t + 1) k) hl
      simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hh
    · apply signed_contingent_sup_upper _ (fun σ k => signedPathValue D u σ (t + 1) k) K
      intro σ k
      have hh := extendedExpectation_mono (D.path σ (t + 1) k) hu'
      simpa only [signedPathValue, extendedExpectation_const] using hh
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [signedPathValue_tower D hu K hb]
    exact le_iSup_of_le σ (extendedExpectation_mono _ fun k =>
      le_iSup (fun π => signedPathValue D u π (t + 1) k) σ)
  · apply iSup_le
    intro π
    rw [hs π]
    apply iSup_le
    intro c
    obtain ⟨σ, hσ⟩ := kernelPasting_values D hp hu K hb π t h c
    rw [← hσ]
    exact le_iSup (fun π => signedPathValue D u π t h) σ

/-- **Proposition A6.4**: an optimal signed strategy is unimprovable when pasting is feasible. -/
theorem signed_optimal_unimprovable (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    {σ : P} (hσ : ∀ t h, signedPathValue D u σ t h = signedOptimalValue D u t h) :
    SignedUnimprovable D u σ := by
  let : Nonempty P := ⟨σ⟩
  have he t : signedPathValue D u σ t = signedOptimalValue D u t := funext (hσ t)
  apply (signedUnimprovable_iff_maximum D hu K hb σ).mpr
  intro t h
  rw [he, he, bellman_signed D hp hu K hb]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Pasting history-dependent strategies

Kreps I, Appendix 6, pp. 493–495. Conditional trajectory laws depend only on
transitions at histories extending the conditioning prefix. This locality property
is the measure-theoretic foundation for pasting continuation strategies after an observation.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder MeasurableEquiv

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSingletonClass (X n)]

omit [∀ n, MeasurableSingletonClass (X n)] in
/-- The one-period extended-history law depends only on the current transition measure. -/
theorem partialTrajectory_one_step_congr (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (t : ℕ)
    (h : PartialHistory X t) (he : κ t h = η t h) :
    Kernel.partialTraj κ t (t + 1) h = Kernel.partialTraj η t (t + 1) h := by
  rw [Kernel.partialTraj_succ_self, Kernel.partialTraj_succ_self,
    Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
  congr 1
  rw [Kernel.prod_apply, Kernel.prod_apply,
    Kernel.map_apply _ (piSingleton t).measurable,
    Kernel.map_apply _ (piSingleton t).measurable, he]

/-- Every finite continuation remains in the cone of histories extending its initial prefix. -/
theorem partialTrajectory_support (κ : HistoryTransition X) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} (hab : a ≤ b) (h : PartialHistory X a) :
    ∀ᵐ k ∂Kernel.partialTraj κ a b h, frestrictLe₂ hab k = h := by
  have hm : (Kernel.partialTraj κ a b h).map (frestrictLe₂ hab) = Measure.dirac h := by
    rw [Kernel.partialTraj_map_frestrictLe₂_apply, Kernel.partialTraj_self, Kernel.id_apply]
  apply ae_of_ae_map (μ := Kernel.partialTraj κ a b h) (p := fun k => k = h)
    (measurable_frestrictLe₂ hab).aemeasurable
  rw [hm]
  simpa only [Filter.EventuallyEq, Function.const_apply, id_eq] using (ae_eq_dirac (a := h) id)

/-- Agreement on every extension of a prefix determines all of its finite continuation laws. -/
theorem partialTrajectory_congr_on_extensions (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (a : ℕ)
    (h : PartialHistory X a)
    (he : ∀ n (han : a ≤ n) (k : PartialHistory X n), frestrictLe₂ han k = h → κ n k = η n k)
    (b : ℕ) : Kernel.partialTraj κ a b h = Kernel.partialTraj η a b h := by
  by_cases hba : b ≤ a
  · rw [Kernel.partialTraj_le hba, Kernel.partialTraj_le hba]
  · have hab : a ≤ b := le_of_not_ge hba
    clear hba
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ n han ih =>
        rw [Kernel.partialTraj_succ_eq_comp han, Kernel.partialTraj_succ_eq_comp han,
          Kernel.comp_apply, Kernel.comp_apply, ih]
        apply Measure.bind_congr_right
        filter_upwards [partialTrajectory_support η han h] with k hk
        exact partialTrajectory_one_step_congr κ η n k (he n han k hk)

/-- Agreement on extensions determines the entire conditional infinite-history law. -/
theorem conditionalPathLaw_congr_on_extensions (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (a : ℕ)
    (h : PartialHistory X a)
    (he : ∀ n (han : a ≤ n) (k : PartialHistory X n), frestrictLe₂ han k = h → κ n k = η n k) :
    conditionalPathLaw κ a h = conditionalPathLaw η a h := by
  have hf : (fun b => Kernel.partialTraj κ a b h) = fun b => Kernel.partialTraj η a b h :=
    funext (partialTrajectory_congr_on_extensions κ η a h he)
  have hp := Kernel.isProjectiveLimit_trajFun κ a h
  rw [hf] at hp
  exact hp.unique (Kernel.isProjectiveLimit_trajFun η a h)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Feasible contingent strategies and constructed Bellman equations

Kreps I, Appendix 6, pp. 489–495. At each partial history the decision maker chooses
an admissible probability law for the next observed coordinate. Coordinates may include
both the chosen action and the resulting signal, so action-dependent history is retained.
Feasibility is imposed separately at every history. Pasting is proved from this definition.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder
open scoped NNReal

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)]

/-- A feasible pure contingent plan chooses an admissible probability law at every history. -/
def HistoryStrategy (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :=
  (t : ℕ) → (h : PartialHistory X t) →
    {μ : Measure (X (t + 1)) // IsProbabilityMeasure μ ∧ μ ∈ F t h}

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Nonempty action sets at every history produce a feasible contingent strategy. -/
theorem historyStrategy_nonempty
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ) : Nonempty (HistoryStrategy F) := by
  classical
  refine ⟨fun t h => ⟨Classical.choose (hF t h), ?_⟩⟩
  exact (Classical.choose_spec (hF t h)).symm

/-- Countable partial histories make every feasible strategy's transition law measurable. -/
noncomputable def strategyKernel
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) : Kernel (PartialHistory X t) (X (t + 1)) where
  toFun := fun h => (σ t h).val
  measurable' := measurable_of_countable _

/-- Feasible strategy kernels are probability kernels by construction. -/
theorem strategyKernel_isMarkov
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) : IsMarkovKernel (strategyKernel F σ t) :=
  ⟨fun h => (σ t h).property.1⟩

attribute [instance] strategyKernel_isMarkov

/-- The feasible controlled environment with all conditional path laws constructed. -/
noncomputable def controlledProblem
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :
    SignedPathProblem (∀ n, X n) (PartialHistory X) (HistoryStrategy F) :=
  trajectoryProblem (strategyKernel F)

/-- Follow the initial plan through the current action and then the observed continuation. -/
noncomputable def pasteHistoryStrategy
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F) :
    HistoryStrategy F := fun n h =>
  if hn : t + 1 ≤ n then c (frestrictLe₂ hn h) n h else π n h

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Pasting leaves the current transition law unchanged. -/
theorem pasteHistoryStrategy_current
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    (h : PartialHistory X t) : pasteHistoryStrategy F π t c t h = π t h := by
  simp [pasteHistoryStrategy]

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Every extension follows precisely the continuation selected at the observed next history. -/
theorem pasteHistoryStrategy_extension
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    {n : ℕ} (hn : t + 1 ≤ n) (h : PartialHistory X n) (k : PartialHistory X (t + 1))
    (he : frestrictLe₂ hn h = k) : pasteHistoryStrategy F π t c n h = c k n h := by
  simp only [pasteHistoryStrategy, dite_eq_left hn, he]

/-- The pasted strategy induces exactly the selected continuation's infinite-history law. -/
theorem pasteHistoryStrategy_continuation
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    (k : PartialHistory X (t + 1)) :
    conditionalPathLaw (strategyKernel F (pasteHistoryStrategy F π t c)) (t + 1) k =
      conditionalPathLaw (strategyKernel F (c k)) (t + 1) k := by
  apply conditionalPathLaw_congr_on_extensions
  intro n hn h he
  change (pasteHistoryStrategy F π t c n h).val = (c k n h).val
  rw [pasteHistoryStrategy_extension F π t c hn h k he]

/-- The controlled strategy space is closed under the exact kernel pasting used by Bellman. -/
theorem controlledProblem_pasting
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :
    KernelPasting (controlledProblem F) := by
  intro π t c
  refine ⟨pasteHistoryStrategy F π t c, ?_⟩
  have hp : (controlledProblem F).path (pasteHistoryStrategy F π t c) (t + 1) =
      continuationKernel (controlledProblem F) t c := by
    ext k : 1
    exact pasteHistoryStrategy_continuation F π t c k
  have hn : (controlledProblem F).next (pasteHistoryStrategy F π t c) t =
      (controlledProblem F).next π t := by
    ext h : 1
    apply partialTrajectory_one_step_congr
    change (pasteHistoryStrategy F π t c t h).val = (π t h).val
    rw [pasteHistoryStrategy_current]
  rw [← (controlledProblem F).tower, hp, hn]

/-- **Proposition A6.1** from primitive feasible transition laws, with no assumed pasting axiom. -/
theorem controlled_bellman
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : PartialHistory X t) :
    signedOptimalValue (controlledProblem F) u t h =
      ⨆ π, extendedExpectation ((controlledProblem F).next π t h)
        (signedOptimalValue (controlledProblem F) u (t + 1)) := by
  let : Nonempty (HistoryStrategy F) := historyStrategy_nonempty F hF
  exact bellman_signed (controlledProblem F) (controlledProblem_pasting F) hu K hb t h

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Restriction to a common full-probability history set

Kreps I, Appendix 6, pp. 492–494. The uniform utility bound may hold on a common
measurable set having probability one under every conditional strategy law. Restricting
the path space to this set preserves the laws, values, pasting and verification conditions.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- Restriction of a kernel's output commutes with preceding stochastic transitions. -/
theorem kernel_comapRight_comp {A B C S : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace S] (κ : Kernel A B) (η : Kernel B C)
    {f : S → C} (hf : MeasurableEmbedding f) :
    (η.comapRight hf) ∘ₖ κ = (η ∘ₖ κ).comapRight hf := by
  ext a s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comapRight_apply' _ _ _ hs,
    Kernel.comp_apply' _ _ _ (hf.measurableSet_image.mpr hs)]
  exact lintegral_congr fun b => Kernel.comapRight_apply' η hf b hs

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]

/-- Restrict every conditional strategy law to the same almost-sure set of histories. -/
noncomputable def restrictPathProblem (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    SignedPathProblem S H P where
  path := fun σ t => (D.path σ t).comapRight (MeasurableEmbedding.subtype_coe hS)
  next := D.next
  path_probability := fun σ t => Kernel.IsMarkovKernel.comapRight _ _ fun h => by
    simpa only [Subtype.range_coe] using (mem_ae_iff_prob_eq_one hS).mp (hfull σ t h)
  next_probability := D.next_probability
  history := fun t ω => D.history t ω.val
  history_measurable := fun t => (D.history_measurable t).comp measurable_subtype_coe
  support := fun σ t h => (ae_restrict_iff_subtype hS).mp (ae_restrict_of_ae (D.support σ t h))
  tower := fun σ t => by rw [kernel_comapRight_comp, D.tower]

/-- Restriction preserves conditional strategy values without an extra integrability demand. -/
theorem restricted_path_value (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) (t : ℕ) (h : H t) :
    signedPathValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ t h =
      signedPathValue D u σ t h := by
  change ((∫⁻ ω : S, (u ω.val).toENNReal ∂(D.path σ t h).comap Subtype.val) : EReal) -
      ((∫⁻ ω : S, (-u ω.val).toENNReal ∂(D.path σ t h).comap Subtype.val) : EReal) = _
  rw [lintegral_subtype_comap hS (fun ω => (u ω).toENNReal),
    lintegral_subtype_comap hS (fun ω => (-u ω).toENNReal),
    Measure.restrict_eq_self_of_ae_mem (hfull σ t h)]
  rfl

/-- Optimal conditional values are unchanged when impossible histories are discarded. -/
theorem restricted_optimal_value (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (t : ℕ) (h : H t) :
    signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) t h =
      signedOptimalValue D u t h := by
  simp only [signedOptimalValue, restricted_path_value]

/-- Conservation is invariant under restriction to the common full-probability set. -/
theorem restricted_conserving_iff (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) :
    SignedConserving (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ ↔
      SignedConserving D u σ := by
  have he t : signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) t =
      signedOptimalValue D u t := funext (restricted_optimal_value D S hS hfull u t)
  simp only [SignedConserving, he]
  rfl

/-- One-period unimprovability is invariant under the same restriction. -/
theorem restricted_unimprovable_iff (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) :
    SignedUnimprovable (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ ↔
      SignedUnimprovable D u σ := by
  have he t : signedPathValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ t =
      signedPathValue D u σ t := funext (restricted_path_value D S hS hfull u σ t)
  simp only [SignedUnimprovable, he]
  rfl

variable [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Feasible contingent pasting survives restriction to the almost-sure history domain. -/
theorem restricted_kernelPasting (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    KernelPasting (restrictPathProblem D S hS hfull) := by
  intro π t c
  obtain ⟨σ, hσ⟩ := hp π t c
  refine ⟨σ, ?_⟩
  change (D.path σ t).comapRight (MeasurableEmbedding.subtype_coe hS) = _
  rw [hσ, ← kernel_comapRight_comp]
  congr 1

/-- Bellman remains valid when the one-sided bound holds only on a common almost-sure set. -/
theorem bellman_signed_on_full_set [Nonempty P] (D : SignedPathProblem Ω H P)
    (hp : KernelPasting D) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : H t) :
    signedOptimalValue D u t h =
      ⨆ π, extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) := by
  have he s : signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) s =
      signedOptimalValue D u s := funext (restricted_optimal_value D S hS hfull u s)
  have hbound : (∀ ω : S, -((K : ℝ) : EReal) ≤ u ω.val) ∨
      (∀ ω : S, u ω.val ≤ ((K : ℝ) : EReal)) := by
    rcases hb with hl | hu'
    · exact Or.inl fun ω => hl ω.val ω.property
    · exact Or.inr fun ω => hu' ω.val ω.property
  have hBell := bellman_signed (restrictPathProblem D S hS hfull)
    (restricted_kernelPasting D hp S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K hbound t h
  rw [he, he] at hBell
  exact hBell

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Removing universally null histories preserves perfect recall. -/
theorem restricted_history_refines (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    HistoryRefines (restrictPathProblem D S hS hfull).record := by
  intro s t hst ω η he
  exact hh s t hst ω.val η.val he

/-- A6.7 upper verification with bounds and convergence on the common almost-sure domain. -/
theorem conserving_optimal_on_full_set (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω : S, Tendsto (fun n => upperHistoryEnvelope
      (restrictPathProblem D S hS hfull).record (fun η => u η.val) n ω) atTop (𝓝 (u ω.val)))
    {σ : P} (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have ho := conserving_optimal_upper_convergent (restrictPathProblem D S hS hfull)
    (restricted_history_refines D hh S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K (fun ω => hb ω.val ω.property) ht
    ((restricted_conserving_iff D S hS hfull u σ).mpr hσ) t h
  simpa only [restricted_path_value, restricted_optimal_value] using ho

/-- A6.7 lower verification with the same full-probability qualification. -/
theorem unimprovable_optimal_on_full_set (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω : S, Tendsto (fun n => lowerHistoryEnvelope
      (restrictPathProblem D S hS hfull).record (fun η => u η.val) n ω) atTop (𝓝 (u ω.val)))
    {σ : P} (hσ : SignedUnimprovable D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have ho := unimprovable_optimal_lower_convergent (restrictPathProblem D S hS hfull)
    (restricted_history_refines D hh S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K (fun ω => hb ω.val ω.property) ht
    ((restricted_unimprovable_iff D S hS hfull u σ).mpr hσ) t h
  simpa only [restricted_path_value, restricted_optimal_value] using ho

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite actions and existence of an optimal strategy

Kreps I, Proposition A6.7, pp. 500–501. Every history's finite feasible action set
has a maximizer of the optimal continuation value. These choices form one feasible
contingent strategy. Bellman's equation makes it conserving, and upper convergence
makes it optimal. Neither the history space nor the strategy space is assumed finite.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder MeasurableEquiv Filter
open scoped NNReal Topology

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)]

/-- Append the next observation drawn from a proposed law to the current partial history. -/
noncomputable def extendHistoryLaw (t : ℕ) (h : PartialHistory X t)
    (μ : Measure (X (t + 1))) : Measure (PartialHistory X (t + 1)) :=
  ((Measure.dirac h).prod (μ.map (piSingleton t))).map (_root_.IicProdIoc t (t + 1))

/-- The controlled next-history law is exactly extension by the chosen current law. -/
theorem controlled_next_eq_extend
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) (h : PartialHistory X t) :
    (controlledProblem F).next σ t h = extendHistoryLaw t h (σ t h).val := by
  change Kernel.partialTraj (strategyKernel F σ) t (t + 1) h = _
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (piSingleton t).measurable]
  rfl

/-- A finite nonempty set of admissible probability laws attains any extended-real criterion. -/
theorem finite_admissible_law_maximum {Y : Type*} [MeasurableSpace Y]
    (F : Set (Measure Y)) (hfin : F.Finite) (hne : ∃ μ ∈ F, IsProbabilityMeasure μ)
    (v : Measure Y → EReal) :
    ∃ μ, IsProbabilityMeasure μ ∧ μ ∈ F ∧
      ∀ ν, IsProbabilityMeasure ν → ν ∈ F → v ν ≤ v μ := by
  classical
  have hs : Set.Finite {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ∈ F} :=
    hfin.subset fun _ h => h.2
  have hn : hs.toFinset.Nonempty := by
    obtain ⟨μ, hm, hp⟩ := hne
    exact ⟨μ, hs.mem_toFinset.mpr ⟨hp, hm⟩⟩
  obtain ⟨μ, hm, hv⟩ := Finset.exists_max_image hs.toFinset v hn
  have hp := hs.mem_toFinset.mp hm
  exact ⟨μ, hp.1, hp.2, fun ν hν hν' => hv ν (hs.mem_toFinset.mpr ⟨hν, hν'⟩)⟩

/-- Pointwise finite action maximizers assemble into a conserving feasible strategy. -/
theorem controlled_exists_conserving_of_bellman
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (u : (∀ n, X n) → EReal)
    (hBell : ∀ t h, signedOptimalValue (controlledProblem F) u t h =
      ⨆ π, extendedExpectation ((controlledProblem F).next π t h)
        (signedOptimalValue (controlledProblem F) u (t + 1))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ := by
  classical
  choose a hp ha hm using fun t h => finite_admissible_law_maximum (F t h)
    (hfin t h) (hF t h) (fun μ => extendedExpectation (extendHistoryLaw t h μ)
      (signedOptimalValue (controlledProblem F) u (t + 1)))
  let σ : HistoryStrategy F := fun t h => ⟨a t h, hp t h, ha t h⟩
  refine ⟨σ, ?_⟩
  intro t h
  rw [hBell]
  apply le_antisymm
  · apply iSup_le
    intro π
    rw [controlled_next_eq_extend, controlled_next_eq_extend]
    exact hm t h (π t h).val (π t h).property.1 (π t h).property.2
  · exact le_iSup (fun π => extendedExpectation ((controlledProblem F).next π t h)
      (signedOptimalValue (controlledProblem F) u (t + 1))) σ

/-- Primitive feasible laws and a one-sided utility bound yield a conserving strategy. -/
theorem controlled_exists_conserving
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ :=
  controlled_exists_conserving_of_bellman F hF hfin u (controlled_bellman F hF hu K hb)

/-- A common probability-one bound suffices for finite-action conservation existence. -/
theorem controlled_exists_conserving_on_full_set
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (S : Set (∀ n, X n)) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂(controlledProblem F).path σ t h, ω ∈ S)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω) ∨
      (∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ := by
  let : Nonempty (HistoryStrategy F) := historyStrategy_nonempty F hF
  exact controlled_exists_conserving_of_bellman F hF hfin u
    (bellman_signed_on_full_set (controlledProblem F) (controlledProblem_pasting F)
      S hS hfull hu K hb)

/-- **Proposition A6.7**: finite actions and upper convergence ensure an everywhere-optimal plan. -/
theorem controlled_exists_optimal_upper
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope (controlledProblem F).record u n ω)
      atTop (𝓝 (u ω))) :
    ∃ σ : HistoryStrategy F, ∀ t h,
      signedPathValue (controlledProblem F) u σ t h =
        signedOptimalValue (controlledProblem F) u t h := by
  obtain ⟨σ, hσ⟩ := controlled_exists_conserving F hF hfin hu K (Or.inr hb)
  exact ⟨σ, conserving_optimal_upper_convergent (controlledProblem F)
    (trajectoryProblem_perfect_recall (strategyKernel F)) hu K hb ht hσ⟩

/-- A6.7 finite-action optimal existence on the book's common full-probability domain. -/
theorem controlled_exists_optimal_on_full_set
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (S : Set (∀ n, X n)) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂(controlledProblem F).path σ t h, ω ∈ S)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω : S, Tendsto (fun n => upperHistoryEnvelope
      (restrictPathProblem (controlledProblem F) S hS hfull).record
        (fun η => u η.val) n ω) atTop (𝓝 (u ω.val))) :
    ∃ σ : HistoryStrategy F, ∀ t h,
      signedPathValue (controlledProblem F) u σ t h =
        signedOptimalValue (controlledProblem F) u t h := by
  obtain ⟨σ, hσ⟩ := controlled_exists_conserving_on_full_set F hF hfin S hS hfull
    hu K (Or.inr hb)
  exact ⟨σ, conserving_optimal_on_full_set (controlledProblem F)
    (trajectoryProblem_perfect_recall (strategyKernel F)) S hS hfull hu K hb ht hσ⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signed finite-horizon verification

Kreps I, Proposition A6.5, p. 497. Once the terminal history determines utility,
conservation and unimprovability both imply optimality. Only one finite uniform
utility bound is required, and terminal utility can have an infinite value on the
other side. The proof uses finite iteration, without an infinite-horizon limit assumption.
-/

namespace Kreps.DynamicChoice

open MeasureTheory
open scoped NNReal

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- A uniform one-sided path-utility bound passes to every conditional strategy value. -/
theorem signedPathValues_one_sided_bound (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    (∀ σ t h, -((K : ℝ) : EReal) ≤ signedPathValue D u σ t h) ∨
      (∀ σ t h, signedPathValue D u σ t h ≤ ((K : ℝ) : EReal)) := by
  rcases hb with hl | hu
  · left
    intro σ t h
    have hv := extendedExpectation_mono (D.path σ t h) hl
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hv
  · right
    intro σ t h
    have hv := extendedExpectation_mono (D.path σ t h) hu
    simpa only [signedPathValue, extendedExpectation_const] using hv

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Once utility is determined, all strategies have the same terminal-history value. -/
theorem signed_terminal_value (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    (σ : P) (h : H T) : signedPathValue D u σ T h = terminal h := by
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  rw [he]
  exact observed_expectation D σ T h terminal

/-- **Proposition A6.5**: a conserving signed strategy is optimal before the terminal date. -/
theorem signed_conserving_optimal_finite (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    {σ : P} (hσ : SignedConserving D u σ) {t : ℕ} (ht : t ≤ T) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  let : Nonempty P := ⟨σ⟩
  have hv : (∀ s k, -((K : ℝ) : EReal) ≤ signedOptimalValue D u s k) ∨
      (∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal)) := by
    rcases signedPathValues_one_sided_bound D u K hb with hl | hu'
    · exact Or.inl fun s k => (hl σ s k).trans (le_iSup (fun π => signedPathValue D u π s k) σ)
    · exact Or.inr fun s k => iSup_le fun π => hu' π s k
  have hT : signedOptimalValue D u T = terminal := by
    funext k
    simp only [signedOptimalValue, signed_terminal_value D u T terminal hu, iSup_const]
  have hi := signed_conservation_iterates D σ (signedOptimalValue D u) K hv hσ (T - t) t h
  rw [Nat.add_sub_of_le ht, hT] at hi
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  unfold signedPathValue
  nth_rw 1 [he]
  exact hi.symm

/-- **Proposition A6.5**: an unimprovable signed strategy is optimal before the terminal date. -/
theorem signed_unimprovable_optimal_finite (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    {σ : P} (hσ : SignedUnimprovable D u σ) {t : ℕ} (ht : t ≤ T) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : (∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k) ∨
      (∀ s k, signedPathValue D u σ s k ≤ ((K : ℝ) : EReal)) := by
    rcases signedPathValues_one_sided_bound D u K hb with hl | hu'
    · exact Or.inl (hl σ)
    · exact Or.inr (hu' σ)
  have hT : signedPathValue D u σ T = terminal :=
    funext (signed_terminal_value D u T terminal hu σ)
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  apply iSup_le
  intro π
  have hi := signed_no_improvement_iterates D π (signedPathValue D u σ) K hv (hσ π) (T - t) t h
  rw [Nat.add_sub_of_le ht, hT] at hi
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  change extendedExpectation (D.path π t h) u ≤ _
  nth_rw 1 [he]
  exact hi

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Action-labelled strategies and transition laws

Kreps I, Appendix 6, pp. 490–495 and 497–501. An action set may depend on the date
and entire partial history. Each action specifies a probability law for the next observed
coordinate. All pure contingent action plans induce feasible-law plans, and conversely
every feasible-law plan has a pure-action implementation. Consequently signed Bellman
and finite-action optimal existence apply directly to these primitives. Coordinates may
record the chosen action together with the subsequent signal, as in the book.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} {H : ℕ → Type*} {P Q : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]

/-- Re-express a conditional decision problem using another type of strategy descriptions. -/
noncomputable def reindexStrategies (D : SignedPathProblem Ω H P) (g : Q → P) :
    SignedPathProblem Ω H Q where
  path := fun σ => D.path (g σ)
  next := fun σ => D.next (g σ)
  path_probability := fun σ => D.path_probability (g σ)
  next_probability := fun σ => D.next_probability (g σ)
  history := D.history
  history_measurable := D.history_measurable
  support := fun σ => D.support (g σ)
  tower := fun σ => D.tower (g σ)

/-- A change of strategy descriptions preserves each induced conditional value. -/
theorem reindexed_path_value (D : SignedPathProblem Ω H P) (g : Q → P)
    (u : Ω → EReal) (σ : Q) (t : ℕ) (h : H t) :
    signedPathValue (reindexStrategies D g) u σ t h = signedPathValue D u (g σ) t h := rfl

/-- Surjective strategy descriptions preserve optimal values, even when unattained. -/
theorem reindexed_optimal_value (D : SignedPathProblem Ω H P) (g : Q → P)
    (hg : Function.Surjective g) (u : Ω → EReal) (t : ℕ) (h : H t) :
    signedOptimalValue (reindexStrategies D g) u t h = signedOptimalValue D u t h := by
  apply le_antisymm
  · exact iSup_le fun σ => le_iSup (fun π => signedPathValue D u π t h) (g σ)
  · apply iSup_le
    intro π
    obtain ⟨σ, rfl⟩ := hg π
    exact le_iSup (fun σ => signedPathValue (reindexStrategies D g) u σ t h) σ

variable [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Conservation depends only on the induced laws, not the strategy description. -/
theorem reindexed_conserving_iff (D : SignedPathProblem Ω H P) (g : Q → P)
    (hg : Function.Surjective g) (u : Ω → EReal) (σ : Q) :
    SignedConserving (reindexStrategies D g) u σ ↔ SignedConserving D u (g σ) := by
  have he t : signedOptimalValue (reindexStrategies D g) u t = signedOptimalValue D u t :=
    funext (reindexed_optimal_value D g hg u t)
  simp only [SignedConserving, he]
  rfl

/-- Surjective strategy descriptions inherit feasible contingent pasting. -/
theorem reindexed_kernelPasting (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    (g : Q → P) (hg : Function.Surjective g) : KernelPasting (reindexStrategies D g) := by
  intro π t c
  obtain ⟨σ, hσ⟩ := hp (g π) t (g ∘ c)
  obtain ⟨τ, hτ⟩ := hg σ
  refine ⟨τ, ?_⟩
  change D.path (g τ) t = _
  rw [hτ, hσ]
  rfl

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)]

/-- A pure strategy specifies a feasible action at each date and partial history. -/
def PureActionStrategy (A : (t : ℕ) → PartialHistory X t → Type*) :=
  (t : ℕ) → (h : PartialHistory X t) → A t h

/-- Feasible next-observation laws are exactly those generated by a feasible action. -/
def feasibleActionLaws {A : (t : ℕ) → PartialHistory X t → Type*}
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (t : ℕ) (h : PartialHistory X t) : Set (Measure (X (t + 1))) := Set.range (L t h)

/-- Every pure contingent action plan determines a feasible-law plan. -/
def actionLawStrategy {A : (t : ℕ) → PartialHistory X t → Type*}
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a)) (σ : PureActionStrategy A) :
    HistoryStrategy (feasibleActionLaws L) :=
  fun t h => ⟨L t h (σ t h), hL t h (σ t h), ⟨σ t h, rfl⟩⟩

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Every feasible-law plan has a simultaneous implementation by pure actions. -/
theorem actionLawStrategy_surjective {A : (t : ℕ) → PartialHistory X t → Type*}
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a)) :
    Function.Surjective (actionLawStrategy L hL) := by
  intro σ
  choose a ha using fun t h => (σ t h).property.2
  refine ⟨a, ?_⟩
  funext t h
  exact Subtype.ext (ha t h)

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Nonempty primitive action sets produce nonempty feasible probability-law sets. -/
theorem feasibleActionLaws_nonempty {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Nonempty (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a)) (t : ℕ) (h : PartialHistory X t) :
    ∃ μ ∈ feasibleActionLaws L t h, IsProbabilityMeasure μ := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (A t h))
  exact ⟨L t h a, ⟨a, rfl⟩, hL t h a⟩

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Finitely many actions generate finitely many feasible transition laws. -/
theorem feasibleActionLaws_finite {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Finite (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (t : ℕ) (h : PartialHistory X t) : (feasibleActionLaws L t h).Finite :=
  Set.finite_range (L t h)

/-- The source's action-labelled formulation, with conditional path laws constructed. -/
noncomputable def actionProblem {A : (t : ℕ) → PartialHistory X t → Type*}
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a)) :
    SignedPathProblem (∀ n, X n) (PartialHistory X) (PureActionStrategy A) :=
  reindexStrategies (controlledProblem (feasibleActionLaws L)) (actionLawStrategy L hL)

/-- Primitive pure-action strategies satisfy contingent path-law pasting. -/
theorem actionProblem_pasting {A : (t : ℕ) → PartialHistory X t → Type*}
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a)) : KernelPasting (actionProblem L hL) :=
  reindexed_kernelPasting _ (controlledProblem_pasting _) _ (actionLawStrategy_surjective L hL)

/-- **Proposition A6.1** for primitive history-dependent actions and probability transitions. -/
theorem action_bellman {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Nonempty (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a))
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : PartialHistory X t) :
    signedOptimalValue (actionProblem L hL) u t h =
      ⨆ π, extendedExpectation ((actionProblem L hL).next π t h)
        (signedOptimalValue (actionProblem L hL) u (t + 1)) := by
  let : Nonempty (PureActionStrategy A) := Pi.instNonempty
  exact bellman_signed (actionProblem L hL) (actionProblem_pasting L hL) hu K hb t h

/-- **Proposition A6.7** optimal existence from finite primitive action sets. -/
theorem action_exists_conserving {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Nonempty (A t h)] [∀ t h, Finite (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a))
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    ∃ σ : PureActionStrategy A, SignedConserving (actionProblem L hL) u σ := by
  obtain ⟨σ, hσ⟩ := controlled_exists_conserving (feasibleActionLaws L)
    (feasibleActionLaws_nonempty L hL) (feasibleActionLaws_finite L) hu K hb
  obtain ⟨τ, hτ⟩ := actionLawStrategy_surjective L hL σ
  refine ⟨τ, (reindexed_conserving_iff _ _ (actionLawStrategy_surjective L hL) u τ).mpr ?_⟩
  rwa [hτ]

/-- **Proposition A6.7** optimal existence from finite primitive action sets. -/
theorem action_exists_optimal_upper {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Nonempty (A t h)] [∀ t h, Finite (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a))
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope (actionProblem L hL).record u n ω)
      atTop (𝓝 (u ω))) :
    ∃ σ : PureActionStrategy A, ∀ t h,
      signedPathValue (actionProblem L hL) u σ t h =
        signedOptimalValue (actionProblem L hL) u t h := by
  obtain ⟨σ, hσ⟩ := controlled_exists_optimal_upper (feasibleActionLaws L)
    (feasibleActionLaws_nonempty L hL) (feasibleActionLaws_finite L) hu K hb ht
  obtain ⟨τ, hτ⟩ := actionLawStrategy_surjective L hL σ
  refine ⟨τ, fun t h => ?_⟩
  change signedPathValue (reindexStrategies _ _) u τ t h = _
  rw [reindexed_path_value, hτ]
  exact (hσ t h).trans (reindexed_optimal_value _ _
    (actionLawStrategy_surjective L hL) u t h).symm

/-- A6.7 preserves the common full-probability qualification for primitive pure actions. -/
theorem action_exists_optimal_on_full_set {A : (t : ℕ) → PartialHistory X t → Type*}
    [∀ t h, Nonempty (A t h)] [∀ t h, Finite (A t h)]
    (L : (t : ℕ) → (h : PartialHistory X t) → A t h → Measure (X (t + 1)))
    (hL : ∀ t h a, IsProbabilityMeasure (L t h a))
    (S : Set (∀ n, X n)) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂(actionProblem L hL).path σ t h, ω ∈ S)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω : S, Tendsto (fun n => upperHistoryEnvelope
      (restrictPathProblem (actionProblem L hL) S hS hfull).record
        (fun η => u η.val) n ω) atTop (𝓝 (u ω.val))) :
    ∃ σ : PureActionStrategy A, ∀ t h,
      signedPathValue (actionProblem L hL) u σ t h =
        signedOptimalValue (actionProblem L hL) u t h := by
  have hf : ∀ σ t h, ∀ᵐ ω ∂(controlledProblem (feasibleActionLaws L)).path σ t h, ω ∈ S := by
    intro σ t h
    obtain ⟨τ, rfl⟩ := actionLawStrategy_surjective L hL σ
    exact hfull τ t h
  obtain ⟨σ, hσ⟩ := controlled_exists_optimal_on_full_set (feasibleActionLaws L)
    (feasibleActionLaws_nonempty L hL) (feasibleActionLaws_finite L) S hS hf hu K hb ht
  obtain ⟨τ, hτ⟩ := actionLawStrategy_surjective L hL σ
  refine ⟨τ, fun t h => ?_⟩
  change signedPathValue (reindexStrategies _ _) u τ t h = _
  rw [reindexed_path_value, hτ]
  exact (hσ t h).trans (reindexed_optimal_value _ _
    (actionLawStrategy_surjective L hL) u t h).symm

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Zero discount and continuation comparisons

Kreps I, Appendix 6, pp. 501 and 503. The initial formulation allows zero discount.
The subsequent claim that original optimality is equivalent to continuation optimality
needs strictly positive discount: after date zero, multiplication by zero erases every
continuation comparison. A bounded two-reward example exposes this endpoint explicitly.
The geometric convergence results remain valid at zero discount.
-/

namespace Kreps.DynamicChoice

/-- Zero discount keeps only the first reward, for every real reward sequence. -/
theorem discountedTotal_zero {Ω : Type*} (r : ℕ → Ω → ℝ) (ω : Ω) :
    discountedTotal 0 r ω = r 0 ω := by
  simp [discountedTotal, zero_pow_eq]

/-- Two complete histories share a zero first reward and differ only in the second reward. -/
def delayedBinaryReward (n : ℕ) (b : Bool) : ℝ := if n = 1 ∧ b = true then 1 else 0

/-- The endpoint example satisfies the source's bounded reward assumption. -/
theorem delayedBinaryReward_bound (n : ℕ) (b : Bool) : ‖delayedBinaryReward n b‖ ≤ 1 := by
  unfold delayedBinaryReward
  split <;> norm_num

/-- Both histories have the same original date-zero discounted utility. -/
theorem delayedBinaryReward_original (b : Bool) :
    discountedTotal 0 delayedBinaryReward b = 0 := by
  rw [discountedTotal_zero]
  simp [delayedBinaryReward]

/-- Their date-one current-unit continuation utilities are strictly ordered. -/
theorem delayedBinaryReward_continuation :
    discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) false <
      discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) true := by
  simp [discountedTotal_zero, delayedBinaryReward]

/-- Original utility maximization does not preserve continuation maximization at zero discount. -/
theorem zero_discount_optimality_counterexample :
    (∀ b, discountedTotal 0 delayedBinaryReward b ≤
      discountedTotal 0 delayedBinaryReward false) ∧
    ¬ (∀ b, discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) b ≤
      discountedTotal 0 (fun n => delayedBinaryReward (n + 1)) false) := by
  constructor
  · intro b
    simp [delayedBinaryReward_original]
  · intro h
    exact (not_le_of_gt delayedBinaryReward_continuation) (h true)

/-- Positive discount preserves continuation comparisons at every date. -/
theorem positive_discount_continuation_order {δ : ℝ} (hδ : 0 < δ) (t : ℕ)
    (past v w : ℝ) :
    past + δ ^ t * v ≤ past + δ ^ t * w ↔ v ≤ w := by
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (pow_pos hδ t)]

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal four-period consumption and savings

Kreps I, Appendix 6, Example 1, p. 486, and its solution on pp. 507–508.
Initial wealth is 1000, the gross interest factor is 1.05 and the utility discount
factor is 0.9. Sequential solvency is equivalent to the present-value budget.
The exact globally optimal consumption plan includes all nonnegative boundary plans
through the negative-infinite extension of logarithmic utility.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

/-- Positive prices enter the global logarithmic allocation condition through expenditure. -/
theorem priced_logAllocation_optimal {I : Type*} [Fintype I] (w p y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k)
    (hscale : ∀ i, w i = k * p i * y i) (x : I → ℝ) (hx : ∀ i, 0 < x i)
    (hbudget : (∑ i, p i * x i) ≤ ∑ i, p i * y i) :
    logAllocationUtility w x ≤ logAllocationUtility w y := by
  have hsum : (∑ i, w i * (Real.log (x i) - Real.log (y i))) ≤
      ∑ i, k * (p i * x i - p i * y i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (log_tangent_bound (hx i) (hy i)) (hw i)
    convert h using 1
    rw [hscale i]
    field_simp [(hy i).ne']
  have hb : k * ((∑ i, p i * x i) - ∑ i, p i * y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hbudget)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold logAllocationUtility
  linarith

/-- The expenditure optimum dominates boundary allocations with negative-infinite utility. -/
theorem priced_extendedLogUtility_optimal {I : Type*} [Fintype I] (w p y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k)
    (hscale : ∀ i, w i = k * p i * y i) (x : I → ℝ)
    (hbudget : (∑ i, p i * x i) ≤ ∑ i, p i * y i) :
    extendedLogUtility w x ≤ extendedLogUtility w y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · simpa [extendedLogUtility, hx, hy] using EReal.coe_le_coe
      (priced_logAllocation_optimal w p y hw hy hk hscale x hx hbudget)
  · simp [extendedLogUtility, hx]

/-- Literal four-date sequential solvency, with interest earned only on savings. -/
def FourDateSolvent (c : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ c 0 ≤ 1000 ∧ c 1 ≤ (21 / 20) * (1000 - c 0) ∧
    c 2 ≤ (21 / 20) * ((21 / 20) * (1000 - c 0) - c 1) ∧
    c 3 ≤ (21 / 20) * ((21 / 20) * ((21 / 20) * (1000 - c 0) - c 1) - c 2)

/-- The literal intertemporal budget in present-value units. -/
noncomputable def fourDateExpenditure (c : Fin 4 → ℝ) : ℝ :=
  ∑ i, (20 / 21 : ℝ) ^ i.val * c i

/-- Sequential solvency is exactly the printed present-value budget, including boundaries. -/
theorem fourDate_budget_iff (c : Fin 4 → ℝ) :
    FourDateSolvent c ↔ (∀ i, 0 ≤ c i) ∧ fourDateExpenditure c ≤ 1000 := by
  have he : fourDateExpenditure c = c 0 + (20 / 21) * c 1 + (400 / 441) * c 2 +
      (8000 / 9261) * c 3 := by
    norm_num [fourDateExpenditure, Fin.sum_univ_succ]
    ring
  rw [he]
  constructor
  · rintro ⟨hn, h0, h1, h2, h3⟩
    exact ⟨hn, by linarith⟩
  · rintro ⟨hn, hb⟩
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    exact ⟨hn, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact optimal consumption: present-value spending is proportional to utility discount. -/
noncomputable def fourDateConsumption (i : Fin 4) : ℝ :=
  (1000000 / 3439) * (189 / 200 : ℝ) ^ i.val

/-- Every date's consumption in the proposed plan is strictly positive. -/
theorem fourDateConsumption_pos (i : Fin 4) : 0 < fourDateConsumption i := by
  unfold fourDateConsumption
  positivity

/-- The candidate spends all initial wealth in present-value units. -/
theorem fourDateConsumption_budget : fourDateExpenditure fourDateConsumption = 1000 := by
  norm_num [fourDateExpenditure, fourDateConsumption, Fin.sum_univ_succ]

/-- The exact plan can be implemented by the literal sequence of savings accounts. -/
theorem fourDateConsumption_solvent : FourDateSolvent fourDateConsumption :=
  (fourDate_budget_iff _).mpr ⟨fun i => (fourDateConsumption_pos i).le,
    fourDateConsumption_budget.le⟩

/-- **Example 1**, pp. 486 and 507: global optimum of the full four-date problem. -/
theorem example_1_consumption_optimal (c : Fin 4 → ℝ) (hc : FourDateSolvent c) :
    extendedLogUtility (fun i : Fin 4 => (9 / 10 : ℝ) ^ i.val) c ≤
      extendedLogUtility (fun i : Fin 4 => (9 / 10 : ℝ) ^ i.val) fourDateConsumption := by
  apply priced_extendedLogUtility_optimal _ (fun i => (20 / 21 : ℝ) ^ i.val)
    fourDateConsumption (fun i => by positivity) fourDateConsumption_pos
    (k := 3439 / 1000000) (by norm_num)
  · intro i
    fin_cases i <;> norm_num [fourDateConsumption]
  · change fourDateExpenditure c ≤ fourDateExpenditure fourDateConsumption
    rw [fourDateConsumption_budget]
    exact ((fourDate_budget_iff c).mp hc).2

/-- The two-period logarithmic Bellman objective, with the feasible boundary retained. -/
noncomputable def logSavingsObjective (β R wealth consume : ℝ) : EReal :=
  extendedLogUtility ![1, β] ![consume, R * (wealth - consume)]

/-- A global Bellman maximizer, valid for every positive continuation coefficient and return. -/
theorem logSavingsObjective_maximum {β R wealth : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hw : 0 < wealth) (consume : ℝ) :
    logSavingsObjective β R wealth consume ≤
      logSavingsObjective β R wealth (wealth / (1 + β)) := by
  have hd : 0 < 1 + β := by linarith
  have hs : wealth - wealth / (1 + β) = β * wealth / (1 + β) := by
    field_simp
    ring
  apply priced_extendedLogUtility_optimal ![1, β] ![1, 1 / R]
    ![wealth / (1 + β), R * (wealth - wealth / (1 + β))]
    (by intro i; fin_cases i <;> simp [hβ.le])
    (by
      intro i
      fin_cases i <;> dsimp
      · exact div_pos hw hd
      · rw [hs]; positivity)
    (k := (1 + β) / wealth) (by positivity)
  · intro i
    fin_cases i <;> dsimp
    · field_simp
    · rw [hs]; field_simp
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linarith

/-- The penultimate-date choice printed on p. 508 is globally optimal, not merely stationary. -/
theorem example_1_date_two {wealth : ℝ} (hw : 0 < wealth) (consume : ℝ) :
    logSavingsObjective (9 / 10) (21 / 20) wealth consume ≤
      logSavingsObjective (9 / 10) (21 / 20) wealth (wealth / (19 / 10)) := by
  convert logSavingsObjective_maximum (β := 9 / 10) (R := 21 / 20)
    (by norm_num) (by norm_num) hw consume using 1
  norm_num

/-- The wealth-independent constant produced by one logarithmic Bellman step. -/
noncomputable def logSavingsConstant (β R : ℝ) : ℝ :=
  Real.log (1 / (1 + β)) + β * Real.log (R * β / (1 + β))

/-- The maximized Bellman objective is affine in log wealth, with its exact constant. -/
theorem logSavingsObjective_value {β R wealth : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hw : 0 < wealth) :
    logSavingsObjective β R wealth (wealth / (1 + β)) =
      (((1 + β) * Real.log wealth + logSavingsConstant β R : ℝ) : EReal) := by
  have hd : 0 < 1 + β := by linarith
  have hs : R * (wealth - wealth / (1 + β)) = wealth * (R * β / (1 + β)) := by
    field_simp
    ring
  have hp : ∀ i : Fin 2, 0 < (![wealth / (1 + β),
      R * (wealth - wealth / (1 + β))] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> dsimp
    · positivity
    · rw [hs]; positivity
  simp only [logSavingsObjective, extendedLogUtility, ite_eq_left hp, logAllocationUtility,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  congr 1
  rw [hs, show wealth / (1 + β) = wealth * (1 / (1 + β)) by ring,
    Real.log_mul hw.ne' (ne_of_gt (by positivity : 0 < 1 / (1 + β))),
    Real.log_mul hw.ne' (ne_of_gt (by positivity : 0 < R * β / (1 + β)))]
  unfold logSavingsConstant
  ring

/-- An affine logarithmic continuation value, extended to negative infinity at zero wealth. -/
noncomputable def logAffineValue (A K wealth : ℝ) : EReal :=
  if 0 < wealth then ((A * Real.log wealth + K : ℝ) : EReal) else ⊥

/-- Discounting an affine logarithmic continuation gives the two-consumption objective. -/
theorem logAffine_bellman_identity {δ : ℝ} (hδ : 0 < δ) (A K R wealth consume : ℝ) :
    logAffineValue 1 0 consume + (δ : EReal) * logAffineValue A K (R * (wealth - consume)) =
      logSavingsObjective (δ * A) R wealth consume + ((δ * K : ℝ) : EReal) := by
  have hδ' : (0 : EReal) < δ := EReal.coe_pos.mpr hδ
  by_cases hc : 0 < consume <;> by_cases hs : 0 < R * (wealth - consume)
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, logAllocationUtility, Fin.sum_univ_two, ← EReal.coe_mul, ← EReal.coe_add]
    ring
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, EReal.mul_bot_of_pos hδ']
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs]
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, EReal.mul_bot_of_pos hδ']

/-- Coefficient on log wealth with `n + 1` dates of consumption remaining. -/
noncomputable def finiteSavingsWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + (9 / 10) * finiteSavingsWeight n

/-- Exact wealth-independent constants obtained by backward induction. -/
noncomputable def finiteSavingsConstant : ℕ → ℝ
  | 0 => 0
  | n + 1 => logSavingsConstant ((9 / 10) * finiteSavingsWeight n) (21 / 20) +
      (9 / 10) * finiteSavingsConstant n

/-- The value function for any remaining finite number of dates in Example 1. -/
noncomputable def finiteSavingsValue (n : ℕ) (wealth : ℝ) : EReal :=
  logAffineValue (finiteSavingsWeight n) (finiteSavingsConstant n) wealth

/-- Each backward value coefficient is positive. -/
theorem finiteSavingsWeight_pos (n : ℕ) : 0 < finiteSavingsWeight n := by
  induction n with
  | zero => norm_num [finiteSavingsWeight]
  | succ n ih => simp only [finiteSavingsWeight]; positivity

/-- The value at the last date is the logarithm of all remaining wealth. -/
theorem finiteSavingsValue_terminal (wealth : ℝ) :
    finiteSavingsValue 0 wealth = logAffineValue 1 0 wealth := rfl

/-- Every backward step attains the claimed value at its explicit consumption fraction. -/
theorem finiteSavings_step_attained (n : ℕ) {wealth : ℝ} (hw : 0 < wealth) :
    logAffineValue 1 0 (wealth / finiteSavingsWeight (n + 1)) +
      ((9 / 10 : ℝ) : EReal) * finiteSavingsValue n
        ((21 / 20) * (wealth - wealth / finiteSavingsWeight (n + 1))) =
      finiteSavingsValue (n + 1) wealth := by
  change logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) *
    logAffineValue _ _ _ = _
  rw [logAffine_bellman_identity (by norm_num)]
  have hβ : 0 < (9 / 10 : ℝ) * finiteSavingsWeight n := by
    exact mul_pos (by norm_num) (finiteSavingsWeight_pos n)
  rw [finiteSavingsWeight, logSavingsObjective_value hβ (by norm_num) hw]
  simp only [finiteSavingsValue, logAffineValue, ite_eq_left hw, finiteSavingsWeight,
    finiteSavingsConstant, ← EReal.coe_add]
  congr 1
  ring

/-- No feasible or boundary action improves on the explicit backward-induction choice. -/
theorem finiteSavings_step_maximum (n : ℕ) {wealth : ℝ} (hw : 0 < wealth)
    (consume : ℝ) :
    logAffineValue 1 0 consume + ((9 / 10 : ℝ) : EReal) *
      finiteSavingsValue n ((21 / 20) * (wealth - consume)) ≤
        finiteSavingsValue (n + 1) wealth := by
  rw [← finiteSavings_step_attained n hw]
  change logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) * logAffineValue _ _ _ ≤
    logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) * logAffineValue _ _ _
  rw [logAffine_bellman_identity (by norm_num), logAffine_bellman_identity (by norm_num)]
  exact add_le_add (logSavingsObjective_maximum
    (mul_pos (by norm_num) (finiteSavingsWeight_pos n)) (by norm_num) hw consume) le_rfl

/-- The backward-induction consumption fraction is feasible at every positive wealth. -/
theorem finiteSavings_choice_feasible (n : ℕ) {wealth : ℝ} (hw : 0 < wealth) :
    0 < wealth / finiteSavingsWeight (n + 1) ∧
      wealth / finiteSavingsWeight (n + 1) < wealth := by
  have hβ : 0 < (9 / 10 : ℝ) * finiteSavingsWeight n :=
    mul_pos (by norm_num) (finiteSavingsWeight_pos n)
  have hd : 0 < finiteSavingsWeight (n + 1) := finiteSavingsWeight_pos _
  refine ⟨div_pos hw hd, (div_lt_iff₀ hd).mpr ?_⟩
  rw [finiteSavingsWeight]
  nlinarith

/-- Exact Bellman equation over all feasible consumptions, including zero wealth. -/
theorem finiteSavings_bellman (n : ℕ) {wealth : ℝ} (hw : 0 ≤ wealth) :
    finiteSavingsValue (n + 1) wealth =
      ⨆ consume : ℝ, ⨆ (_ : 0 ≤ consume ∧ consume ≤ wealth),
        logAffineValue 1 0 consume + ((9 / 10 : ℝ) : EReal) *
          finiteSavingsValue n ((21 / 20) * (wealth - consume)) := by
  rcases hw.eq_or_lt with he | hp
  · subst wealth
    apply le_antisymm
    · simp [finiteSavingsValue, logAffineValue]
    · apply iSup_le
      intro consume
      apply iSup_le
      rintro ⟨hc, hc'⟩
      have he : consume = 0 := le_antisymm hc' hc
      subst consume
      norm_num [finiteSavingsValue, logAffineValue]
  · apply le_antisymm
    · obtain ⟨hc, hc'⟩ := finiteSavings_choice_feasible n hp
      rw [← finiteSavings_step_attained n hp]
      exact le_iSup_of_le (wealth / finiteSavingsWeight (n + 1))
        (le_iSup_of_le ⟨hc.le, hc'.le⟩ le_rfl)
    · exact iSup_le fun consume => iSup_le fun _ => finiteSavings_step_maximum n hp consume

/-- The four backward consumption fractions are exactly those of the source example. -/
theorem example_1_backward_weights :
    finiteSavingsWeight 0 = 1 ∧ finiteSavingsWeight 1 = 19 / 10 ∧
      finiteSavingsWeight 2 = 271 / 100 ∧ finiteSavingsWeight 3 = 3439 / 1000 := by
  norm_num [finiteSavingsWeight]

/-- Consuming all wealth is optimal at the last date, including zero wealth. -/
theorem finiteSavings_terminal_maximum {wealth consume : ℝ} (hcw : consume ≤ wealth) :
    logAffineValue 1 0 consume ≤ finiteSavingsValue 0 wealth := by
  rw [finiteSavingsValue_terminal]
  by_cases hp : 0 < consume
  · have hw : 0 < wealth := hp.trans_le hcw
    simpa only [logAffineValue, ite_eq_left hp, ite_eq_left hw, one_mul, add_zero] using
      EReal.coe_le_coe (Real.log_le_log hp hcw)
  · simp [logAffineValue, hp]

/-- The four actual account balances immediately before consumption in the optimal plan. -/
noncomputable def fourDateWealth : Fin 4 → ℝ :=
  ![1000,
    (21 / 20) * (1000 - fourDateConsumption 0),
    (21 / 20) * ((21 / 20) * (1000 - fourDateConsumption 0) - fourDateConsumption 1),
    (21 / 20) * ((21 / 20) * ((21 / 20) * (1000 - fourDateConsumption 0) -
      fourDateConsumption 1) - fourDateConsumption 2)]

/-- The globally optimal four-date plan coincides with every backward-induction prescription. -/
theorem fourDateConsumption_backward (i : Fin 4) :
    fourDateConsumption i = fourDateWealth i / finiteSavingsWeight (3 - i.val) := by
  fin_cases i <;> norm_num [fourDateConsumption, fourDateWealth, finiteSavingsWeight]

/-- The displayed penultimate value formula on p. 508, with the exact printed constant. -/
theorem example_1_date_two_value {wealth : ℝ} (hw : 0 < wealth) :
    finiteSavingsValue 1 wealth =
      (((19 / 10) * Real.log wealth + Real.log (10 / 19) +
        (9 / 10) * Real.log (189 / 380) : ℝ) : EReal) := by
  simp only [finiteSavingsValue, finiteSavingsWeight, finiteSavingsConstant,
    logSavingsConstant, logAffineValue, ite_eq_left hw]
  norm_num
  ac_rfl

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Square-root savings: exact Bellman coefficients

Kreps I, Chapter 7, pp. 150–151, and Appendix 6, pp. 521–523. This module proves
the global one-period maximum and the exact convergence of the scalar value iteration
for discount 0.9 and equiprobable returns 1.05 and 1.12. `ContingentSavings` supplies
the full contingent-strategy comparison and `BinaryPathLaw` its infinite path-law bridge.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology BigOperators

/-- Cauchy's inequality bounds the square-root Bellman objective on the entire feasible interval. -/
theorem sqrtSavings_upper_bound {b wealth consume : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ consume) (hcw : consume ≤ wealth) :
    Real.sqrt consume + b * Real.sqrt (wealth - consume) ≤
      Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by
  have hw : 0 ≤ wealth := hc.trans hcw
  have hs : 0 ≤ wealth - consume := sub_nonneg.mpr hcw
  have hx := Real.sq_sqrt hc
  have hy := Real.sq_sqrt hs
  have hz := Real.sq_sqrt hw
  have hq := Real.sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2)
  have hvar := sq_nonneg (b * Real.sqrt consume - Real.sqrt (wealth - consume))
  have ht : 0 ≤ Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by positivity
  have ho : 0 ≤ Real.sqrt consume + b * Real.sqrt (wealth - consume) := by positivity
  have he : (Real.sqrt (1 + b ^ 2) * Real.sqrt wealth) ^ 2 = (1 + b ^ 2) * wealth := by
    rw [mul_pow, hq, hz]
  nlinarith

/-- The candidate saving fraction is the squared continuation weight times consumption. -/
theorem sqrtSavings_saving_identity (b wealth : ℝ) :
    wealth - wealth / (1 + b ^ 2) = b ^ 2 * (wealth / (1 + b ^ 2)) := by
  have hd : 1 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The global square-root bound is attained at the exact printed consumption fraction. -/
theorem sqrtSavings_attained {b wealth : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ wealth) :
    Real.sqrt (wealth / (1 + b ^ 2)) + b * Real.sqrt (wealth - wealth / (1 + b ^ 2)) =
      Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by
  have hd : 0 < 1 + b ^ 2 := by positivity
  have hc : 0 ≤ wealth / (1 + b ^ 2) := div_nonneg hw hd.le
  have hs : 0 ≤ wealth - wealth / (1 + b ^ 2) := by
    rw [sqrtSavings_saving_identity]; positivity
  have he : Real.sqrt (wealth - wealth / (1 + b ^ 2)) =
      b * Real.sqrt (wealth / (1 + b ^ 2)) := by
    rw [sqrtSavings_saving_identity, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have hx := Real.sq_sqrt hc
  have hy := Real.sq_sqrt hs
  have hz := Real.sq_sqrt hw
  have hq := Real.sq_sqrt hd.le
  have ht : 0 ≤ Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by positivity
  have ho : 0 ≤ Real.sqrt (wealth / (1 + b ^ 2)) +
      b * Real.sqrt (wealth - wealth / (1 + b ^ 2)) := by positivity
  have hsquare : (Real.sqrt (1 + b ^ 2) * Real.sqrt wealth) ^ 2 =
      (1 + b ^ 2) * wealth := by rw [mul_pow, hq, hz]
  nlinarith

/-- The exact fair-coin discounted mean square-root return. -/
noncomputable def sqrtReturnCoefficient : ℝ :=
  (9 / 20) * (Real.sqrt (21 / 20) + Real.sqrt (28 / 25))

/-- Both literal interest realizations give a strictly positive coefficient below one. -/
theorem sqrtReturnCoefficient_bounds : 0 < sqrtReturnCoefficient ∧ sqrtReturnCoefficient < 1 := by
  have h₁ : 0 < Real.sqrt (21 / 20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h₂ : 0 < Real.sqrt (28 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have u₁ : Real.sqrt (21 / 20 : ℝ) ≤ 21 / 20 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have u₂ : Real.sqrt (28 / 25 : ℝ) ≤ 28 / 25 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  unfold sqrtReturnCoefficient
  constructor <;> nlinarith

/-- Literal next-period values reduce to the scalar square-root Bellman objective. -/
theorem sqrtSavings_fair_return (C wealth consume : ℝ) :
    Real.sqrt consume + (9 / 10) *
      ((1 / 2) * (C * Real.sqrt ((21 / 20) * (wealth - consume))) +
        (1 / 2) * (C * Real.sqrt ((28 / 25) * (wealth - consume)))) =
      Real.sqrt consume + (sqrtReturnCoefficient * C) * Real.sqrt (wealth - consume) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 20),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 28 / 25)]
  unfold sqrtReturnCoefficient
  ring

/-- Scalar coefficients obtained by the book's finite-horizon value iteration from zero. -/
noncomputable def sqrtSavingsCoefficient : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.sqrt (1 + sqrtReturnCoefficient ^ 2 * sqrtSavingsCoefficient n ^ 2)

/-- Every finite-horizon scalar coefficient is nonnegative. -/
theorem sqrtSavingsCoefficient_nonneg (n : ℕ) : 0 ≤ sqrtSavingsCoefficient n := by
  cases n with
  | zero => simp [sqrtSavingsCoefficient]
  | succ n => exact Real.sqrt_nonneg _

/-- Squared Bellman coefficients equal a finite geometric sum exactly. -/
theorem sqrtSavingsCoefficient_sq (n : ℕ) :
    sqrtSavingsCoefficient n ^ 2 = ∑ i ∈ Finset.range n, (sqrtReturnCoefficient ^ 2) ^ i := by
  induction n with
  | zero => simp [sqrtSavingsCoefficient]
  | succ n ih =>
      rw [sqrtSavingsCoefficient, Real.sq_sqrt (by positivity), ih]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      ring

/-- The exact finite limit of the value coefficients. -/
noncomputable def sqrtSavingsLimit : ℝ := Real.sqrt (1 / (1 - sqrtReturnCoefficient ^ 2))

/-- The scalar value iteration converges to the exact finite square-root constant. -/
theorem sqrtSavingsCoefficient_converges :
    Tendsto sqrtSavingsCoefficient atTop (𝓝 sqrtSavingsLimit) := by
  have hk := sqrtReturnCoefficient_bounds
  have hq : sqrtReturnCoefficient ^ 2 < 1 := by nlinarith
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg sqrtReturnCoefficient) hq).tendsto_sum_nat
  have he : sqrtSavingsCoefficient = fun n =>
      Real.sqrt (∑ i ∈ Finset.range n, (sqrtReturnCoefficient ^ 2) ^ i) := by
    funext n
    rw [← sqrtSavingsCoefficient_sq, Real.sqrt_sq (sqrtSavingsCoefficient_nonneg n)]
  rw [he]
  simpa only [sqrtSavingsLimit, one_div, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

/-- The exact constant fraction of wealth prescribed for current consumption. -/
noncomputable def sqrtSavingsFraction : ℝ := 1 - sqrtReturnCoefficient ^ 2

/-- The exact consumption fraction lies strictly between zero and one. -/
theorem sqrtSavingsFraction_bounds : 0 < sqrtSavingsFraction ∧ sqrtSavingsFraction < 1 := by
  have hk := sqrtReturnCoefficient_bounds
  unfold sqrtSavingsFraction
  constructor <;> nlinarith

/-- The limiting value coefficient is positive and its squared reciprocal is the fraction. -/
theorem sqrtSavingsLimit_characterization : 0 < sqrtSavingsLimit ∧
    sqrtSavingsLimit ^ 2 * sqrtSavingsFraction = 1 := by
  have hf := sqrtSavingsFraction_bounds.1
  constructor
  · exact Real.sqrt_pos.mpr (div_pos (by norm_num) hf)
  · change Real.sqrt (1 / sqrtSavingsFraction) ^ 2 * sqrtSavingsFraction = 1
    rw [Real.sq_sqrt (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1) hf))]
    field_simp

/-- The exact limiting coefficient solves the scalar Bellman fixed-point equation. -/
theorem sqrtSavingsLimit_fixed :
    Real.sqrt (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) = sqrtSavingsLimit := by
  have hc := sqrtSavingsLimit_characterization
  have he : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 = sqrtSavingsLimit ^ 2 := by
    have h := hc.2
    unfold sqrtSavingsFraction at h
    nlinarith
  rw [he, Real.sqrt_sq hc.1.le]

/-- The limiting Bellman maximizer consumes the exact fixed fraction of current wealth. -/
theorem sqrtSavings_fraction_identity (wealth : ℝ) :
    wealth / (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) =
      sqrtSavingsFraction * wealth := by
  have hc := sqrtSavingsLimit_characterization
  have hd : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 ≠ 0 := by positivity
  apply (div_eq_iff hd).mpr
  have he : sqrtSavingsFraction * (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) = 1 := by
    have hs : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 = sqrtSavingsLimit ^ 2 := by
      have h := hc.2
      unfold sqrtSavingsFraction at h
      nlinarith
    rw [hs, mul_comm, hc.2]
  calc
    wealth = wealth * 1 := by ring
    _ = wealth * (sqrtSavingsFraction *
        (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2)) := by rw [he]
    _ = _ := by ring

/-- The candidate value globally dominates every feasible one-period consumption choice. -/
theorem sqrtSavings_bellman_bound {wealth consume : ℝ} (hc : 0 ≤ consume)
    (hcw : consume ≤ wealth) :
    Real.sqrt consume + (9 / 10) *
      ((1 / 2) * (sqrtSavingsLimit * Real.sqrt ((21 / 20) * (wealth - consume))) +
        (1 / 2) * (sqrtSavingsLimit * Real.sqrt ((28 / 25) * (wealth - consume)))) ≤
      sqrtSavingsLimit * Real.sqrt wealth := by
  rw [sqrtSavings_fair_return]
  simpa only [sqrtSavingsLimit_fixed] using sqrtSavings_upper_bound
    (mul_nonneg sqrtReturnCoefficient_bounds.1.le sqrtSavingsLimit_characterization.1.le) hc hcw

/-- The fixed-fraction action attains the limiting Bellman bound, including zero wealth. -/
theorem sqrtSavings_bellman_attained {wealth : ℝ} (hw : 0 ≤ wealth) :
    Real.sqrt (sqrtSavingsFraction * wealth) + (9 / 10) *
      ((1 / 2) * (sqrtSavingsLimit *
        Real.sqrt ((21 / 20) * (wealth - sqrtSavingsFraction * wealth))) +
      (1 / 2) * (sqrtSavingsLimit *
        Real.sqrt ((28 / 25) * (wealth - sqrtSavingsFraction * wealth)))) =
      sqrtSavingsLimit * Real.sqrt wealth := by
  rw [sqrtSavings_fair_return, ← sqrtSavings_fraction_identity]
  simpa only [sqrtSavingsLimit_fixed] using sqrtSavings_attained
    (mul_nonneg sqrtReturnCoefficient_bounds.1.le sqrtSavingsLimit_characterization.1.le) hw

/-- Rational bounds certify the square-root return coefficient used in the printed decimals. -/
theorem sqrtReturnCoefficient_decimal_bounds :
    (9373480204597 / 10000000000000 : ℝ) < sqrtReturnCoefficient ∧
      sqrtReturnCoefficient < 9373480204599 / 10000000000000 := by
  have hs₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21 / 20)
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 28 / 25)
  have hn₁ := Real.sqrt_nonneg (21 / 20 : ℝ)
  have hn₂ := Real.sqrt_nonneg (28 / 25 : ℝ)
  have hl₁ : (10246950765959 / 10000000000000 : ℝ) < Real.sqrt (21 / 20) := by nlinarith
  have hu₁ : Real.sqrt (21 / 20 : ℝ) < 10246950765960 / 10000000000000 := by nlinarith
  have hl₂ : (10583005244258 / 10000000000000 : ℝ) < Real.sqrt (28 / 25) := by nlinarith
  have hu₂ : Real.sqrt (28 / 25 : ℝ) < 10583005244259 / 10000000000000 := by nlinarith
  unfold sqrtReturnCoefficient
  constructor <;> linarith

/-- The printed 12.137869 percent consumption share is certified by rational bounds. -/
theorem sqrtSavingsFraction_decimal_bounds :
    (121378685 / 1000000000 : ℝ) < sqrtSavingsFraction ∧
      sqrtSavingsFraction < 121378695 / 1000000000 := by
  have hk := sqrtReturnCoefficient_decimal_bounds
  unfold sqrtSavingsFraction
  constructor <;> nlinarith

/-- The printed value coefficient 2.87030984 is certified to its displayed precision. -/
theorem sqrtSavingsLimit_decimal_bounds :
    (2870309835 / 1000000000 : ℝ) < sqrtSavingsLimit ∧
      sqrtSavingsLimit < 2870309845 / 1000000000 := by
  have hk := sqrtReturnCoefficient_decimal_bounds
  have hc := sqrtSavingsLimit_characterization
  have hf : (121378688539 / 1000000000000 : ℝ) < sqrtSavingsFraction ∧
      sqrtSavingsFraction < 121378688541 / 1000000000000 := by
    unfold sqrtSavingsFraction
    constructor <;> nlinarith
  have h₁ := mul_nonneg (sq_nonneg sqrtSavingsLimit) (sub_nonneg.mpr hf.1.le)
  have h₂ := mul_nonneg (sq_nonneg sqrtSavingsLimit) (sub_nonneg.mpr hf.2.le)
  constructor <;> nlinarith

/-- The literal finite-horizon Bellman iteration has the claimed square-root value function. -/
theorem sqrtSavings_finite_bellman (n : ℕ) {wealth : ℝ} (hw : 0 ≤ wealth) :
    ((sqrtSavingsCoefficient (n + 1) * Real.sqrt wealth : ℝ) : EReal) =
      ⨆ consume : ℝ, ⨆ (_ : 0 ≤ consume ∧ consume ≤ wealth),
        ((Real.sqrt consume + (9 / 10) *
          ((1 / 2) * (sqrtSavingsCoefficient n * Real.sqrt ((21 / 20) * (wealth - consume))) +
            (1 / 2) * (sqrtSavingsCoefficient n *
              Real.sqrt ((28 / 25) * (wealth - consume)))) : ℝ) : EReal) := by
  let b := sqrtReturnCoefficient * sqrtSavingsCoefficient n
  have hb : 0 ≤ b := mul_nonneg sqrtReturnCoefficient_bounds.1.le
    (sqrtSavingsCoefficient_nonneg n)
  have he : Real.sqrt (1 + b ^ 2) = sqrtSavingsCoefficient (n + 1) := by
    simp only [b, mul_pow, sqrtSavingsCoefficient]
  apply le_antisymm
  · have hd : 0 < 1 + b ^ 2 := by positivity
    have hc : 0 ≤ wealth / (1 + b ^ 2) := div_nonneg hw hd.le
    have hcw : wealth / (1 + b ^ 2) ≤ wealth := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg hw (sq_nonneg b)]
    apply le_iSup_of_le (wealth / (1 + b ^ 2))
    apply le_iSup_of_le ⟨hc, hcw⟩
    rw [sqrtSavings_fair_return]
    change ((sqrtSavingsCoefficient (n + 1) * Real.sqrt wealth : ℝ) : EReal) ≤
      ((Real.sqrt (wealth / (1 + b ^ 2)) + b *
        Real.sqrt (wealth - wealth / (1 + b ^ 2)) : ℝ) : EReal)
    rw [sqrtSavings_attained hb hw, he]
  · apply iSup_le
    intro consume
    apply iSup_le
    rintro ⟨hc, hcw⟩
    rw [sqrtSavings_fair_return]
    exact EReal.coe_le_coe (by simpa only [he] using sqrtSavings_upper_bound hb hc hcw)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fair binary histories and finite expectation identities

Kreps I, Appendix 6, Example 2, pp. 486 and 521–523. Histories record every observed
return, with the most recent signal first. Repeated fair branching defines the exact
expectation at every finite future date. The telescoping value bound applies to arbitrary
history-dependent rewards and candidate values, without stationarity of the policy.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology BigOperators

/-- Expected value after `n` independent fair binary observations, starting at history `h`. -/
noncomputable def binaryExpectation : ℕ → (List Bool → ℝ) → List Bool → ℝ
  | 0, f, h => f h
  | n + 1, f, h => (binaryExpectation n f (false :: h) +
      binaryExpectation n f (true :: h)) / 2

/-- Fair binary expectation preserves constants at every horizon. -/
theorem binaryExpectation_const (n : ℕ) (c : ℝ) (h : List Bool) :
    binaryExpectation n (fun _ => c) h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Finite binary expectation is additive. -/
theorem binaryExpectation_add (n : ℕ) (f g : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => f k + g k) h =
      binaryExpectation n f h + binaryExpectation n g h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Multiplication by a real constant commutes with binary expectation. -/
theorem binaryExpectation_mul (n : ℕ) (c : ℝ) (f : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => c * f k) h = c * binaryExpectation n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]; ring

/-- Pointwise order is preserved by every finite sequence of fair observations. -/
theorem binaryExpectation_mono (n : ℕ) {f g : List Bool → ℝ} (hfg : ∀ h, f h ≤ g h)
    (h : List Bool) : binaryExpectation n f h ≤ binaryExpectation n g h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
      simp only [binaryExpectation]
      linarith [ih (false :: h), ih (true :: h)]

/-- Nonnegative rewards have nonnegative finite expected values. -/
theorem binaryExpectation_nonneg (n : ℕ) {f : List Bool → ℝ} (hf : ∀ h, 0 ≤ f h)
    (h : List Bool) : 0 ≤ binaryExpectation n f h := by
  simpa only [binaryExpectation_const] using binaryExpectation_mono n hf h

/-- The final fair observation may be integrated after all preceding observations. -/
theorem binaryExpectation_succ_end (n : ℕ) (f : List Bool → ℝ) (h : List Bool) :
    binaryExpectation n (fun k => (f (false :: k) + f (true :: k)) / 2) h =
      binaryExpectation (n + 1) f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [binaryExpectation, ih]

/-- Expected utility received before a finite horizon. -/
noncomputable def binaryDiscountedTruncation (δ : ℝ) (r : List Bool → ℝ)
    (N : ℕ) (h : List Bool) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * binaryExpectation n r h

/-- A one-period Bellman bound survives taking any finite preceding expectation. -/
theorem binaryExpectation_bellman_bound (δ : ℝ) (r V : List Bool → ℝ)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (n : ℕ) (h : List Bool) :
    binaryExpectation n r h + δ * binaryExpectation (n + 1) V h ≤ binaryExpectation n V h := by
  have he := binaryExpectation_mono n hb h
  simpa only [binaryExpectation_add, binaryExpectation_mul, binaryExpectation_succ_end] using he

/-- Finite expected rewards plus the remaining discounted value never exceed the initial value. -/
theorem binaryDiscountedTruncation_bound {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (N : ℕ) (h : List Bool) :
    binaryDiscountedTruncation δ r N h + δ ^ N * binaryExpectation N V h ≤ V h := by
  induction N with
  | zero => simp [binaryDiscountedTruncation, binaryExpectation]
  | succ N ih =>
      have he := mul_le_mul_of_nonneg_left (binaryExpectation_bellman_bound δ r V hb N h)
        (pow_nonneg hδ N)
      simp only [binaryDiscountedTruncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

/-- A nonnegative candidate value bounds total finite expected rewards. -/
theorem binaryDiscountedTruncation_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (N : ℕ) (h : List Bool) : binaryDiscountedTruncation δ r N h ≤ V h := by
  have ht := binaryDiscountedTruncation_bound hδ r V hb N h
  have hn := mul_nonneg (pow_nonneg hδ N) (binaryExpectation_nonneg N hV h)
  linarith

/-- The Bellman bound proves summability of nonnegative expected rewards for every history. -/
theorem binary_rewards_summable {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (h : List Bool) : Summable (fun n => δ ^ n * binaryExpectation n r h) :=
  summable_of_sum_range_le
    (fun n => mul_nonneg (pow_nonneg hδ n) (binaryExpectation_nonneg n hr h))
    (fun N => binaryDiscountedTruncation_le hδ r V hV hb N h)

/-- Every feasible contingent reward process satisfies the infinite expected-utility bound. -/
theorem binary_total_reward_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : List Bool → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * ((V (false :: h) + V (true :: h)) / 2) ≤ V h)
    (h : List Bool) : (∑' n, δ ^ n * binaryExpectation n r h) ≤ V h :=
  (binary_rewards_summable hδ r V hr hV hb h).tsum_le_of_sum_range_le
    (fun N => binaryDiscountedTruncation_le hδ r V hV hb N h)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Arbitrary contingent savings plans on the return tree

Kreps I, Chapter 7, pp. 150–151, and Appendix 6, pp. 521–523. A plan assigns wealth
and consumption after every finite return history, subject only to nonnegative saving
and the literal law of motion. Binary expectation represents the independent fair return
draws. The value bound covers every such contingent plan, not only stationary plans.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

/-- The two literal gross returns: 1.05 and 1.12. -/
noncomputable def savingsReturn (b : Bool) : ℝ := if b then 28 / 25 else 21 / 20

/-- A feasible pure contingent consumption plan and its history-dependent account balances. -/
structure ContingentSavingsPlan where
  wealth : List Bool → ℝ
  consumption : List Bool → ℝ
  wealth_nonneg : ∀ h, 0 ≤ wealth h
  consumption_nonneg : ∀ h, 0 ≤ consumption h
  consumption_le : ∀ h, consumption h ≤ wealth h
  next_wealth : ∀ b h, wealth (b :: h) = savingsReturn b * (wealth h - consumption h)

/-- Expected lifetime utility, summing the exact finite-date fair-return expectations. -/
noncomputable def contingentSavingsValue (P : ContingentSavingsPlan) (h : List Bool) : ℝ :=
  ∑' n, (9 / 10 : ℝ) ^ n * binaryExpectation n (fun k => Real.sqrt (P.consumption k)) h

/-- The candidate value bounds every one-period deviation under the literal laws of motion. -/
theorem contingentSavings_bellman_bound (P : ContingentSavingsPlan) (h : List Bool) :
    Real.sqrt (P.consumption h) + (9 / 10) *
      ((sqrtSavingsLimit * Real.sqrt (P.wealth (false :: h)) +
        sqrtSavingsLimit * Real.sqrt (P.wealth (true :: h))) / 2) ≤
      sqrtSavingsLimit * Real.sqrt (P.wealth h) := by
  rw [P.next_wealth, P.next_wealth]
  simp only [savingsReturn, Bool.false_eq_true, ite_false, ite_true]
  convert sqrtSavings_bellman_bound (P.consumption_nonneg h) (P.consumption_le h) using 1
  ring

/-- Every feasible contingent plan has summable expected discounted utility. -/
theorem contingentSavings_summable (P : ContingentSavingsPlan) (h : List Bool) :
    Summable (fun n => (9 / 10 : ℝ) ^ n *
      binaryExpectation n (fun k => Real.sqrt (P.consumption k)) h) :=
  binary_rewards_summable (by norm_num) _
    (fun k => sqrtSavingsLimit * Real.sqrt (P.wealth k))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg sqrtSavingsLimit_characterization.1.le (Real.sqrt_nonneg _))
    (contingentSavings_bellman_bound P) h

/-- The exact limiting Bellman value bounds every feasible history-dependent plan. -/
theorem contingentSavings_value_bound (P : ContingentSavingsPlan) (h : List Bool) :
    contingentSavingsValue P h ≤ sqrtSavingsLimit * Real.sqrt (P.wealth h) :=
  binary_total_reward_le (by norm_num) _ (fun k => sqrtSavingsLimit * Real.sqrt (P.wealth k))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg sqrtSavingsLimit_characterization.1.le (Real.sqrt_nonneg _))
    (contingentSavings_bellman_bound P) h

/-- Account balances generated recursively by the fixed-fraction savings policy. -/
noncomputable def fixedFractionWealth (initial : ℝ) : List Bool → ℝ
  | [] => initial
  | b :: h => savingsReturn b * ((1 - sqrtSavingsFraction) * fixedFractionWealth initial h)

/-- The fixed-fraction balances remain nonnegative after every possible return history. -/
theorem fixedFractionWealth_nonneg {initial : ℝ} (hi : 0 ≤ initial) (h : List Bool) :
    0 ≤ fixedFractionWealth initial h := by
  induction h with
  | nil => exact hi
  | cons b h ih =>
      have hr : 0 ≤ savingsReturn b := by cases b <;> norm_num [savingsReturn]
      exact mul_nonneg hr (mul_nonneg (sub_nonneg.mpr sqrtSavingsFraction_bounds.2.le) ih)

/-- The fixed-fraction policy is feasible from every nonnegative initial wealth. -/
noncomputable def fixedFractionPlan (initial : ℝ) (hi : 0 ≤ initial) : ContingentSavingsPlan where
  wealth := fixedFractionWealth initial
  consumption := fun h => sqrtSavingsFraction * fixedFractionWealth initial h
  wealth_nonneg := fixedFractionWealth_nonneg hi
  consumption_nonneg := fun h =>
    mul_nonneg sqrtSavingsFraction_bounds.1.le (fixedFractionWealth_nonneg hi h)
  consumption_le := fun h => by
    have hm := mul_le_mul_of_nonneg_right sqrtSavingsFraction_bounds.2.le
      (fixedFractionWealth_nonneg hi h)
    simpa only [one_mul] using hm
  next_wealth := fun b h => by simp only [fixedFractionWealth]; ring

/-- Expected growth of square-root wealth under the fixed-fraction policy. -/
noncomputable def sqrtSavingsGrowth : ℝ := (10 / 9) * sqrtReturnCoefficient ^ 2

/-- The average next square-root balance is a fixed multiple of its current value. -/
theorem fixedFractionWealth_mean (initial : ℝ) (h : List Bool) :
    (Real.sqrt (fixedFractionWealth initial (false :: h)) +
      Real.sqrt (fixedFractionWealth initial (true :: h))) / 2 =
        sqrtSavingsGrowth * Real.sqrt (fixedFractionWealth initial h) := by
  have hs : Real.sqrt (1 - sqrtSavingsFraction) = sqrtReturnCoefficient := by
    rw [sqrtSavingsFraction, sub_sub_cancel, Real.sqrt_sq sqrtReturnCoefficient_bounds.1.le]
  simp only [fixedFractionWealth, savingsReturn, Bool.false_eq_true, ite_false, ite_true]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 20),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 28 / 25),
    Real.sqrt_mul (sub_nonneg.mpr sqrtSavingsFraction_bounds.2.le), hs]
  unfold sqrtSavingsGrowth sqrtReturnCoefficient
  ring

/-- Finite expected square-root balances have the exact geometric form under the policy. -/
theorem fixedFractionWealth_expectation (initial : ℝ) (n : ℕ) (h : List Bool) :
    binaryExpectation n (fun k => Real.sqrt (fixedFractionWealth initial k)) h =
      sqrtSavingsGrowth ^ n * Real.sqrt (fixedFractionWealth initial h) := by
  induction n generalizing h with
  | zero => simp [binaryExpectation]
  | succ n ih =>
      simp only [binaryExpectation, ih]
      calc
        _ = sqrtSavingsGrowth ^ n *
            ((Real.sqrt (fixedFractionWealth initial (false :: h)) +
              Real.sqrt (fixedFractionWealth initial (true :: h))) / 2) := by ring
        _ = _ := by rw [fixedFractionWealth_mean, pow_succ]; ring

/-- The finite expected consumption rewards reduce to a summable geometric series. -/
theorem fixedFraction_reward_expectation (initial : ℝ) (hi : 0 ≤ initial)
    (n : ℕ) (h : List Bool) :
    (9 / 10 : ℝ) ^ n * binaryExpectation n
      (fun k => Real.sqrt ((fixedFractionPlan initial hi).consumption k)) h =
        (sqrtReturnCoefficient ^ 2) ^ n *
          (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) := by
  have he : (fun k => Real.sqrt ((fixedFractionPlan initial hi).consumption k)) =
      fun k => Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial k) := by
    funext k
    exact Real.sqrt_mul sqrtSavingsFraction_bounds.1.le _
  rw [he, binaryExpectation_mul, fixedFractionWealth_expectation]
  have hg : (9 / 10 : ℝ) * sqrtSavingsGrowth = sqrtReturnCoefficient ^ 2 := by
    unfold sqrtSavingsGrowth
    ring
  rw [← hg, mul_pow]
  ring

/-- The limiting value coefficient equals the reciprocal square root of the consumption share. -/
theorem sqrtSavingsLimit_reciprocal :
    Real.sqrt sqrtSavingsFraction / sqrtSavingsFraction = sqrtSavingsLimit := by
  have hc := sqrtSavingsLimit_characterization
  have hf := sqrtSavingsFraction_bounds.1
  have hs := Real.sq_sqrt hf.le
  have hn := Real.sqrt_nonneg sqrtSavingsFraction
  apply (div_eq_iff hf.ne').mpr
  nlinarith [sq_nonneg (Real.sqrt sqrtSavingsFraction - sqrtSavingsLimit * sqrtSavingsFraction)]

/-- The constructed fixed-fraction strategy attains the exact infinite-horizon value. -/
theorem fixedFractionPlan_value (initial : ℝ) (hi : 0 ≤ initial) (h : List Bool) :
    contingentSavingsValue (fixedFractionPlan initial hi) h =
      sqrtSavingsLimit * Real.sqrt (fixedFractionWealth initial h) := by
  have hk := sqrtReturnCoefficient_bounds
  have hq : sqrtReturnCoefficient ^ 2 < 1 := by nlinarith
  unfold contingentSavingsValue
  simp_rw [fixedFraction_reward_expectation]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg sqrtReturnCoefficient) hq]
  change (1 - sqrtReturnCoefficient ^ 2)⁻¹ *
    (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) = _
  rw [show (1 - sqrtReturnCoefficient ^ 2) = sqrtSavingsFraction from rfl]
  rw [show sqrtSavingsFraction⁻¹ *
      (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) =
      (Real.sqrt sqrtSavingsFraction / sqrtSavingsFraction) *
        Real.sqrt (fixedFractionWealth initial h) by ring, sqrtSavingsLimit_reciprocal]

/-- **Example 2**: the literal fixed fraction is optimal against all feasible contingent plans. -/
theorem example_2_contingent_optimal (P : ContingentSavingsPlan) :
    contingentSavingsValue P [] ≤
      contingentSavingsValue (fixedFractionPlan (P.wealth []) (P.wealth_nonneg [])) [] := by
  rw [fixedFractionPlan_value]
  exact contingentSavings_value_bound P []

/-- The same optimal continuation comparison holds after every return history. -/
theorem example_2_conditional_optimal (P : ContingentSavingsPlan) (h : List Bool) :
    contingentSavingsValue P h ≤
      contingentSavingsValue (fixedFractionPlan (P.wealth h) (P.wealth_nonneg h)) [] := by
  rw [fixedFractionPlan_value]
  exact contingentSavings_value_bound P h

/-- Initial consumption from the book's wealth 1000 has the certified printed approximation. -/
theorem example_2_initial_consumption :
    (121378685 / 1000000 : ℝ) < (fixedFractionPlan 1000 (by norm_num)).consumption [] ∧
      (fixedFractionPlan 1000 (by norm_num)).consumption [] < 121378695 / 1000000 := by
  have hf := sqrtSavingsFraction_decimal_bounds
  change (121378685 / 1000000 : ℝ) < sqrtSavingsFraction * 1000 ∧
    sqrtSavingsFraction * 1000 < 121378695 / 1000000
  constructor <;> linarith

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Infinite fair-return path laws

Kreps I, Appendix 6, Example 2, pp. 521–523. The finite binary expectations are
identified with actual expectations under a constructed infinite-history probability
law. Every transition appends one independent fair return signal. Nonnegative infinite
utility is then integrated by monotone convergence, retaining the source's full horizon.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

/-- A fair next return, preserving the entire observed return history. -/
noncomputable def fairHistoryTransition (t : ℕ) :
    Kernel (PartialHistory (fun _ => List Bool) t) (List Bool) where
  toFun := fun h => (2 : ℝ≥0∞)⁻¹ • Measure.dirac (false :: h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true :: h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := measurable_of_countable _

/-- The literal half-half return transition is a probability kernel. -/
theorem fairHistoryTransition_isMarkov (t : ℕ) : IsMarkovKernel (fairHistoryTransition t) := by
  constructor
  intro h
  constructor
  norm_num [fairHistoryTransition, Measure.add_apply, Measure.smul_apply]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

attribute [instance] fairHistoryTransition_isMarkov

/-- Infinite fair-return histories constructed from their primitive transitions. -/
noncomputable def fairHistoryPathLaw (h : List Bool) : Measure (ℕ → List Bool) :=
  conditionalPathLaw fairHistoryTransition 0 (fun _ => h)

/-- The constructed infinite fair-return law has total mass one. -/
theorem fairHistoryPathLaw_probability (h : List Bool) :
    IsProbabilityMeasure (fairHistoryPathLaw h) :=
  inferInstanceAs (IsProbabilityMeasure (conditionalPathLaw fairHistoryTransition 0 (fun _ => h)))

attribute [instance] fairHistoryPathLaw_probability

/-- Extended nonnegative finite expectation under fair binary transitions. -/
noncomputable def binaryNonnegativeExpectation : ℕ → (List Bool → ℝ≥0∞) → List Bool → ℝ≥0∞
  | 0, f, h => f h
  | n + 1, f, h => (2 : ℝ≥0∞)⁻¹ * binaryNonnegativeExpectation n f (false :: h) +
      (2 : ℝ≥0∞)⁻¹ * binaryNonnegativeExpectation n f (true :: h)

omit [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)] in
/-- A finite real nonnegative binary expectation agrees with its extended counterpart. -/
theorem binaryExpectation_ofReal (n : ℕ) (f : List Bool → ℝ) (hf : ∀ h, 0 ≤ f h)
    (h : List Bool) :
    ENNReal.ofReal (binaryExpectation n f h) =
      binaryNonnegativeExpectation n (fun k => ENNReal.ofReal (f k)) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [binaryExpectation, ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_add (binaryExpectation_nonneg n hf _) (binaryExpectation_nonneg n hf _)]
      simp only [binaryNonnegativeExpectation, ih, ENNReal.ofReal_ofNat, div_eq_mul_inv]
      ring

/-- A constructed path's finite-date expectation is exactly repeated fair branching. -/
theorem fairHistoryPathLaw_coordinate (f : List Bool → ℝ≥0∞) (n a : ℕ)
    (h : PartialHistory (fun _ => List Bool) a) :
    (∫⁻ ω, f (ω (a + n)) ∂conditionalPathLaw fairHistoryTransition a h) =
      binaryNonnegativeExpectation n f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction n generalizing a h with
  | zero =>
      have he : ∀ᵐ ω ∂conditionalPathLaw fairHistoryTransition a h,
          f (ω (a + 0)) = f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
        filter_upwards [conditionalPathLaw_support fairHistoryTransition a h] with ω hω
        exact congrArg f (congrFun hω ⟨a, Finset.mem_Iic.mpr le_rfl⟩)
      rw [lintegral_congr_ae he]
      simp [binaryNonnegativeExpectation]
  | succ n ih =>
      have hm : Measurable (fun ω : ℕ → List Bool => f (ω (a + (n + 1)))) :=
        (measurable_of_countable f).comp (measurable_pi_apply _)
      rw [conditionalPathLaw_lintegral fairHistoryTransition (Nat.le_succ a) h hm]
      have he : (fun k => ∫⁻ ω, f (ω (a + (n + 1)))
          ∂conditionalPathLaw fairHistoryTransition (a + 1) k) =
          fun k => binaryNonnegativeExpectation n f
            (k ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
        funext k
        rw [show a + (n + 1) = (a + 1) + n by omega]
        exact ih (a + 1) k
      rw [he]
      have hmap := congrArg
        (fun κ : Kernel (PartialHistory (fun _ => List Bool) a) (List Bool) => κ h)
        (Kernel.map_partialTraj_succ_self (X := fun _ => List Bool)
          (κ := fairHistoryTransition) a)
      rw [Kernel.map_apply _ (measurable_pi_apply _)] at hmap
      rw [← lintegral_map (measurable_of_countable _)
        (measurable_pi_apply _), hmap]
      change (∫⁻ k, binaryNonnegativeExpectation n f k
        ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac (false :: h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true :: h ⟨a, Finset.mem_Iic.mpr le_rfl⟩))) = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      simp [binaryNonnegativeExpectation]

/-- The literal nonnegative infinite discounted square-root utility on complete return paths. -/
noncomputable def savingsPathUtility (P : ContingentSavingsPlan) (ω : ℕ → List Bool) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal ((9 / 10 : ℝ) ^ n * Real.sqrt (P.consumption (ω n)))

/-- Each path's infinite utility is measurable, without assuming a finite horizon. -/
theorem savingsPathUtility_measurable (P : ContingentSavingsPlan) :
    Measurable (savingsPathUtility P) := by
  apply Measurable.tsum
  intro n
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.continuous_sqrt.measurable.comp
      ((measurable_of_countable P.consumption).comp (measurable_pi_apply n))))

/-- Expected infinite path utility equals the convergent sum of finite fair-return expectations. -/
theorem savingsPathUtility_expectation (P : ContingentSavingsPlan) (h : List Bool) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw h) =
      ENNReal.ofReal (contingentSavingsValue P h) := by
  have hm n : Measurable (fun ω : ℕ → List Bool =>
      ENNReal.ofReal ((9 / 10 : ℝ) ^ n * Real.sqrt (P.consumption (ω n)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_of_countable P.consumption).comp (measurable_pi_apply n))))
  simp only [savingsPathUtility]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  rw [contingentSavingsValue, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (pow_nonneg (by norm_num) n)
      (binaryExpectation_nonneg n (fun _ => Real.sqrt_nonneg _) h))
    (contingentSavings_summable P h)]
  apply tsum_congr
  intro n
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) n)]
  rw [lintegral_const_mul _ (by fun_prop)]
  have he := fairHistoryPathLaw_coordinate (fun k => ENNReal.ofReal (Real.sqrt (P.consumption k)))
    n 0 (fun _ => h)
  simp only [zero_add] at he
  change ENNReal.ofReal ((9 / 10 : ℝ) ^ n) *
      (∫⁻ ω, ENNReal.ofReal (Real.sqrt (P.consumption (ω n)))
        ∂conditionalPathLaw fairHistoryTransition 0 (fun _ => h)) = _
  rw [he, ← binaryExpectation_ofReal n (fun k => Real.sqrt (P.consumption k))
    (fun _ => Real.sqrt_nonneg _) h]

/-- The constructed fixed-fraction plan maximizes actual expected infinite path utility. -/
theorem example_2_path_optimal (P : ContingentSavingsPlan) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw []) ≤
      ∫⁻ ω, savingsPathUtility (fixedFractionPlan (P.wealth []) (P.wealth_nonneg [])) ω
        ∂fairHistoryPathLaw [] := by
  rw [savingsPathUtility_expectation, savingsPathUtility_expectation]
  exact ENNReal.ofReal_le_ofReal (example_2_contingent_optimal P)

/-- The exact value of the optimal strategy from any nonnegative initial wealth. -/
theorem example_2_path_value (initial : ℝ) (hi : 0 ≤ initial) :
    (∫⁻ ω, savingsPathUtility (fixedFractionPlan initial hi) ω ∂fairHistoryPathLaw []) =
      ENNReal.ofReal (sqrtSavingsLimit * Real.sqrt initial) := by
  rw [savingsPathUtility_expectation, fixedFractionPlan_value]
  rfl

/-- The same path-expectation optimum holds after every observed return history. -/
theorem example_2_conditional_path_optimal (P : ContingentSavingsPlan) (h : List Bool) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw h) ≤
      ∫⁻ ω, savingsPathUtility (fixedFractionPlan (P.wealth h) (P.wealth_nonneg h)) ω
        ∂fairHistoryPathLaw [] := by
  rw [savingsPathUtility_expectation, savingsPathUtility_expectation]
  exact ENNReal.ofReal_le_ofReal (example_2_conditional_optimal P h)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Closure of a finite menu under valueless additions

Kreps I, Problem 7.4, p. 165. For the additive representation, menus are extended
to include the empty set and assigned natural-number preference ranks. Irrelevance
makes the operation of adding every individually valueless outcome a closure operator.
Closed menus will index the additive subjective states.
-/

namespace Kreps.DynamicChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Numerical monotonicity and irrelevance, extended to all finite subsets. -/
def FinsetFlexibility (rank : Finset X → ℕ) : Prop :=
  (∀ A B, A ⊆ B → rank A ≤ rank B) ∧
    (∀ A B, A ⊆ B → rank A = rank B → ∀ C, rank (A ∪ C) = rank (B ∪ C))

/-- All outcomes that individually add no value to the menu. -/
noncomputable def menuRankClosure (rank : Finset X → ℕ) (A : Finset X) : Finset X :=
  Finset.univ.filter (fun x => rank (insert x A) = rank A)

/-- A menu is closed if every outside outcome strictly increases its rank. -/
def RankClosed (rank : Finset X → ℕ) (A : Finset X) : Prop :=
  ∀ x, rank (insert x A) = rank A → x ∈ A

/-- Every original alternative belongs to its menu's closure. -/
theorem subset_menuRankClosure (rank : Finset X → ℕ) (A : Finset X) :
    A ⊆ menuRankClosure rank A := by
  intro x hx
  simp [menuRankClosure, Finset.insert_eq_of_mem hx]

omit [Fintype X] in
/-- Repeated valueless additions remain valueless by the irrelevance axiom. -/
theorem rank_union_of_no_gain {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hB : ∀ x ∈ B, rank (insert x A) = rank A) :
    rank (A ∪ B) = rank A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
      have hB' := ih (fun y hy => hB y (Finset.mem_insert_of_mem hy))
      have hx' := hB x (Finset.mem_insert_self _ _)
      have he := hr.2 A (insert x A) (Finset.subset_insert _ _) hx'.symm B
      simpa only [Finset.insert_union, Finset.union_insert] using he.symm.trans hB'

/-- Closing a menu preserves its preference rank exactly. -/
theorem menuRankClosure_rank {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : rank (menuRankClosure rank A) = rank A := by
  have he := rank_union_of_no_gain hr A (menuRankClosure rank A)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  simpa only [Finset.union_eq_right.mpr (subset_menuRankClosure rank A)] using he

/-- Irrelevance makes closure monotone with respect to menu inclusion. -/
theorem menuRankClosure_mono {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    {A B : Finset X} (hAB : A ⊆ B) : menuRankClosure rank A ⊆ menuRankClosure rank B := by
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  have he := hr.2 A (insert x A) (Finset.subset_insert _ _) hx'.symm B
  have hb : A ∪ B = B := Finset.union_eq_right.mpr hAB
  simp only [Finset.insert_union, hb] at he
  simpa [menuRankClosure] using he.symm

/-- A menu equals its closure precisely when no outside outcome is valueless. -/
theorem rankClosed_iff_closure_eq (rank : Finset X → ℕ) (A : Finset X) :
    RankClosed rank A ↔ menuRankClosure rank A = A := by
  constructor
  · intro h
    exact Finset.Subset.antisymm (fun x hx => h x (Finset.mem_filter.mp hx).2)
      (subset_menuRankClosure rank A)
  · intro h x hx
    rw [← h]
    simp [menuRankClosure, hx]

/-- Closing a menu yields a closed menu. -/
theorem menuRankClosure_closed {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : RankClosed rank (menuRankClosure rank A) := by
  intro x hx
  have hle : rank (insert x A) ≤ rank (insert x (menuRankClosure rank A)) :=
    hr.1 _ _ (Finset.insert_subset_insert x (subset_menuRankClosure rank A))
  rw [hx, menuRankClosure_rank hr] at hle
  have he : rank (insert x A) = rank A := le_antisymm hle
    (hr.1 _ _ (Finset.subset_insert _ _))
  simp [menuRankClosure, he]

/-- Closed supersets contain a menu exactly when they contain its closure. -/
theorem closed_superset_iff {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hB : RankClosed rank B) :
    A ⊆ B ↔ menuRankClosure rank A ⊆ B := by
  constructor
  · intro h
    have he := (rankClosed_iff_closure_eq rank B).mp hB
    exact (menuRankClosure_mono hr h).trans he.subset
  · exact (subset_menuRankClosure rank A).trans

omit [Fintype X] in
/-- Every strict superset of a closed menu has strictly higher preference rank. -/
theorem rank_lt_of_closed_ssubset {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    {A B : Finset X} (hA : RankClosed rank A) (hAB : A ⊂ B) : rank A < rank B := by
  apply lt_of_le_of_ne (hr.1 _ _ hAB.subset)
  intro he
  obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset hAB
  have hx : rank (insert x A) = rank A := le_antisymm
    ((hr.1 _ _ (Finset.insert_subset hxB hAB.subset)).trans_eq he.symm)
    (hr.1 _ _ (Finset.subset_insert _ _))
  exact hxA (hA x hx)

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonnegative weights on closed menus

Kreps I, Problem 7.4, p. 165, additive-representation remark. Weights are constructed
backwards through strict supersets. A sufficiently rapidly decreasing positive rank
transform ensures every weight is nonnegative. The construction permits tied menus
with different closures; it does not impose an arbitrary tie-breaking order.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Residual mass assigned to a closed menu after the masses of its strict closed supersets. -/
noncomputable def closedMenuWeight (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) : ℝ := by
  classical
  exact if RankClosed rank A then f A -
    ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}, closedMenuWeight rank f B.val else 0
termination_by Fintype.card X - A.card
decreasing_by
  have hl := Finset.card_lt_card B.property.1
  have hb := Finset.card_le_univ B.val
  omega

/-- Rapid decay along strict closed supersets makes every recursively constructed mass positive. -/
theorem closedMenuWeight_bounds (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (hf : ∀ A, 0 < f A)
    (hd : ∀ A B, RankClosed rank A → A ⊂ B →
      f B ≤ f A / ((Fintype.card (Finset X) : ℝ) + 1)) (A : Finset X) :
    0 ≤ closedMenuWeight rank f A ∧ closedMenuWeight rank f A ≤ f A := by
  classical
  induction A using (measure (fun A : Finset X => Fintype.card X - A.card)).wf.induction with
  | h A ih =>
      have hB (B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}) :
          0 ≤ closedMenuWeight rank f B.val ∧ closedMenuWeight rank f B.val ≤ f B.val := by
        apply ih B.val
        change Fintype.card X - B.val.card < Fintype.card X - A.card
        have hl := Finset.card_lt_card B.property.1
        have hb := Finset.card_le_univ B.val
        omega
      by_cases hA : RankClosed rank A
      · rw [closedMenuWeight, ite_eq_left hA]
        have hsum0 : 0 ≤ ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
            closedMenuWeight rank f B.val := Finset.sum_nonneg fun B _ => (hB B).1
        have hsum : (∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
            closedMenuWeight rank f B.val) ≤
            (Fintype.card (Finset X) : ℝ) * (f A / ((Fintype.card (Finset X) : ℝ) + 1)) := by
          calc
            _ ≤ ∑ _B : {B : Finset X // A ⊂ B ∧ RankClosed rank B},
                f A / ((Fintype.card (Finset X) : ℝ) + 1) := by
              apply Finset.sum_le_sum
              intro B hB'
              exact (hB B).2.trans (hd A B.val hA B.property.1)
            _ = (Fintype.card {B : Finset X // A ⊂ B ∧ RankClosed rank B} : ℝ) *
                (f A / ((Fintype.card (Finset X) : ℝ) + 1)) := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Fintype.card_subtype_le
                (fun B : Finset X => A ⊂ B ∧ RankClosed rank B)))
              (div_nonneg (hf A).le (by positivity))
        have hstrict : (Fintype.card (Finset X) : ℝ) *
            (f A / ((Fintype.card (Finset X) : ℝ) + 1)) < f A := by
          have hn : (0 : ℝ) ≤ Fintype.card (Finset X) := Nat.cast_nonneg _
          have hp := hf A
          rw [← mul_div_assoc]
          apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card (Finset X) : ℝ) + 1)).mpr
          nlinarith
        constructor <;> linarith
      · rw [closedMenuWeight, ite_eq_right hA]
        exact ⟨le_rfl, (hf A).le⟩

/-- Menus that are not closed receive no state mass. -/
theorem closedMenuWeight_zero (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) (hA : ¬ RankClosed rank A) : closedMenuWeight rank f A = 0 := by
  rw [closedMenuWeight, ite_eq_right hA]

/-- At a closed menu, the accumulated mass of all supersets equals its transformed value. -/
theorem closedMenuWeight_sum_closed (rank : Finset X → ℕ) (f : Finset X → ℝ)
    (A : Finset X) (hA : RankClosed rank A) :
    (∑ B : Finset X, if A ⊆ B then closedMenuWeight rank f B else 0) = f A := by
  classical
  have he B : (if A ⊆ B then closedMenuWeight rank f B else 0) =
      (if B = A then closedMenuWeight rank f A else 0) +
        (if A ⊂ B ∧ RankClosed rank B then closedMenuWeight rank f B else 0) := by
    by_cases hBA : B = A
    · subst B
      simp
    · by_cases hB : RankClosed rank B
      · simp [hBA, hB, Finset.ssubset_iff_subset_ne, Ne.symm hBA]
      · simp [closedMenuWeight_zero rank f B hB, hBA, hB]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs : (∑ B : Finset X,
      if A ⊂ B ∧ RankClosed rank B then closedMenuWeight rank f B else 0) =
      ∑ B : {B : Finset X // A ⊂ B ∧ RankClosed rank B}, closedMenuWeight rank f B.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [hs]
  nth_rw 1 [closedMenuWeight]
  rw [ite_eq_left hA]
  ring

/-- Rank-preserving closure extends the mass identity from closed to arbitrary menus. -/
theorem closedMenuWeight_sum {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (f : Finset X → ℝ) (hf : ∀ A, f (menuRankClosure rank A) = f A) (A : Finset X) :
    (∑ B : Finset X, if A ⊆ B then closedMenuWeight rank f B else 0) = f A := by
  classical
  have he B : (if A ⊆ B then closedMenuWeight rank f B else 0) =
      if menuRankClosure rank A ⊆ B then closedMenuWeight rank f B else 0 := by
    by_cases hB : RankClosed rank B
    · simp only [closed_superset_iff hr A B hB]
    · simp [closedMenuWeight_zero rank f B hB]
  simp_rw [he]
  rw [closedMenuWeight_sum_closed rank f _ (menuRankClosure_closed hr A), hf]

/-- A state pays its mass exactly for outcomes outside its associated closed menu. -/
noncomputable def closedStateUtility (w : Finset X → ℝ) (x : X) (C : Finset X) : ℝ :=
  if x ∈ C then 0 else w C

omit [Fintype X] in
/-- The best outcome in a state earns its mass exactly when the menu escapes the state set. -/
theorem closedStateUtility_max (w : Finset X → ℝ) (hw : ∀ C, 0 ≤ w C)
    (A : Menu X) (C : Finset X) :
    menuValue (fun x => closedStateUtility w x C) A = if A.val ⊆ C then 0 else w C := by
  classical
  by_cases hAC : A.val ⊆ C
  · rw [ite_eq_left hAC]
    obtain ⟨x, hx, he⟩ := menuValue_attained (fun x => closedStateUtility w x C) A
    rw [he]
    simp [closedStateUtility, hAC hx]
  · rw [ite_eq_right hAC]
    apply le_antisymm
    · apply Finset.sup'_le A.property
      intro x hx
      unfold closedStateUtility
      split_ifs <;> first | exact hw C | exact le_rfl
    · obtain ⟨x, hx, hxC⟩ := Finset.not_subset.mp hAC
      have he := Finset.le_sup' (fun x => closedStateUtility w x C) hx
      change closedStateUtility w x C ≤ menuValue (fun x => closedStateUtility w x C) A at he
      simpa only [closedStateUtility, ite_eq_right hxC] using he

/-- Nonnegative closed-menu masses give an additive sum of statewise maximum utilities. -/
theorem closedStateUtility_representation {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (f : Finset X → ℝ) (hf : ∀ A, f (menuRankClosure rank A) = f A)
    (hw : ∀ C, 0 ≤ closedMenuWeight rank f C) (A : Menu X) :
    (∑ C : Finset X, menuValue (fun x => closedStateUtility (closedMenuWeight rank f) x C) A) =
      f ∅ - f A.val := by
  classical
  simp_rw [closedStateUtility_max _ hw]
  have he C : (if A.val ⊆ C then 0 else closedMenuWeight rank f C) =
      closedMenuWeight rank f C - (if A.val ⊆ C then closedMenuWeight rank f C else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, closedMenuWeight_sum hr f hf A.val]
  have htotal := closedMenuWeight_sum hr f hf ∅
  simpa only [Finset.empty_subset, ite_true] using congrArg (fun z => z - f A.val) htotal

/-- A decay factor smaller than the reciprocal of the number of potential subjective states. -/
noncomputable def rankDecayFactor (X : Type*) [Fintype X] : ℝ :=
  1 / ((Fintype.card (Finset X) : ℝ) + 1)

omit [DecidableEq X] in
/-- The finite state space makes the rank decay factor strictly between zero and one. -/
theorem rankDecayFactor_bounds : 0 < rankDecayFactor X ∧ rankDecayFactor X < 1 := by
  have hn : (0 : ℝ) < Fintype.card (Finset X) := by
    exact_mod_cast Fintype.card_pos
  unfold rankDecayFactor
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

/-- Exponentially transformed ranks decay fast enough along strict closed supersets. -/
theorem rankDecay_superset {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Finset X) (hA : RankClosed rank A) (hAB : A ⊂ B) :
    rankDecayFactor X ^ rank B ≤
      rankDecayFactor X ^ rank A / ((Fintype.card (Finset X) : ℝ) + 1) := by
  have h := pow_le_pow_of_le_one (rankDecayFactor_bounds (X := X)).1.le
    (rankDecayFactor_bounds (X := X)).2.le
    (Nat.succ_le_of_lt (rank_lt_of_closed_ssubset hr hA hAB))
  simpa only [pow_succ, rankDecayFactor, mul_one_div] using h

/-- The explicit exponentially transformed ranks produce nonnegative state masses. -/
theorem rankDecay_weights_nonneg {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Finset X) : 0 ≤ closedMenuWeight rank (fun B => rankDecayFactor X ^ rank B) A :=
  (closedMenuWeight_bounds rank _ (fun B => pow_pos (rankDecayFactor_bounds (X := X)).1 (rank B))
    (rankDecay_superset hr) A).1

/-- Explicit additive subjective-state utilities for a finite preference rank. -/
noncomputable def additiveRankUtility (rank : Finset X → ℕ) (x : X) (C : Finset X) : ℝ :=
  closedStateUtility (closedMenuWeight rank (fun B => rankDecayFactor X ^ rank B)) x C

/-- The sum of subjective-state maxima is an exact increasing transform of the menu rank. -/
theorem additiveRankUtility_value {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A : Menu X) :
    (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) A) =
      rankDecayFactor X ^ rank ∅ - rankDecayFactor X ^ rank A.val := by
  exact closedStateUtility_representation hr _
    (fun B => congrArg (fun n => rankDecayFactor X ^ n) (menuRankClosure_rank hr B))
    (rankDecay_weights_nonneg hr) A

/-- The additive maximum representation preserves every strict ranking and every indifference. -/
theorem additiveRankUtility_order {rank : Finset X → ℕ} (hr : FinsetFlexibility rank)
    (A B : Menu X) :
    (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) A) ≤
      (∑ C : Finset X, menuValue (fun x => additiveRankUtility rank x C) B) ↔
        rank A.val ≤ rank B.val := by
  rw [additiveRankUtility_value hr, additiveRankUtility_value hr, sub_le_sub_iff_left]
  exact pow_le_pow_iff_right_of_lt_one₀ (rankDecayFactor_bounds (X := X)).1
    (rankDecayFactor_bounds (X := X)).2

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive representation of preference for flexibility

Kreps I, Problem 7.4, p. 165, final paragraph. Rational preference and the two
printed flexibility axioms yield a finite additive subjective-state representation.
Natural-number ranks extend the original menus by a strictly inferior empty set;
the closed-menu construction supplies nonnegative masses while preserving every tie.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

universe u

variable {X : Type u}

/-- Finite preference rank, with the empty set strictly below every nonempty menu. -/
noncomputable def extendedMenuRank (r : Menu X → Menu X → Prop) (A : Finset X) : ℕ :=
  if h : A.Nonempty then (NoBetterThan r ⟨A, h⟩).ncard + 1 else 0

/-- On genuine menus the rank is exactly the lower-contour cardinality plus one. -/
theorem extendedMenuRank_menu (r : Menu X → Menu X → Prop) (A : Menu X) :
    extendedMenuRank r A.val = (NoBetterThan r A).ncard + 1 := by
  simp [extendedMenuRank, A.property]

/-- The extended natural-number rank represents the original rational menu preference. -/
theorem extendedMenuRank_represents [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) (A B : Menu X) :
    r A B ↔ extendedMenuRank r B.val ≤ extendedMenuRank r A.val := by
  rw [extendedMenuRank_menu, extendedMenuRank_menu, Nat.add_le_add_iff_right]
  have he := proposition_1_8 hr A B
  unfold FiniteUtility at he
  exact_mod_cast he

/-- The source's primitive menu axioms extend to the rank on all finite subsets. -/
theorem extendedMenuRank_flexibility [Finite X] [DecidableEq X]
    (r : Menu X → Menu X → Prop) (hr : Rational r) (hmenu : MenuFlexibility r) :
    FinsetFlexibility (extendedMenuRank r) := by
  constructor
  · intro A B hAB
    by_cases hA : A.Nonempty
    · have hB := hA.mono hAB
      exact (extendedMenuRank_represents r hr ⟨B, hB⟩ ⟨A, hA⟩).mp
        (hmenu.1 ⟨A, hA⟩ ⟨B, hB⟩ hAB)
    · simp [extendedMenuRank, hA]
  · intro A B hAB he C
    by_cases hA : A.Nonempty
    · have hB := hA.mono hAB
      have hi : Indifferent r (⟨B, hB⟩ : Menu X) ⟨A, hA⟩ :=
        ⟨(extendedMenuRank_represents r hr ⟨B, hB⟩ ⟨A, hA⟩).mpr he.le,
          (extendedMenuRank_represents r hr ⟨A, hA⟩ ⟨B, hB⟩).mpr he.ge⟩
      by_cases hC : C.Nonempty
      · have hv := hmenu.2 ⟨A, hA⟩ ⟨B, hB⟩ hAB hi ⟨C, hC⟩
        have hAC : (menuUnion ⟨A, hA⟩ ⟨C, hC⟩).val = A ∪ C := by
          ext x
          simp [menuUnion]
        have hBC : (menuUnion ⟨B, hB⟩ ⟨C, hC⟩).val = B ∪ C := by
          ext x
          simp [menuUnion]
        have hv' := le_antisymm ((extendedMenuRank_represents r hr _ _).mp hv.2)
          ((extendedMenuRank_represents r hr _ _).mp hv.1)
        rwa [hAC, hBC] at hv'
      · have hc : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
        simpa [hc] using he
    · have hB : ¬ B.Nonempty := by
        intro hB
        simp [extendedMenuRank, hA, hB] at he
      have ha := Finset.not_nonempty_iff_eq_empty.mp hA
      have hb := Finset.not_nonempty_iff_eq_empty.mp hB
      simp [ha, hb]

/-- **Problem 7.4**, additive form: the primitive axioms give a sum of statewise maxima. -/
theorem problem_7_4_additive [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) (hmenu : MenuFlexibility r) :
    ∃ (S : Type u) (_ : Fintype S) (u : X → S → ℝ),
      Represents (fun A => ∑ s, menuValue (fun x => u x s) A) r := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have hRank := extendedMenuRank_flexibility r hr hmenu
  refine ⟨Finset X, inferInstance, additiveRankUtility (extendedMenuRank r), ?_⟩
  intro A B
  rw [additiveRankUtility_order hRank]
  exact extendedMenuRank_represents r hr A B

/-- A finite sum is strictly increasing whenever its vector argument strictly increases. -/
theorem finite_sum_strictMono {S : Type*} [Fintype S] :
    StrictMono (fun v : S → ℝ => ∑ s, v s) := by
  intro v w h
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h.ne
  exact Finset.sum_lt_sum (fun i _ => h.le i)
    ⟨s, Finset.mem_univ _, lt_of_le_of_ne (h.le s) hs⟩

/-- **Problem 7.4**, additive form in both directions, including finite empty outcome spaces. -/
theorem problem_7_4_additive_iff [Finite X] (r : Menu X → Menu X → Prop)
    (hr : Rational r) :
    MenuFlexibility r ↔ ∃ (S : Type u) (_ : Fintype S) (u : X → S → ℝ),
      Represents (fun A => ∑ s, menuValue (fun x => u x s) A) r := by
  constructor
  · exact problem_7_4_additive r hr
  · rintro ⟨S, hS, w, hrep⟩
    exact (problem_7_4 r hr).mpr ⟨S, inferInstance, w, (fun v => ∑ s, v s),
      hrep, finite_sum_strictMono.strictMonoOn _⟩

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Almost-sure one-sided extended convergence

Kreps I, Proposition A6.10, pp. 517–518. Pointwise convergence can be weakened to
almost-sure convergence. The common one-sided bound on the approximating functions
is retained: a bound on the limiting function alone cannot replace it.
-/

namespace Kreps.DynamicChoice

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Increasing utility with a common finite lower bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_monotone_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, -((K : ℝ) : EReal) ≤ f n ω)
    (hbu : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (hm : ∀ ω, Monotone (fun n => f n ω))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hshift : ∀ᵐ ω ∂μ,
      Tendsto (fun n => f n ω + ((K : ℝ) : EReal)) atTop
        (𝓝 (u ω + ((K : ℝ) : EReal))) := by
    filter_upwards [ht] with ω hω
    exact (EReal.continuousAt_add (p := (u ω, ((K : ℝ) : EReal))) (Or.inr (by simp))
      (Or.inr (by simp))).tendsto.comp
        (by rw [nhds_prod_eq]; exact hω.prodMk tendsto_const_nhds)
  have hi := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (EReal.continuous_toENNReal.measurable.comp
      ((hf n).add measurable_const)).aemeasurable)
    (Eventually.of_forall (fun ω i j hij =>
      EReal.toENNReal_le_toENNReal (add_le_add (hm ω hij) le_rfl)))
    (hshift.mono fun ω hω => EReal.continuous_toENNReal.tendsto _ |>.comp hω) (μ := μ)
  simp_rw [extendedExpectation_lower_shift μ (hf _) K (hb _)]
  rw [extendedExpectation_lower_shift μ hu K hbu]
  exact (EReal.continuousAt_add (p :=
    (((∫⁻ ω, (u ω + ((K : ℝ) : EReal)).toENNReal ∂μ) : EReal), -((K : ℝ) : EReal)))
    (Or.inr (by simp))
    (Or.inr (by simp))).tendsto.comp
      (by rw [nhds_prod_eq]
          exact (continuous_coe_ennreal_ereal.tendsto _ |>.comp hi).prodMk
            tendsto_const_nhds)

/-- Decreasing utility with a common finite upper bound satisfies monotone convergence. -/
theorem extendedExpectation_tendsto_antitone_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → EReal} {u : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ n ω, f n ω ≤ ((K : ℝ) : EReal))
    (hbu : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (hm : ∀ ω, Antitone (fun n => f n ω))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (u ω))) :
    Tendsto (fun n => extendedExpectation μ (f n)) atTop
      (𝓝 (extendedExpectation μ u)) := by
  have hl n ω := EReal.neg_le_neg_iff.mpr (hb n ω)
  have hlu ω := EReal.neg_le_neg_iff.mpr (hbu ω)
  have hc := extendedExpectation_tendsto_monotone_ae μ (fun n => (hf n).neg) hu.neg K
    hl hlu (fun ω i j hij => EReal.neg_le_neg_iff.mpr (hm ω hij)) (ht.mono fun _ hω => hω.neg)
  have he n : extendedExpectation μ (f n) =
      -extendedExpectation μ (fun ω => -f n ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K (hl n))
    simpa only [neg_neg] using h
  have heu : extendedExpectation μ u = -extendedExpectation μ (fun ω => -u ω) := by
    have h := extendedExpectation_neg μ (quasiIntegrable_of_lower_bound μ K hlu)
    simpa only [neg_neg] using h
  simp_rw [he]
  rw [heu]
  exact hc.neg

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Almost-sure transience and signed policy improvement

Kreps I, Definition A6.9 and Proposition A6.10, pp. 517–518. The definitions retain
the book's strategy-specific full-probability qualification. The theorems below
require a global upper bound for upper transience, or a global lower bound for
lower transience. These are explicit repairs: the source's bound on the limiting
utility only on the strategy's full-probability set does not bound its envelopes.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Definition A6.9: upper envelopes converge on a strategy-specific full-probability set. -/
def UpperTransient (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, ∃ K : ℝ≥0, ∀ᵐ ω ∂D.path σ t h,
    u ω ≤ ((K : ℝ) : EReal) ∧
      Tendsto (fun n => upperHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω))

/-- Definition A6.9: lower envelopes converge on a strategy-specific full-probability set. -/
def LowerTransient (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, ∃ K : ℝ≥0, ∀ᵐ ω ∂D.path σ t h,
    -((K : ℝ) : EReal) ≤ u ω ∧
      Tendsto (fun n => lowerHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω))

/-- One-step improvement iterates through every finite block of deviations. -/
theorem signed_improvement_iterates (D : SignedPathProblem Ω H P) (π : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, v t h ≤ extendedExpectation (D.next π t h) (v (t + 1)))
    (n t : ℕ) (h : H t) :
    v t h ≤ extendedExpectation (D.path π t h) (fun ω => v (t + n) (D.history (t + n) ω)) := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D π t h (v t)).ge
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path π (t + 1) ∘ₖ D.next π t) h) f =
          extendedExpectation (D.next π t h) (fun k =>
            extendedExpectation (D.path π (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht]
      apply le_trans (hc t h) (extendedExpectation_mono _ ?_)
      intro k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

/-- A6.10(a), with a global upper utility bound supporting reverse monotone convergence. -/
theorem proposition_A6_10a_of_upper_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal)) {σ π : P} (ht : UpperTransient D u π)
    (hi : ∀ t h, signedPathValue D u σ t h ≤
      extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)))
    (t : ℕ) (h : H t) : signedPathValue D u σ t h ≤ signedPathValue D u π t h := by
  have hv : ∀ s k, signedPathValue D u σ s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_antitone_ae (D.path π t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  exact (signed_improvement_iterates D π (signedPathValue D u σ) K (Or.inr hv)
    hi n t h).trans (extendedExpectation_mono _ fun ω =>
      signedPathValue_le_upperEnvelope D u σ (t + n) ω)

/-- A6.10(b), with a global lower utility bound supporting monotone convergence. -/
theorem proposition_A6_10b_of_lower_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω) {σ π : P} (ht : LowerTransient D u π)
    (hi : ∀ t h, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) ≤
      signedPathValue D u σ t h)
    (t : ℕ) (h : H t) : signedPathValue D u π t h ≤ signedPathValue D u σ t h := by
  have hv : ∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_monotone_ae (D.path π t h)
    (fun n => lowerEnvelope_measurable D u (t + n)) hu K
    (fun _ _ => le_iInf fun η => le_iInf fun _ => hb η) hb
    (fun ω i j hij => lowerHistoryEnvelope_monotone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  exact (extendedExpectation_mono _ fun ω =>
    lowerEnvelope_le_signedPathValue D u σ (t + n) ω).trans
      (signed_no_improvement_iterates D π (signedPathValue D u σ) K (Or.inl hv) hi n t h)

/-- A6.10(c), under the same global lower bound, compares every lower-transient alternative. -/
theorem proposition_A6_10c_of_lower_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω) {σ π : P} (hσ : SignedUnimprovable D u σ)
    (ht : LowerTransient D u π) (t : ℕ) (h : H t) :
    signedPathValue D u π t h ≤ signedPathValue D u σ t h :=
  proposition_A6_10b_of_lower_bound D hh hu K hb ht (hσ π) t h

/-- A6.10(d), with a global upper bound: conserving upper-transient strategies are optimal. -/
theorem proposition_A6_10d_of_upper_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal)) {σ : P} (ht : UpperTransient D u σ)
    (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    apply iSup_le
    intro π
    have hp := extendedExpectation_mono (D.path π s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_antitone_ae (D.path σ t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  change signedOptimalValue D u t h ≤ extendedExpectation (D.path σ t h) u
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [signed_conservation_iterates D σ (signedOptimalValue D u) K (Or.inr hv) hσ n t h]
  exact extendedExpectation_mono _ fun ω =>
    iSup_le fun π => signedPathValue_le_upperEnvelope D u π (t + n) ω

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The missing envelope bound in the transience argument

Kreps I, Definition A6.9 and the proof of A6.10, pp. 517–518. This countable
history model has nonnegative utility, zero utility on a probability-one set, and
upper envelopes converging to zero there. Nevertheless every expected upper
envelope is positive infinity. Thus the proof's reverse monotone-convergence step
cannot follow from the printed transience hypotheses alone. This is a counterexample
to that analytic step, not a fully specified strategic counterexample to A6.10.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- A terminal time and an outcome: false pays zero, true pays positive infinity. -/
noncomputable def envelopeGapUtility (ω : ℕ × Bool) : EReal := if ω.2 then ⊤ else 0

/-- A terminal outcome is observed strictly after its terminal time. -/
def envelopeGapHistory (t : ℕ) (ω : ℕ × Bool) : Option (ℕ × Bool) :=
  if ω.1 < t then some ω else none

/-- Observations in the countable counterexample have perfect recall. -/
theorem envelopeGapHistory_refines : HistoryRefines envelopeGapHistory := by
  intro s t hst ω η he
  by_cases hw : ω.1 < s
  · have hwt : ω.1 < t := hw.trans_le hst
    have heq : ω = η := by
      unfold envelopeGapHistory at he
      rw [ite_eq_left hwt] at he
      split_ifs at he with hηt
      exact Option.some.inj he
    rw [heq]
  · by_cases hη : η.1 < s
    · have hηt : η.1 < t := hη.trans_le hst
      have heq : η = ω := by
        unfold envelopeGapHistory at he
        rw [ite_eq_left hηt] at he
        split_ifs at he with hwt
        exact (Option.some.inj he).symm
      rw [← heq]
    · simp [envelopeGapHistory, hw, hη]

/-- The upper envelope is known utility after termination, and infinity beforehand. -/
theorem envelopeGap_upper (t : ℕ) (ω : ℕ × Bool) :
    upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t ω =
      if ω.1 < t then envelopeGapUtility ω else ⊤ := by
  by_cases hw : ω.1 < t
  · rw [ite_eq_left hw]
    apply le_antisymm
    · apply iSup_le
      intro η
      apply iSup_le
      intro he
      have hη : η = ω := by
        unfold envelopeGapHistory at he
        rw [ite_eq_left hw] at he
        split_ifs at he with hη
        exact Option.some.inj he
      rw [hη]
    · exact utility_le_upperHistoryEnvelope _ _ _ _
  · rw [ite_eq_right hw]
    apply top_le_iff.mp
    apply le_iSup_of_le (t, true)
    have he : envelopeGapHistory t (t, true) = envelopeGapHistory t ω := by
      simp [envelopeGapHistory, hw]
    exact le_iSup_of_le he (by simp [envelopeGapUtility])

/-- The law assigns geometric terminal times to zero-payoff histories. -/
noncomputable def envelopeGapLaw : Measure (ℕ × Bool) :=
  (geometricMeasure ⟨1 / 2, by norm_num⟩).map (fun n => (n, false))

/-- The counterexample law is a probability law. -/
theorem envelopeGapLaw_probability : IsProbabilityMeasure envelopeGapLaw :=
  by unfold envelopeGapLaw; infer_instance

attribute [instance] envelopeGapLaw_probability

/-- Utility has a global lower bound, as allowed in the footnote on p. 517. -/
theorem envelopeGapUtility_nonneg (ω : ℕ × Bool) : 0 ≤ envelopeGapUtility ω := by
  simp only [envelopeGapUtility]
  split <;> simp

/-- On every history in the law's support the upper envelopes eventually equal zero. -/
theorem envelopeGap_upper_tendsto (m : ℕ) :
    Tendsto (fun n => upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n (m, false))
      atTop (𝓝 (0 : EReal)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop m] with n hn
  simp [envelopeGap_upper, hn, envelopeGapUtility]

/-- The utility and convergence requirements hold almost surely, with upper bound zero. -/
theorem envelopeGap_full_probability :
    ∀ᵐ ω ∂envelopeGapLaw, envelopeGapUtility ω = 0 ∧
      Tendsto (fun n => upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n ω)
        atTop (𝓝 (envelopeGapUtility ω)) := by
  rw [envelopeGapLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (Set.to_countable _).measurableSet]
  exact Eventually.of_forall fun m => by
    constructor
    · simp [envelopeGapUtility]
    · simpa only [envelopeGapUtility, Bool.false_eq_true, ite_eq_right, not_false_eq_true]
        using envelopeGap_upper_tendsto m

/-- Every expected upper envelope is infinite, despite almost-sure convergence to zero. -/
theorem envelopeGap_expectation (t : ℕ) :
    extendedExpectation envelopeGapLaw
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t) = ⊤ := by
  let μ := geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)
  have hp : μ {t} ≠ 0 := by
    have hhalf : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
      intro he
      have := congrArg Subtype.val he
      norm_num at this
    rw [geometricMeasure_singleton hhalf]
    positivity
  have hi : (∫⁻ m, (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t
      (m, false)).toENNReal ∂μ) = ∞ := by
    rw [lintegral_countable']
    apply top_le_iff.mp
    have h := ENNReal.le_tsum (f := fun m =>
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t (m, false)).toENNReal *
        μ {m}) t
    simpa [envelopeGap_upper, hp] using h
  have hn : ∀ m, (-upperHistoryEnvelope envelopeGapHistory envelopeGapUtility t
      (m, false)).toENNReal = 0 := by
    intro m
    rw [envelopeGap_upper]
    split <;> simp [envelopeGapUtility]
  unfold extendedExpectation envelopeGapLaw
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [hi]
  simp only [hn, lintegral_zero, EReal.coe_ennreal_top, EReal.coe_ennreal_zero, sub_zero]

/-- The actual expected utility is zero. -/
theorem envelopeGap_value : extendedExpectation envelopeGapLaw envelopeGapUtility = 0 := by
  calc
    _ = extendedExpectation envelopeGapLaw (fun _ => (0 : EReal)) :=
      extendedExpectation_congr_ae _ (envelopeGap_full_probability.mono fun _ h => h.1)
    _ = _ := by simpa using extendedExpectation_const envelopeGapLaw 0

/-- The convergence of upper-envelope expectations asserted in the proof is false here. -/
theorem envelopeGap_no_expectation_convergence :
    ¬ Tendsto (fun n => extendedExpectation envelopeGapLaw
      (upperHistoryEnvelope envelopeGapHistory envelopeGapUtility n)) atTop
        (𝓝 (extendedExpectation envelopeGapLaw envelopeGapUtility)) := by
  simp only [envelopeGap_expectation, envelopeGap_value]
  intro h
  have he : (⊤ : EReal) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact EReal.top_ne_zero he

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal deterministic stopping history model

Kreps I, Appendix 6, pp. 497–499. There is one live history at each date. A pure
strategy specifies take or wait at every live history; after taking there are no
choices. Complete histories are the first decision index at which take occurs,
or never. Decision index n produces the book's take in period n + 1. Conditional
path laws, one-step transitions and their consistency are constructed explicitly.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory

/-- The first live decision at or after t at which the strategy takes, if there is one. -/
noncomputable def firstTake (σ : ℕ → Bool) (t : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ n, t ≤ n ∧ σ n = true then some (Nat.find h) else none

/-- A realized first-take index is no earlier than the current decision. -/
theorem firstTake_ge (σ : ℕ → Bool) (t n : ℕ) (h : firstTake σ t = some n) : t ≤ n := by
  classical
  unfold firstTake at h
  split_ifs at h with he
  · have hn := Option.some.inj h
    subst n
    exact (Nat.find_spec he).1

/-- Choosing take now makes the current date the first-take index. -/
theorem firstTake_now (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = true) :
    firstTake σ t = some t := by
  classical
  have he : ∃ n, t ≤ n ∧ σ n = true := ⟨t, le_rfl, hσ⟩
  rw [firstTake, dite_eq_left he]
  congr 1
  exact le_antisymm (Nat.find_min' he ⟨le_rfl, hσ⟩) (Nat.find_spec he).1

/-- Waiting now leaves exactly the first-take outcome of the next decision. -/
theorem firstTake_wait (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = false) :
    firstTake σ t = firstTake σ (t + 1) := by
  classical
  have he : (∃ n, t ≤ n ∧ σ n = true) ↔ ∃ n, t + 1 ≤ n ∧ σ n = true := by
    constructor
    · rintro ⟨n, hn, hs⟩
      refine ⟨n, ?_, hs⟩
      have hne : t ≠ n := by intro h; subst n; simp [hσ] at hs
      omega
    · rintro ⟨n, hn, hs⟩
      exact ⟨n, by omega, hs⟩
  by_cases h : ∃ n, t ≤ n ∧ σ n = true
  · have h' := he.mp h
    rw [firstTake, dite_eq_left h, firstTake, dite_eq_left h']
    congr 1
    apply le_antisymm
    · exact Nat.find_min' h ⟨by have := (Nat.find_spec h').1; omega, (Nat.find_spec h').2⟩
    · apply Nat.find_min' h'
      refine ⟨?_, (Nat.find_spec h).2⟩
      have hn := (Nat.find_spec h).1
      have hs := (Nat.find_spec h).2
      have hne : t ≠ Nat.find h := by intro hh; rw [← hh, hσ] at hs; contradiction
      omega
  · have h' : ¬ ∃ n, t + 1 ≤ n ∧ σ n = true := fun hh => h (he.mpr hh)
    rw [firstTake, dite_eq_right h, firstTake, dite_eq_right h']

/-- The never-take strategy has the never-take complete history at every live date. -/
theorem firstTake_never (t : ℕ) : firstTake (fun _ => false) t = none := by
  classical
  simp [firstTake]

/-- Taking at a prescribed future decision realizes that exact complete history. -/
theorem firstTake_prescribed (t n : ℕ) (hn : t ≤ n) :
    firstTake (fun k => decide (k = n)) t = some n := by
  classical
  have he : ∃ k, t ≤ k ∧ decide (k = n) = true := ⟨n, hn, by simp⟩
  rw [firstTake, dite_eq_left he]
  congr 1
  simpa only [decide_eq_true_eq] using (Nat.find_spec he).2

/-- Before date t the observation is either still waiting or an earlier take index. -/
def stopObservation (t : ℕ) : Option ℕ → Option (Fin t)
  | none => none
  | some n => if h : n < t then some ⟨n, h⟩ else none

/-- An outcome chosen from a live history preserves that history's earlier waits. -/
theorem stopObservation_firstTake (σ : ℕ → Bool) (t : ℕ) :
    stopObservation t (firstTake σ t) = none := by
  cases he : firstTake σ t with
  | none => rfl
  | some n =>
      have hn := firstTake_ge σ t n he
      simp [stopObservation, Nat.not_lt.mpr hn]

/-- The conditional complete history after a live or previously stopped observation. -/
noncomputable def stoppingOutcome (σ : ℕ → Bool) (t : ℕ) : Option (Fin t) → Option ℕ
  | none => firstTake σ t
  | some n => some n.val

/-- Conditional complete histories agree with the current observation. -/
theorem stoppingOutcome_support (σ : ℕ → Bool) (t : ℕ) (h : Option (Fin t)) :
    stopObservation t (stoppingOutcome σ t h) = h := by
  cases h with
  | none => exact stopObservation_firstTake σ t
  | some n => simp [stoppingOutcome, stopObservation, n.isLt]

/-- Taking now records the current take index at the next date. -/
theorem stopObservation_next_take (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = true) :
    stopObservation (t + 1) (firstTake σ t) = some ⟨t, by omega⟩ := by
  rw [firstTake_now σ t hσ]
  simp [stopObservation]

/-- Waiting now leaves the next observation live. -/
theorem stopObservation_next_wait (σ : ℕ → Bool) (t : ℕ) (hσ : σ t = false) :
    stopObservation (t + 1) (firstTake σ t) = none := by
  rw [firstTake_wait σ t hσ]
  exact stopObservation_firstTake σ (t + 1)

/-- Recomputing a strategy's path after one realized transition gives the same complete history. -/
theorem stoppingOutcome_consistent (σ : ℕ → Bool) (t : ℕ) (h : Option (Fin t)) :
    stoppingOutcome σ (t + 1) (stopObservation (t + 1) (stoppingOutcome σ t h)) =
      stoppingOutcome σ t h := by
  cases h with
  | none =>
      change stoppingOutcome σ (t + 1) (stopObservation (t + 1) (firstTake σ t)) = _
      cases hs : σ t with
      | false => rw [stopObservation_next_wait σ t hs]; exact (firstTake_wait σ t hs).symm
      | true =>
          rw [stopObservation_next_take σ t hs]
          exact (firstTake_now σ t hs).symm
  | some n =>
      simp only [stoppingOutcome]
      simp [stopObservation, show n.val < t + 1 by omega]

variable [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))]

/-- The stopping problem's actual deterministic path and transition probability kernels. -/
noncomputable def stoppingProblem :
    SignedPathProblem (Option ℕ) (fun t => Option (Fin t)) (ℕ → Bool) where
  path := fun σ t => Kernel.deterministic (stoppingOutcome σ t) (measurable_of_countable _)
  next := fun σ t => Kernel.deterministic
    (fun h => stopObservation (t + 1) (stoppingOutcome σ t h)) (measurable_of_countable _)
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := stopObservation
  history_measurable := fun _ => measurable_of_countable _
  support := fun σ t h => by
    rw [Kernel.deterministic_apply]
    exact (ae_eq_dirac (a := stoppingOutcome σ t h) (stopObservation t)).mono
      fun _ he => he.trans (stoppingOutcome_support σ t h)
  tower := fun σ t => by
    rw [Kernel.deterministic_comp_deterministic]
    congr 1
    funext h
    exact stoppingOutcome_consistent σ t h

omit [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))] in
/-- A Dirac law evaluates every extended payoff exactly, including infinite endpoints. -/
theorem extendedExpectation_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (u : Ω → EReal) (ω : Ω) :
    extendedExpectation (Measure.dirac ω) u = u ω := by
  calc
    _ = extendedExpectation (Measure.dirac ω) (fun _ => u ω) :=
      extendedExpectation_congr_ae _ (ae_eq_dirac (a := ω) u)
    _ = _ := extendedExpectation_const_ereal _ _

/-- The conditional stopping value is the utility of its explicitly constructed complete history. -/
theorem stoppingProblem_value (u : Option ℕ → EReal) (σ : ℕ → Bool) (t : ℕ)
    (h : Option (Fin t)) :
    signedPathValue stoppingProblem u σ t h = u (stoppingOutcome σ t h) := by
  unfold signedPathValue stoppingProblem
  rw [Kernel.deterministic_apply, extendedExpectation_dirac]

/-- One-step expected continuation values are evaluated at the actual next history. -/
theorem stoppingProblem_next (t : ℕ) (v : Option (Fin (t + 1)) → EReal)
    (σ : ℕ → Bool) (h : Option (Fin t)) :
    extendedExpectation (stoppingProblem.next σ t h) v =
      v (stopObservation (t + 1) (stoppingOutcome σ t h)) := by
  change extendedExpectation (Measure.dirac _) v = _
  exact extendedExpectation_dirac v _

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two literal stopping counterexamples

Kreps I, Appendix 6, pp. 497–499. `StoppingPaths` constructs actual conditional
path laws for every pure take/wait strategy, including choices after every live
history. Decision index n is the book's take in period n+1, so the first payoff
is `(n+2)/(n+3)`; never taking gives zero. The optimal value is one, approached
but never attained. Never taking is the unique conserving strategy, yet is
neither optimal nor unimprovable.

In the second example every take gives minus one and never taking gives zero.
Never taking is optimal at every history. Always taking is unimprovable and
strictly suboptimal at every live history. The even-date policy supplies a
distinct unimprovable example, through a general cofinal-taking result.
-/

namespace Kreps.DynamicChoice
open MeasureTheory ProbabilityTheory Filter Topology

/-- The literal increasing finite take payoff, with zero utility for never taking. -/
noncomputable def risingStopUtility : Option ℕ → EReal
  | none => 0
  | some n => (((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ)

/-- The literal loss of one upon any take, with zero utility for never taking. -/
noncomputable def lossStopUtility : Option ℕ → EReal
  | none => 0
  | some _ => -1

/-- Every complete history gives strictly less than the supremal utility one. -/
theorem risingStopUtility_lt_one (ω : Option ℕ) : risingStopUtility ω < 1 := by
  cases ω with
  | none => norm_num [risingStopUtility]
  | some n =>
      change ((((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ) : EReal) < ((1 : ℝ) : EReal)
      apply EReal.coe_lt_coe_iff.mpr
      apply (div_lt_one (by positivity)).mpr
      linarith

variable [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))]

/-- After stopping, all strategies have the same fixed value. -/
theorem stopping_optimal_stopped (u : Option ℕ → EReal) (t : ℕ) (n : Fin t) :
    signedOptimalValue stoppingProblem u t (some n) = u (some n.val) := by
  simp [signedOptimalValue, stoppingProblem_value, stoppingOutcome]

/-- No actual strategy attains one from a live history. -/
theorem rising_stopping_value_lt_one (σ : ℕ → Bool) (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility σ t none < 1 := by
  rw [stoppingProblem_value]
  exact risingStopUtility_lt_one _

/-- Taking sufficiently late approaches one, so the actual supremal conditional value is one. -/
theorem rising_stopping_optimal_value (t : ℕ) :
    signedOptimalValue stoppingProblem risingStopUtility t none = 1 := by
  apply le_antisymm
  · exact iSup_le fun σ => (rising_stopping_value_lt_one σ t).le
  · have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ))
        atTop (𝓝 1) := by
      have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, add_assoc,
        show (2 : ℝ) + 1 = 3 from by norm_num] using h
    have he : Tendsto (fun n => risingStopUtility (some n)) atTop (𝓝 (1 : EReal)) := by
      simpa only [risingStopUtility, EReal.coe_one] using EReal.tendsto_coe.mpr hlim
    apply le_of_tendsto he
    filter_upwards [eventually_ge_atTop t] with n hn
    have hv := le_iSup (fun σ => signedPathValue stoppingProblem risingStopUtility σ t none)
      (fun k => decide (k = n))
    simpa only [signedOptimalValue, stoppingProblem_value, stoppingOutcome,
      firstTake_prescribed t n hn] using hv

/-- Never taking conserves the optimal continuation value at every history. -/
theorem rising_never_conserving :
    SignedConserving stoppingProblem risingStopUtility (fun _ => false) := by
  intro t h
  rw [stoppingProblem_next]
  cases h with
  | none => simp [stoppingOutcome, firstTake_never, stopObservation, rising_stopping_optimal_value]
  | some n =>
      simp [stopping_optimal_stopped, stoppingOutcome, stopObservation,
        show n.val < t + 1 by omega]

/-- The unique conserving strategy receives zero at every live history. -/
theorem rising_never_value (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility (fun _ => false) t none = 0 := by
  rw [stoppingProblem_value]
  simp [stoppingOutcome, firstTake_never, risingStopUtility]

/-- Never taking is the only conserving strategy in the first example. -/
theorem rising_conserving_iff (σ : ℕ → Bool) :
    SignedConserving stoppingProblem risingStopUtility σ ↔ σ = fun _ => false := by
  constructor
  · intro hs
    funext t
    cases ht : σ t with
    | false => rfl
    | true =>
        have hh := hs t none
        rw [rising_stopping_optimal_value, stoppingProblem_next] at hh
        change 1 = signedOptimalValue stoppingProblem risingStopUtility (t + 1)
          (stopObservation (t + 1) (firstTake σ t)) at hh
        rw [stopObservation_next_take σ t ht, stopping_optimal_stopped] at hh
        exact False.elim ((ne_of_lt (risingStopUtility_lt_one (some t))) hh.symm)
  · rintro rfl; exact rising_never_conserving

/-- No strategy is optimal from any live history in the first example. -/
theorem rising_no_optimum (σ : ℕ → Bool) (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility σ t none ≠
      signedOptimalValue stoppingProblem risingStopUtility t none := by
  rw [rising_stopping_optimal_value]
  exact (rising_stopping_value_lt_one σ t).ne

/-- Taking immediately improves upon the never-take strategy in one step. -/
theorem rising_never_not_unimprovable :
    ¬ SignedUnimprovable stoppingProblem risingStopUtility (fun _ => false) := by
  intro hs
  have h := hs (fun _ => true) 0 none
  rw [stoppingProblem_next, stoppingProblem_value] at h
  simp only [stoppingOutcome, firstTake_never, risingStopUtility] at h
  rw [stopObservation_next_take (fun _ => true) 0 rfl] at h
  norm_num [stoppingProblem_value, stoppingOutcome, firstTake_never, risingStopUtility] at h

/-- In the second example the optimal value at every live history is zero. -/
theorem loss_stopping_optimal_value (t : ℕ) :
    signedOptimalValue stoppingProblem lossStopUtility t none = 0 := by
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [stoppingProblem_value]
    cases stoppingOutcome σ t none <;> norm_num [lossStopUtility]
  · have h := le_iSup (fun σ => signedPathValue stoppingProblem lossStopUtility σ t none)
      (fun _ => false)
    simpa [signedOptimalValue, stoppingProblem_value, stoppingOutcome,
      firstTake_never, lossStopUtility] using h

/-- Never taking attains the optimal value at all live and stopped histories. -/
theorem loss_never_optimal (t : ℕ) (h : Option (Fin t)) :
    signedPathValue stoppingProblem lossStopUtility (fun _ => false) t h =
      signedOptimalValue stoppingProblem lossStopUtility t h := by
  cases h with
  | none => simp [stoppingProblem_value, stoppingOutcome, firstTake_never,
      lossStopUtility, loss_stopping_optimal_value]
  | some n => simp [stoppingProblem_value, stoppingOutcome, stopping_optimal_stopped]

/-- Always taking admits no profitable one-period deviation followed by that same plan. -/
theorem loss_always_unimprovable :
    SignedUnimprovable stoppingProblem lossStopUtility (fun _ => true) := by
  intro π t h
  rw [stoppingProblem_next, stoppingProblem_value]
  cases h with
  | none =>
      simp only [stoppingOutcome, lossStopUtility]
      cases ht : π t with
      | false =>
          rw [stopObservation_next_wait π t ht, stoppingProblem_value]
          simp [stoppingOutcome, firstTake_now, lossStopUtility]
      | true =>
          rw [stopObservation_next_take π t ht, stoppingProblem_value]
          simp [stoppingOutcome, firstTake_now, lossStopUtility]
  | some n =>
      simp [stoppingOutcome, stopObservation, show n.val < t + 1 by omega,
        stoppingProblem_value, lossStopUtility]

/-- The always-take strategy is strictly worse than the optimum at every live history. -/
theorem loss_always_not_optimal (t : ℕ) :
    signedPathValue stoppingProblem lossStopUtility (fun _ => true) t none <
      signedOptimalValue stoppingProblem lossStopUtility t none := by
  rw [loss_stopping_optimal_value, stoppingProblem_value]
  simp [stoppingOutcome, firstTake_now, lossStopUtility]

/-- Any plan that prescribes takes arbitrarily late incurs the loss at every live history. -/
theorem loss_cofinal_value {σ : ℕ → Bool}
    (hs : ∀ t, ∃ n, t ≤ n ∧ σ n = true) (t : ℕ) :
    signedPathValue stoppingProblem lossStopUtility σ t none = -1 := by
  rw [stoppingProblem_value]
  simp [stoppingOutcome, firstTake, hs t, lossStopUtility]

/-- Every cofinal-taking plan is unimprovable in the second example. -/
theorem loss_cofinal_unimprovable {σ : ℕ → Bool}
    (hs : ∀ t, ∃ n, t ≤ n ∧ σ n = true) :
    SignedUnimprovable stoppingProblem lossStopUtility σ := by
  have hv (t : ℕ) (h : Option (Fin t)) :
      signedPathValue stoppingProblem lossStopUtility σ t h = -1 := by
    cases h with
    | none => exact loss_cofinal_value hs t
    | some n => simp [stoppingProblem_value, stoppingOutcome, lossStopUtility]
  intro π t h
  rw [stoppingProblem_next, hv, hv]

/-- Taking on even decision indices is another unimprovable strategy, distinct from always
taking. -/
theorem loss_even_unimprovable :
    SignedUnimprovable stoppingProblem lossStopUtility (fun n => decide (n % 2 = 0)) ∧
      (fun n : ℕ => decide (n % 2 = 0)) ≠ (fun _ => true) := by
  constructor
  · apply loss_cofinal_unimprovable
    intro t
    exact ⟨2 * t, by omega, by simp⟩
  · intro he
    have hh := congrFun he 1
    norm_num at hh

end Kreps.DynamicChoice

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Binary transitions with history-dependent probabilities

Kreps I, Appendix 6, pp. 488, 510 and 530. Repeated branching and Bellman
verification retain arbitrary history dependence of the state, transitions and
rewards. Nonnegative bounded candidate values suffice for infinite-horizon
attainment when the discount factor is below one.
-/

namespace Kreps.DynamicChoice.BinaryControl

open Filter
open scoped Topology BigOperators

variable {H : Type*}

/-- Finite expectations under a binary transition with state-dependent probabilities. -/
noncomputable def expectation (p : H → ℝ) (step : H → Bool → H) :
    ℕ → (H → ℝ) → H → ℝ
  | 0, f, h => f h
  | n + 1, f, h => p h * expectation p step n f (step h false) +
      (1 - p h) * expectation p step n f (step h true)

variable (p : H → ℝ) (step : H → Bool → H)

/-- Every finite transition preserves constants. -/
theorem expectation_const (n : ℕ) (c : ℝ) (h : H) :
    expectation p step n (fun _ => c) h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- Finite expectations preserve addition. -/
theorem expectation_add (n : ℕ) (f g : H → ℝ) (h : H) :
    expectation p step n (fun k => f k + g k) h =
      expectation p step n f h + expectation p step n g h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- Finite expectations commute with scalar multiplication. -/
theorem expectation_mul (n : ℕ) (c : ℝ) (f : H → ℝ) (h : H) :
    expectation p step n (fun k => c * f k) h = c * expectation p step n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- The last transition can be integrated after all preceding transitions. -/
theorem expectation_succ_end (n : ℕ) (f : H → ℝ) (h : H) :
    expectation p step n (fun k => p k * f (step k false) +
      (1 - p k) * f (step k true)) h = expectation p step (n + 1) f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]

variable (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1)

include hp in
/-- Probabilistic branching preserves pointwise order. -/
theorem expectation_mono (n : ℕ) {f g : H → ℝ} (hfg : ∀ h, f h ≤ g h)
    (h : H) : expectation p step n f h ≤ expectation p step n g h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp h).1)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hp h).2))

include hp in
/-- Nonnegative rewards have nonnegative expected values. -/
theorem expectation_nonneg (n : ℕ) {f : H → ℝ} (hf : ∀ h, 0 ≤ f h) (h : H) :
    0 ≤ expectation p step n f h := by
  simpa only [expectation_const] using expectation_mono p step hp n hf h

/-- Expected utility before a finite horizon. -/
noncomputable def truncation (δ : ℝ) (r : H → ℝ) (N : ℕ) (h : H) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * expectation p step n r h

include hp in
/-- A one-step Bellman bound survives taking preceding expectations. -/
theorem expected_bellman_bound (δ : ℝ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (n : ℕ) (h : H) :
    expectation p step n r h + δ * expectation p step (n + 1) V h ≤
      expectation p step n V h := by
  have he := expectation_mono p step hp n hb h
  rw [expectation_add, expectation_mul, expectation_succ_end] at he
  exact he

include hp in
/-- Telescoping the Bellman inequality bounds every finite policy payoff. -/
theorem truncation_bound {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (N : ℕ) (h : H) :
    truncation p step δ r N h + δ ^ N * expectation p step N V h ≤ V h := by
  induction N with
  | zero => simp [truncation, expectation]
  | succ N ih =>
      have he := mul_le_mul_of_nonneg_left
        (expected_bellman_bound p step hp δ r V hb N h) (pow_nonneg hδ N)
      simp only [truncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

include hp in
/-- A nonnegative candidate bounds the truncated payoff itself. -/
theorem truncation_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (N : ℕ) (h : H) :
    truncation p step δ r N h ≤ V h := by
  have ht := truncation_bound p step hp hδ r V hb N h
  have hn := mul_nonneg (pow_nonneg hδ N) (expectation_nonneg p step hp N hV h)
  linarith

include hp in
/-- Nonnegative rewards satisfying the Bellman bound have a summable expectation series. -/
theorem rewards_summable {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (h : H) :
    Summable (fun n => δ ^ n * expectation p step n r h) :=
  summable_of_sum_range_le
    (fun n => mul_nonneg (pow_nonneg hδ n) (expectation_nonneg p step hp n hr h))
    (fun N => truncation_le p step hp hδ r V hV hb N h)

include hp in
/-- The full infinite expected payoff of an arbitrary history policy obeys the Bellman bound. -/
theorem total_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (h : H) :
    (∑' n, δ ^ n * expectation p step n r h) ≤ V h :=
  (rewards_summable p step hp hδ r V hr hV hb h).tsum_le_of_sum_range_le
    (fun N => truncation_le p step hp hδ r V hV hb N h)

/-- Bellman equality telescopes exactly, without requiring stationarity of the policy. -/
theorem truncation_eq (δ : ℝ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) = V h) (N : ℕ) (h : H) :
    truncation p step δ r N h + δ ^ N * expectation p step N V h = V h := by
  induction N with
  | zero => simp [truncation, expectation]
  | succ N ih =>
      have he := congrArg (fun f => expectation p step N f h) (funext hb)
      rw [expectation_add, expectation_mul, expectation_succ_end] at he
      have hem := congrArg (fun x => δ ^ N * x) he
      simp only [truncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

include hp in
/-- A bounded nonnegative Bellman solution is attained by its equality policy. -/
theorem total_eq {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h) (hM : ∀ h, V h ≤ M)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) = V h) (h : H) :
    (∑' n, δ ^ n * expectation p step n r h) = V h := by
  have hs := rewards_summable p step hp hδ r V hr hV (fun k => (hb k).le) h
  have ht : Tendsto (fun n => δ ^ n * expectation p step n V h) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => mul_nonneg (pow_nonneg hδ n) (expectation_nonneg p step hp n hV h))
      (fun n => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const M)
    simpa only [expectation_const] using expectation_mono p step hp n hM h
  have he := hs.hasSum.tendsto_sum_nat.add ht
  simp only [add_zero] at he
  have hf : (fun N => (∑ n ∈ Finset.range N, δ ^ n * expectation p step n r h) +
      δ ^ N * expectation p step N V h) = fun _ => V h :=
    funext (fun N => truncation_eq p step δ r V hb N h)
  rw [hf] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

/-- The fair-return expectation used for the earlier savings example is an exact special case. -/
theorem fair_expectation (n : ℕ) (f : List Bool → ℝ) (h : List Bool) :
    expectation (fun _ => 1 / 2) (fun k b => b :: k) n f h = binaryExpectation n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, binaryExpectation, ih]; ring

end Kreps.DynamicChoice.BinaryControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Probability laws for binary controlled histories

Kreps I, Appendix 6, pp. 492–494 and 514–516. Countable states may encode the
entire observed history and past actions. The infinite path law is constructed
from the transition probabilities, and finite expectations are identified with
its coordinate integrals. Nonnegative discounted rewards are integrated by Tonelli.
-/

namespace Kreps.DynamicChoice.BinaryControl

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable {H : Type*} [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H]
variable (q : H → Set.Icc (0 : ℝ) 1) (step : H → Bool → H)

/-- The probability kernel of the next binary observation and resulting controlled state. -/
noncomputable def transition (t : ℕ) :
    Kernel (PartialHistory (fun _ => H) t) H where
  toFun := fun h => ENNReal.ofReal (q (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) •
      Measure.dirac (step (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) false) +
    ENNReal.ofReal (1 - (q (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) : ℝ)) •
      Measure.dirac (step (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) true)
  measurable' := measurable_of_countable _

/-- Each controlled transition has total mass one. -/
theorem transition_isMarkov (t : ℕ) : IsMarkovKernel (transition q step t) := by
  constructor
  intro h
  constructor
  simp only [transition, Kernel.coe_mk, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (q _).property.1 (sub_nonneg.mpr (q _).property.2)]
  simp

attribute [instance] transition_isMarkov

/-- The infinite probability law starting from any observed controlled history. -/
noncomputable def pathLaw (h : H) : Measure (ℕ → H) :=
  conditionalPathLaw (transition q step) 0 (fun _ => h)

/-- The constructed path law is a probability measure. -/
theorem pathLaw_probability (h : H) : IsProbabilityMeasure (pathLaw q step h) :=
  inferInstanceAs
    (IsProbabilityMeasure (conditionalPathLaw (transition q step) 0 (fun _ => h)))

attribute [instance] pathLaw_probability

/-- Nonnegative finite expectation under the controlled binary transitions. -/
noncomputable def nonnegativeExpectation : ℕ → (H → ℝ≥0∞) → H → ℝ≥0∞
  | 0, f, h => f h
  | n + 1, f, h => ENNReal.ofReal (q h) * nonnegativeExpectation n f (step h false) +
      ENNReal.ofReal (1 - (q h : ℝ)) * nonnegativeExpectation n f (step h true)

omit [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- Real and extended nonnegative finite expectations agree. -/
theorem expectation_ofReal (n : ℕ) (f : H → ℝ) (hf : ∀ h, 0 ≤ f h) (h : H) :
    ENNReal.ofReal (expectation (fun k => q k) step n f h) =
      nonnegativeExpectation q step n (fun k => ENNReal.ofReal (f k)) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [expectation, ENNReal.ofReal_add
        (mul_nonneg (q h).property.1
          (expectation_nonneg (fun k => q k) step (fun k => (q k).property) n hf _))
        (mul_nonneg (sub_nonneg.mpr (q h).property.2)
          (expectation_nonneg (fun k => q k) step (fun k => (q k).property) n hf _))]
      simp only [ENNReal.ofReal_mul (q h).property.1,
        ENNReal.ofReal_mul (sub_nonneg.mpr (q h).property.2), nonnegativeExpectation, ih]

/-- A constructed path's finite-date expectation is exactly repeated controlled branching. -/
theorem pathLaw_coordinate (f : H → ℝ≥0∞) (n a : ℕ)
    (h : PartialHistory (fun _ => H) a) :
    (∫⁻ ω, f (ω (a + n)) ∂conditionalPathLaw (transition q step) a h) =
      nonnegativeExpectation q step n f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction n generalizing a h with
  | zero =>
      have he : ∀ᵐ ω ∂conditionalPathLaw (transition q step) a h,
          f (ω (a + 0)) = f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
        filter_upwards [conditionalPathLaw_support (transition q step) a h] with ω hω
        exact congrArg f (congrFun hω ⟨a, Finset.mem_Iic.mpr le_rfl⟩)
      rw [lintegral_congr_ae he]
      simp [nonnegativeExpectation]
  | succ n ih =>
      have hm : Measurable (fun ω : ℕ → H => f (ω (a + (n + 1)))) :=
        (measurable_of_countable f).comp (measurable_pi_apply _)
      rw [conditionalPathLaw_lintegral (transition q step) (Nat.le_succ a) h hm]
      have he : (fun k => ∫⁻ ω, f (ω (a + (n + 1)))
          ∂conditionalPathLaw (transition q step) (a + 1) k) =
          fun k => nonnegativeExpectation q step n f
            (k ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
        funext k
        rw [show a + (n + 1) = (a + 1) + n by omega]
        exact ih (a + 1) k
      rw [he]
      have hmap := congrArg
        (fun κ : Kernel (PartialHistory (fun _ => H) a) (H) => κ h)
        (Kernel.map_partialTraj_succ_self (X := fun _ => H)
          (κ := (transition q step)) a)
      rw [Kernel.map_apply _ (measurable_pi_apply _)] at hmap
      rw [← lintegral_map (measurable_of_countable _)
        (measurable_pi_apply _), hmap]
      change (∫⁻ k, nonnegativeExpectation q step n f k
        ∂(ENNReal.ofReal (q (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩)) •
          Measure.dirac (step (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) false) +
          ENNReal.ofReal (1 - (q (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) : ℝ)) •
          Measure.dirac (step (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) true))) = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      simp [nonnegativeExpectation]


/-- A reward is realized at the next state, after the current random observation. -/
noncomputable def pathPayoff (δ : ℝ) (r : H → ℝ) (ω : ℕ → H) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (δ ^ n * r (ω (n + 1)))

/-- Actual expected infinite rewards equal the sum of conditional expected period rewards. -/
theorem pathPayoff_expectation {δ : ℝ} (hδ : 0 ≤ δ) (r : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (h : H)
    (hs : Summable (fun n => δ ^ n * expectation (fun k => q k) step n
      (fun k => (q k : ℝ) * r (step k false) +
        (1 - (q k : ℝ)) * r (step k true)) h)) :
    (∫⁻ ω, pathPayoff δ r ω ∂pathLaw q step h) =
      ENNReal.ofReal (∑' n, δ ^ n * expectation (fun k => q k) step n
        (fun k => (q k : ℝ) * r (step k false) +
          (1 - (q k : ℝ)) * r (step k true)) h) := by
  have hm n : Measurable (fun ω : ℕ → H =>
      ENNReal.ofReal (δ ^ n * r (ω (n + 1)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_of_countable r).comp (measurable_pi_apply _)))
  have he n := pathLaw_coordinate q step (fun k => ENNReal.ofReal (r k)) (n + 1) 0
    (fun _ => h)
  simp only [zero_add] at he
  have hp k := (q k).property
  have hmean k : 0 ≤ (q k : ℝ) * r (step k false) +
      (1 - (q k : ℝ)) * r (step k true) :=
    add_nonneg (mul_nonneg (hp k).1 (hr _))
      (mul_nonneg (sub_nonneg.mpr (hp k).2) (hr _))
  simp only [pathPayoff]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (pow_nonneg hδ n)
      (expectation_nonneg (fun k => q k) step hp n hmean h)) hs]
  apply tsum_congr
  intro n
  simp_rw [ENNReal.ofReal_mul (pow_nonneg hδ n)]
  rw [lintegral_const_mul _ (by fun_prop)]
  change ENNReal.ofReal (δ ^ n) *
      (∫⁻ ω, ENNReal.ofReal (r (ω (n + 1)))
        ∂conditionalPathLaw (transition q step) 0 (fun _ => h)) = _
  rw [he n, ← expectation_ofReal q step (n + 1) r hr h,
    expectation_succ_end]

end Kreps.DynamicChoice.BinaryControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-button machine

Kreps I, Appendix 6, Example 6, pp. 488 and 514–516; Problem 8, p. 530.
False denotes button X and signal A; true denotes button Y and signal B.
Histories record both the chosen button and the observed signal. The parameter
`dependent = true` gives the original action-and-signal transition; false gives
Problem 8(a)'s action-only transition. All four literal rewards are retained.
-/

namespace Kreps.DynamicChoice.ButtonMachine

open BinaryControl MeasureTheory
open scoped ENNReal

/-- The state determining the next signal probability, including the initial AX condition. -/
def high (dependent : Bool) : List (Bool × Bool) → Bool
  | [] => true
  | (a, b) :: _ => !a && (!dependent || !b)

/-- Probability of signal A in the two possible predictive states. -/
noncomputable def probability (s : Bool) : Set.Icc (0 : ℝ) 1 :=
  if s then ⟨3 / 4, by constructor <;> norm_num⟩
  else ⟨1 / 5, by constructor <;> norm_num⟩

/-- The four payments in the book's table. -/
def payment (a b : Bool) : ℝ := if a then (if b then 5 else 15) else (if b then 0 else 10)

/-- State resulting from the chosen action and the as-yet unobserved signal. -/
def nextHigh (dependent a b : Bool) : Bool := !a && (!dependent || !b)

/-- Expected current reward and discounted continuation before observing the signal. -/
noncomputable def oneStep (δ : ℝ) (dependent s a : Bool) (V : Bool → ℝ) : ℝ :=
  (probability s : ℝ) * (payment a false + δ * V (nextHigh dependent a false)) +
    (1 - (probability s : ℝ)) * (payment a true + δ * V (nextHigh dependent a true))

/-- Value of always pressing Y, for either transition specification. -/
noncomputable def valueY (δ : ℝ) (s : Bool) : ℝ :=
  7 / (1 - δ) + if s then 11 / 2 else 0

/-- Value of always pressing X in the action-only version of Problem 8(a). -/
noncomputable def valueX (δ : ℝ) (s : Bool) : ℝ :=
  (2 + 11 * δ / 2) / (1 - δ) + if s then 11 / 2 else 0

/-- The constant-Y strategy solves its exact Bellman equations in both versions. -/
theorem valueY_equation {δ : ℝ} (hδ : δ < 1) (dependent s : Bool) :
    oneStep δ dependent s true (valueY δ) = valueY δ s := by
  have hd : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hδ)
  cases dependent <;> cases s <;>
    simp [oneStep, probability, payment, nextHigh, valueY] <;> field_simp <;> ring

/-- With signal-dependent transitions, Y dominates X in the Bellman comparison at every discount. -/
theorem valueY_bellman_dependent {δ : ℝ} (hδ' : δ < 1) (s a : Bool) :
    oneStep δ true s a (valueY δ) ≤ valueY δ s := by
  have he : (1 - δ) * (7 / (1 - δ)) = (7 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueY] <;>
    nlinarith

/-- In the action-only version, Y is optimal when the discount is at most 10/11. -/
theorem valueY_bellman_action {δ : ℝ} (hδ' : δ < 1)
    (hc : δ ≤ 10 / 11) (s a : Bool) :
    oneStep δ false s a (valueY δ) ≤ valueY δ s := by
  have he : (1 - δ) * (7 / (1 - δ)) = (7 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueY] <;>
    nlinarith

/-- The constant-X strategy solves the action-only Bellman equations. -/
theorem valueX_equation {δ : ℝ} (hδ : δ < 1) (s : Bool) :
    oneStep δ false s false (valueX δ) = valueX δ s := by
  have hd : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hδ)
  cases s <;> simp [oneStep, probability, payment, nextHigh, valueX] <;> field_simp <;> ring

/-- In the action-only version, X is optimal when the discount is at least 10/11. -/
theorem valueX_bellman_action {δ : ℝ} (hδ' : δ < 1)
    (hc : 10 / 11 ≤ δ) (s a : Bool) :
    oneStep δ false s a (valueX δ) ≤ valueX δ s := by
  have he : (1 - δ) * ((2 + 11 * δ / 2) / (1 - δ)) = (2 + 11 * δ / 2 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueX] <;>
    nlinarith

/-- Every finite history can determine its own button choice. -/
abbrev Policy := List (Bool × Bool) → Bool

/-- The observed history includes the chosen action and the random signal. -/
def step (σ : Policy) (h : List (Bool × Bool)) (b : Bool) : List (Bool × Bool) :=
  (σ h, b) :: h

/-- Expected current payment before the random signal is observed. -/
noncomputable def reward (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) : ℝ :=
  (probability (high dependent h) : ℝ) * payment (σ h) false +
    (1 - (probability (high dependent h) : ℝ)) * payment (σ h) true

/-- The history transition induces exactly the two-state Bellman expression. -/
theorem history_bellman (δ : ℝ) (dependent : Bool) (σ : Policy) (V : Bool → ℝ)
    (h : List (Bool × Bool)) :
    reward dependent σ h + δ *
      ((probability (high dependent h) : ℝ) * V (high dependent (step σ h false)) +
       (1 - (probability (high dependent h) : ℝ)) * V (high dependent (step σ h true))) =
      oneStep δ dependent (high dependent h) (σ h) V := by
  simp only [reward, step, high, nextHigh, oneStep]
  ring

/-- The literal expected payment is nonnegative for every history policy. -/
theorem reward_nonneg (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    0 ≤ reward dependent σ h := by
  unfold reward
  cases high dependent h <;> cases σ h <;> norm_num [probability, payment]

/-- Expected discounted payoff as the sum of all finite-date expectations. -/
noncomputable def total (δ : ℝ) (dependent : Bool) (σ : Policy)
    (h : List (Bool × Bool)) : ℝ :=
  ∑' n, δ ^ n * expectation (fun k => probability (high dependent k)) (step σ) n
    (reward dependent σ) h

/-- Every full-history policy is bounded by the two-state Bellman certificate. -/
theorem total_le_certificate {δ : ℝ} (hδ : 0 ≤ δ) (dependent : Bool) (V : Bool → ℝ)
    (hV : ∀ s, 0 ≤ V s) (hb : ∀ s a, oneStep δ dependent s a V ≤ V s)
    (σ : Policy) (h : List (Bool × Bool)) : total δ dependent σ h ≤ V (high dependent h) := by
  apply BinaryControl.total_le _ _ (fun k => (probability (high dependent k)).property)
    hδ _ _ (reward_nonneg dependent σ) (fun k => hV _) _ h
  intro k
  rw [history_bellman]
  exact hb _ _

/-- Equality policies attain a bounded two-state Bellman certificate on the infinite horizon. -/
theorem total_eq_certificate {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (V : Bool → ℝ) (hV : ∀ s, 0 ≤ V s) (hM : ∀ s, V s ≤ M)
    (a : Bool) (hb : ∀ s, oneStep δ dependent s a V = V s)
    (h : List (Bool × Bool)) : total δ dependent (fun _ => a) h = V (high dependent h) := by
  apply BinaryControl.total_eq _ _ (fun k => (probability (high dependent k)).property)
    hδ hδ' _ _ (reward_nonneg dependent _) (fun k => hV _) (fun k => hM _) _ h
  intro k
  rw [history_bellman]
  exact hb _

/-- Nonnegative boundedness of the constant-Y candidate follows from the discount bound. -/
theorem valueY_bounds {δ : ℝ} (hδ : δ < 1) (s : Bool) :
    0 ≤ valueY δ s ∧ valueY δ s ≤ 7 / (1 - δ) + 11 / 2 := by
  have hp : 0 ≤ (7 : ℝ) / (1 - δ) := div_nonneg (by norm_num) (sub_nonneg.mpr hδ.le)
  cases s <;> norm_num [valueY] <;> linarith

/-- The constant-X candidate is also bounded and nonnegative. -/
theorem valueX_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (s : Bool) :
    0 ≤ valueX δ s ∧ valueX δ s ≤ (2 + 11 * δ / 2) / (1 - δ) + 11 / 2 := by
  have hp : 0 ≤ (2 + 11 * δ / 2) / (1 - δ) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hδ'.le)
  cases s <;> norm_num [valueX] <;> linarith

/-- Always Y attains its exact infinite value in either transition specification. -/
theorem alwaysY_total {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (dependent : Bool)
    (h : List (Bool × Bool)) : total δ dependent (fun _ => true) h = valueY δ (high dependent h) :=
  total_eq_certificate hδ hδ' dependent _ (fun s => (valueY_bounds hδ' s).1)
    (fun s => (valueY_bounds hδ' s).2) true (valueY_equation hδ' dependent) h

/-- Always X attains its exact infinite value in the action-only version. -/
theorem alwaysX_total {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (h : List (Bool × Bool)) :
    total δ false (fun _ => false) h = valueX δ (high false h) :=
  total_eq_certificate hδ hδ' false _ (fun s => (valueX_bounds hδ hδ' s).1)
    (fun s => (valueX_bounds hδ hδ' s).2) false (valueX_equation hδ') h

/-- Original Example 6 and Problem 8(b): always Y is optimal at every admissible discount. -/
theorem signal_dependent_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) : total δ true σ h ≤ total δ true (fun _ => true) h := by
  rw [alwaysY_total hδ hδ']
  exact total_le_certificate hδ true _ (fun s => (valueY_bounds hδ' s).1)
    (valueY_bellman_dependent hδ') σ h

/-- Problem 8(a), lower-discount regime, including the zero-discount endpoint and tie. -/
theorem action_only_Y_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (hc : δ ≤ 10 / 11)
    (σ : Policy) (h : List (Bool × Bool)) :
    total δ false σ h ≤ total δ false (fun _ => true) h := by
  rw [alwaysY_total hδ hδ']
  exact total_le_certificate hδ false _ (fun s => (valueY_bounds hδ' s).1)
    (valueY_bellman_action hδ' hc) σ h

/-- Problem 8(a), higher-discount regime, with both constant actions optimal at the threshold. -/
theorem action_only_X_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (hc : 10 / 11 ≤ δ)
    (σ : Policy) (h : List (Bool × Bool)) :
    total δ false σ h ≤ total δ false (fun _ => false) h := by
  rw [alwaysX_total hδ hδ']
  exact total_le_certificate hδ false _ (fun s => (valueX_bounds hδ hδ' s).1)
    (valueX_bellman_action hδ' hc) σ h

/-- Realized payment recorded after the button and signal have been observed. -/
def realizedPayment : List (Bool × Bool) → ℝ
  | [] => 0
  | (a, b) :: _ => payment a b

/-- All four realized payments are nonnegative. -/
theorem realizedPayment_nonneg (h : List (Bool × Bool)) : 0 ≤ realizedPayment h := by
  cases h with
  | nil => simp [realizedPayment]
  | cons a h => rcases a with ⟨a, b⟩; cases a <;> cases b <;> norm_num [realizedPayment, payment]

/-- Expected payments are uniformly at most the largest literal payment, fifteen. -/
theorem reward_le (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    reward dependent σ h ≤ 15 := by
  unfold reward
  cases high dependent h <;> cases σ h <;> norm_num [probability, payment]

/-- Every history-dependent policy has a finite discounted expectation series. -/
theorem total_summable {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    Summable (fun n => δ ^ n * expectation (fun k => probability (high dependent k))
      (step σ) n (reward dependent σ) h) := by
  apply ((summable_geometric_of_lt_one hδ hδ').mul_right (15 : ℝ)).of_norm_bounded
  intro n
  have hp k := (probability (high dependent k)).property
  have hnon := expectation_nonneg _ (step σ) hp n (reward_nonneg dependent σ) h
  have hbound := expectation_mono _ (step σ) hp n (reward_le dependent σ) h
  rw [expectation_const] at hbound
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ, Real.norm_of_nonneg hnon]
  exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hδ n)

variable [MeasurableSpace (List (Bool × Bool))]
  [MeasurableSingletonClass (List (Bool × Bool))]

/-- Actual expected infinite discounted payments under the law generated by the policy. -/
noncomputable def expectedPayoff (δ : ℝ) (dependent : Bool) (σ : Policy)
    (h : List (Bool × Bool)) : ℝ≥0∞ :=
  ∫⁻ ω, pathPayoff δ realizedPayment ω
    ∂pathLaw (fun k => probability (high dependent k)) (step σ) h

/-- Finite-date calculations agree with the constructed law of full infinite observed histories. -/
theorem expectedPayoff_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    expectedPayoff δ dependent σ h = ENNReal.ofReal (total δ dependent σ h) := by
  exact pathPayoff_expectation _ _ hδ realizedPayment realizedPayment_nonneg h
    (total_summable hδ hδ' dependent σ h)

/-- Example 6: always pressing Y maximizes the actual expected infinite payoff at discount .98. -/
theorem example_6_optimal (σ : Policy) :
    expectedPayoff (49 / 50) true σ [] ≤ expectedPayoff (49 / 50) true (fun _ => true) [] := by
  rw [expectedPayoff_eq (by norm_num) (by norm_num),
    expectedPayoff_eq (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (signal_dependent_optimal (by norm_num) (by norm_num) σ [])

/-- Example 6 starts from AX and has optimal expected payoff $355.50. -/
theorem example_6_value :
    expectedPayoff (49 / 50) true (fun _ => true) [] = ENNReal.ofReal (711 / 2) := by
  rw [expectedPayoff_eq (by norm_num) (by norm_num), alwaysY_total (by norm_num) (by norm_num)]
  norm_num [high, valueY]

/-- Problem 8(b) for every discount in [0,1), and after every observed history. -/
theorem problem_8b {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) :
    expectedPayoff δ true σ h ≤ expectedPayoff δ true (fun _ => true) h := by
  rw [expectedPayoff_eq hδ hδ', expectedPayoff_eq hδ hδ']
  exact ENNReal.ofReal_le_ofReal (signal_dependent_optimal hδ hδ' σ h)

/-- Problem 8(a): the action-only model switches at discount 10/11, with the tie included. -/
theorem problem_8a {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) :
    (δ ≤ 10 / 11 → expectedPayoff δ false σ h ≤ expectedPayoff δ false (fun _ => true) h) ∧
    (10 / 11 ≤ δ → expectedPayoff δ false σ h ≤ expectedPayoff δ false (fun _ => false) h) := by
  simp only [expectedPayoff_eq hδ hδ']
  exact ⟨fun hc => ENNReal.ofReal_le_ofReal (action_only_Y_optimal hδ hδ' hc σ h),
    fun hc => ENNReal.ofReal_le_ofReal (action_only_X_optimal hδ hδ' hc σ h)⟩

end Kreps.DynamicChoice.ButtonMachine

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal policy-iteration calculations

Kreps I, Appendix 6, pp. 515–516. Exact fractions certify the printed two-decimal
values and one-step deviations from always X. The improving policy first uses
X only after AX, then switches to always Y. Values are proved on the full infinite
horizon, not merely postulated as solutions to the finite linear system.
-/

namespace Kreps.DynamicChoice.ButtonMachine

open BinaryControl MeasureTheory
open scoped ENNReal

/-- The exact value of always X in the original signal-dependent machine at discount .98. -/
noncomputable def initialXValue (s : Bool) : ℝ := if s then 105500 / 461 else 100000 / 461

/-- Value of using X after AX and Y after each of AY, BX and BY. -/
noncomputable def mixedValue (s : Bool) : ℝ := if s then 18650 / 53 else 350

/-- The intermediate policy uses X precisely in the high-probability state. -/
def mixedPolicy : Policy := fun h => !(high true h)

/-- The exact constant-X values solve both predictive-state equations. -/
theorem initialX_equation (s : Bool) :
    oneStep (49 / 50) true s false initialXValue = initialXValue s := by
  cases s <;> norm_num [oneStep, probability, payment, nextHigh, initialXValue]

/-- The initial policy's exact values are attained over the infinite horizon. -/
theorem initialX_total (h : List (Bool × Bool)) :
    total (49 / 50) true (fun _ => false) h = initialXValue (high true h) := by
  apply total_eq_certificate (by norm_num) (by norm_num) true initialXValue
    (fun s => ?_) (M := 230) (fun s => ?_) false initialX_equation h
  all_goals cases s <;> norm_num [initialXValue]

/-- The source's 228.85 and 216.92 are correct roundings of the exact initial-policy values. -/
theorem initialX_printed_rounding :
    (228845 / 1000 : ℝ) ≤ initialXValue true ∧ initialXValue true < 228855 / 1000 ∧
    (216915 / 1000 : ℝ) ≤ initialXValue false ∧ initialXValue false < 216925 / 1000 := by
  norm_num [initialXValue]

/-- Deviating to Y is worse after AX, but strictly better after each of AY, BX and BY. -/
theorem initialX_deviations :
    oneStep (49 / 50) true true true initialXValue = (207525 / 922 : ℝ) ∧
    oneStep (49 / 50) true false true initialXValue = (101227 / 461 : ℝ) ∧
    oneStep (49 / 50) true true true initialXValue < initialXValue true ∧
    initialXValue false < oneStep (49 / 50) true false true initialXValue := by
  norm_num [oneStep, probability, payment, nextHigh, initialXValue]

/-- The intermediate policy solves its exact Bellman equations. -/
theorem mixed_equation (s : Bool) :
    oneStep (49 / 50) true s (!s) mixedValue = mixedValue s := by
  cases s <;> norm_num [oneStep, probability, payment, nextHigh, mixedValue]

/-- Its exact infinite value is attained after every observed history. -/
theorem mixed_total (h : List (Bool × Bool)) :
    total (49 / 50) true mixedPolicy h = mixedValue (high true h) := by
  have hn k : 0 ≤ mixedValue (high true k) := by
    cases high true k <;> norm_num [mixedValue]
  have hm k : mixedValue (high true k) ≤ 360 := by
    cases high true k <;> norm_num [mixedValue]
  apply BinaryControl.total_eq _ _ (fun k => (probability (high true k)).property)
    (by norm_num) (by norm_num) _ _ (reward_nonneg true mixedPolicy) hn hm _ h
  intro k
  rw [history_bellman]
  exact mixed_equation _

/-- The second policy improvement changes AX to Y and leaves the other states unchanged. -/
theorem mixed_deviations :
    mixedValue true < oneStep (49 / 50) true true true mixedValue ∧
    oneStep (49 / 50) true false false mixedValue < mixedValue false := by
  norm_num [oneStep, probability, payment, nextHigh, mixedValue]

/-- Both policy-improvement steps increase infinite values in their prescribed states. -/
theorem policy_iteration_values (s : Bool) :
    initialXValue s < mixedValue s ∧ mixedValue s ≤ valueY (49 / 50) s := by
  cases s <;> norm_num [initialXValue, mixedValue, valueY]

variable [MeasurableSpace (List (Bool × Bool))]
  [MeasurableSingletonClass (List (Bool × Bool))]

/-- Policy iteration's value comparison holds for actual expected infinite random payments. -/
theorem policy_iteration_expected (h : List (Bool × Bool)) :
    expectedPayoff (49 / 50) true (fun _ => false) h <
      expectedPayoff (49 / 50) true mixedPolicy h ∧
    expectedPayoff (49 / 50) true mixedPolicy h ≤
      expectedPayoff (49 / 50) true (fun _ => true) h := by
  simp only [expectedPayoff_eq (by norm_num : (0 : ℝ) ≤ 49 / 50)
    (by norm_num : (49 / 50 : ℝ) < 1), initialX_total, mixed_total,
    alwaysY_total (by norm_num : (0 : ℝ) ≤ 49 / 50) (by norm_num : (49 / 50 : ℝ) < 1)]
  have he := policy_iteration_values (high true h)
  constructor
  · apply (ENNReal.ofReal_lt_ofReal_iff (by cases high true h <;> norm_num [mixedValue])).mpr
    exact he.1
  · exact ENNReal.ofReal_le_ofReal he.2

end Kreps.DynamicChoice.ButtonMachine

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two-state control with random return

Kreps I, Appendix 6, Problem 9, pp. 530–531. State X permits a choice between
reward one with certain continuation at X and reward two followed by Y. State Y
pays zero and returns to X with probability 0.9. At discount 0.8, choosing the
second action at every visit to X is optimal over all history-dependent policies.
-/

namespace Kreps.DynamicChoice.RandomReturnControl

open BinaryControl MeasureTheory
open scoped ENNReal

/-- False denotes X; true denotes Y. The empty initial history starts at X. -/
def state : List Bool → Bool
  | [] => false
  | s :: _ => s

/-- A policy may use all previously observed states to choose alpha (false) or beta (true). -/
abbrev Policy := List Bool → Bool

/-- Current reward: one for alpha, two for beta, and zero when in Y. -/
def reward (σ : Policy) (h : List Bool) : ℝ :=
  if state h then 0 else if σ h then 2 else 1

/-- Conditional probability of next state X, retaining the forced transition from Y. -/
noncomputable def probability (σ : Policy) (h : List Bool) : Set.Icc (0 : ℝ) 1 :=
  if state h then ⟨9 / 10, by constructor <;> norm_num⟩
  else if σ h then ⟨0, by constructor <;> norm_num⟩ else ⟨1, by constructor <;> norm_num⟩

/-- The newly observed state is retained alongside the complete preceding history. -/
def step (h : List Bool) (b : Bool) : List Bool := b :: h

/-- Exact optimal values of X and Y. -/
noncomputable def value (s : Bool) : ℝ := if s then 180 / 43 else 230 / 43

/-- Candidate values are nonnegative and uniformly bounded. -/
theorem value_bounds (s : Bool) : 0 ≤ value s ∧ value s ≤ 6 := by
  cases s <;> norm_num [value]

/-- Every policy's period rewards are nonnegative. -/
theorem reward_nonneg (σ : Policy) (h : List Bool) : 0 ≤ reward σ h := by
  cases hs : state h <;> cases ha : σ h <;> norm_num [reward, hs, ha]

/-- The exact Bellman inequality allows every full-history action prescription. -/
theorem bellman_bound (σ : Policy) (h : List Bool) :
    reward σ h + (4 / 5 : ℝ) *
      ((probability σ h : ℝ) * value (state (step h false)) +
        (1 - (probability σ h : ℝ)) * value (state (step h true))) ≤ value (state h) := by
  cases hs : state h <;> cases ha : σ h <;>
    simp only [reward, probability, hs, ha] <;> norm_num [state, step, value]

/-- Beta attains the Bellman bound at X; the transition at Y has no decision. -/
theorem bellman_equality (h : List Bool) :
    reward (fun _ => true) h + (4 / 5 : ℝ) *
      ((probability (fun _ => true) h : ℝ) * value (state (step h false)) +
        (1 - (probability (fun _ => true) h : ℝ)) * value (state (step h true))) =
      value (state h) := by
  cases hs : state h <;> simp only [reward, probability, hs] <;>
    norm_num [state, step, value]

/-- The competing alpha action is strictly suboptimal at X by exactly 3/43. -/
theorem alpha_gap : value false - (1 + (4 / 5 : ℝ) * value false) = 3 / 43 := by
  norm_num [value]

/-- Infinite discounted expectation series for an arbitrary history-dependent policy. -/
noncomputable def total (σ : Policy) (h : List Bool) : ℝ :=
  ∑' n, (4 / 5 : ℝ) ^ n * expectation (fun k => probability σ k) step n (reward σ) h

/-- Bellman verification bounds every history-dependent policy's infinite expected payoff. -/
theorem total_le (σ : Policy) (h : List Bool) : total σ h ≤ value (state h) :=
  BinaryControl.total_le _ _ (fun k => (probability σ k).property) (by norm_num)
    _ _ (reward_nonneg σ) (fun k => (value_bounds _).1) (bellman_bound σ) h

/-- The stationary beta policy attains the exact infinite values. -/
theorem beta_total (h : List Bool) : total (fun _ => true) h = value (state h) :=
  BinaryControl.total_eq _ _ (fun k => (probability (fun _ => true) k).property)
    (by norm_num) (by norm_num) _ _ (reward_nonneg _) (fun k => (value_bounds _).1)
    (fun k => (value_bounds _).2) bellman_equality h

/-- The payment observed on arriving at a new state was chosen from the preceding history. -/
def realizedReward (σ : Policy) : List Bool → ℝ
  | [] => 0
  | _ :: h => reward σ h

/-- Every realized payment is nonnegative. -/
theorem realizedReward_nonneg (σ : Policy) (h : List Bool) : 0 ≤ realizedReward σ h := by
  cases h with
  | nil => simp [realizedReward]
  | cons b h => exact reward_nonneg σ h

/-- The signal-independent immediate reward agrees with its conditional expected realization. -/
theorem mean_reward (σ : Policy) (h : List Bool) :
    (probability σ h : ℝ) * realizedReward σ (step h false) +
      (1 - (probability σ h : ℝ)) * realizedReward σ (step h true) = reward σ h := by
  simp only [realizedReward, step]
  ring

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

/-- Actual expected discounted reward under the controlled infinite path law. -/
noncomputable def expectedPayoff (σ : Policy) (h : List Bool) : ℝ≥0∞ :=
  ∫⁻ ω, pathPayoff (4 / 5) (realizedReward σ) ω ∂pathLaw (probability σ) step h

/-- The constructed path expectation equals the convergent finite-date calculation. -/
theorem expectedPayoff_eq (σ : Policy) (h : List Bool) :
    expectedPayoff σ h = ENNReal.ofReal (total σ h) := by
  have hs := rewards_summable _ _ (fun k => (probability σ k).property)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) _ _ (reward_nonneg σ)
    (fun k => (value_bounds _).1) (bellman_bound σ) h
  have hm : (fun k => (probability σ k : ℝ) * realizedReward σ (step k false) +
      (1 - (probability σ k : ℝ)) * realizedReward σ (step k true)) = reward σ :=
    funext (mean_reward σ)
  have he := pathPayoff_expectation (probability σ) step (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (realizedReward σ) (realizedReward_nonneg σ) h (by simpa only [hm] using hs)
  simpa only [hm, expectedPayoff, total] using he

/-- Problem 9: always choosing beta at X is optimal after every observed history. -/
theorem problem_9 (σ : Policy) (h : List Bool) :
    expectedPayoff σ h ≤ expectedPayoff (fun _ => true) h := by
  rw [expectedPayoff_eq, expectedPayoff_eq, beta_total]
  exact ENNReal.ofReal_le_ofReal (total_le σ h)

/-- The exact conditional optimal values are 230/43 at X and 180/43 at Y. -/
theorem problem_9_values (h : List Bool) :
    expectedPayoff (fun _ => true) (false :: h) = ENNReal.ofReal (230 / 43) ∧
    expectedPayoff (fun _ => true) (true :: h) = ENNReal.ofReal (180 / 43) := by
  simp [expectedPayoff_eq, beta_total, state, value]

end Kreps.DynamicChoice.RandomReturnControl

set_option linter.style.longLine false
#print axioms Kreps.DynamicChoice.FullMenus
#print axioms Kreps.DynamicChoice.ChoiceRule
#print axioms Kreps.DynamicChoice.FeasibleOn
#print axioms Kreps.DynamicChoice.Feasible
#print axioms Kreps.DynamicChoice.FiniteNonempty
#print axioms Kreps.DynamicChoice.CoherentOn
#print axioms Kreps.DynamicChoice.Coherent
#print axioms Kreps.DynamicChoice.Complete
#print axioms Kreps.DynamicChoice.TransitivePref
#print axioms Kreps.DynamicChoice.Rational
#print axioms Kreps.DynamicChoice.PrefChoice
#print axioms Kreps.DynamicChoice.UtilityPref
#print axioms Kreps.DynamicChoice.UtilityChoice
#print axioms Kreps.DynamicChoice.Represents
#print axioms Kreps.DynamicChoice.Revealed
#print axioms Kreps.DynamicChoice.Strict
#print axioms Kreps.DynamicChoice.Indifferent
#print axioms Kreps.DynamicChoice.NoBetterThan
#print axioms Kreps.DynamicChoice.complete_refl
#print axioms Kreps.DynamicChoice.prefChoice_feasible
#print axioms Kreps.DynamicChoice.feasible_empty
#print axioms Kreps.DynamicChoice.represents_choice
#print axioms Kreps.DynamicChoice.coherent_iff_on_full
#print axioms Kreps.DynamicChoice.proposition_1_3a
#print axioms Kreps.DynamicChoice.prefChoice_finiteNonempty
#print axioms Kreps.DynamicChoice.prefChoice_coherent
#print axioms Kreps.DynamicChoice.proposition_1_3b
#print axioms Kreps.DynamicChoice.proposition_1_4
#print axioms Kreps.DynamicChoice.coherent_exchange
#print axioms Kreps.DynamicChoice.revealed_of_chosen
#print axioms Kreps.DynamicChoice.chosen_of_revealed
#print axioms Kreps.DynamicChoice.revealed_complete
#print axioms Kreps.DynamicChoice.revealed_transitive
#print axioms Kreps.DynamicChoice.choice_eq_revealed_of_nonempty
#print axioms Kreps.DynamicChoice.proposition_1_5
#print axioms Kreps.DynamicChoice.mem_noBetterThan_self
#print axioms Kreps.DynamicChoice.pref_iff_noBetterThan_subset
#print axioms Kreps.DynamicChoice.strict_iff_noBetterThan_ssubset
#print axioms Kreps.DynamicChoice.proposition_1_7
#print axioms Kreps.DynamicChoice.FiniteUtility
#print axioms Kreps.DynamicChoice.proposition_1_8
#print axioms Kreps.DynamicChoice.proposition_1_2b
#print axioms Kreps.DynamicChoice.finite_choice_eq_revealed
#print axioms Kreps.DynamicChoice.proposition_1_2a
#print axioms Kreps.DynamicChoice.proposition_1_2c
#print axioms Kreps.DynamicChoice.problem_1_8
#print axioms Kreps.DynamicChoice.Menu
#print axioms Kreps.DynamicChoice.singletonMenu
#print axioms Kreps.DynamicChoice.menuUnion
#print axioms Kreps.DynamicChoice.menuValue
#print axioms Kreps.DynamicChoice.menuValue_singleton
#print axioms Kreps.DynamicChoice.menuValue_union
#print axioms Kreps.DynamicChoice.menuValue_attained
#print axioms Kreps.DynamicChoice.menuValue_mono
#print axioms Kreps.DynamicChoice.singleton_ranking
#print axioms Kreps.DynamicChoice.StandardMenuAxiom
#print axioms Kreps.DynamicChoice.StandardMenuModel
#print axioms Kreps.DynamicChoice.standardModel_axiom
#print axioms Kreps.DynamicChoice.menuValue_of_union_max
#print axioms Kreps.DynamicChoice.proposition_7_1
#print axioms Kreps.DynamicChoice.costly_restriction
#print axioms Kreps.DynamicChoice.JointMenuPreference
#print axioms Kreps.DynamicChoice.MoreRewardBetter
#print axioms Kreps.DynamicChoice.joint_best_exists
#print axioms Kreps.DynamicChoice.jointMenuPreference_complete
#print axioms Kreps.DynamicChoice.jointMenuPreference_transitive
#print axioms Kreps.DynamicChoice.jointMenuPreference_rational
#print axioms Kreps.DynamicChoice.jointMenuPreference_subset
#print axioms Kreps.DynamicChoice.jointMenuPreference_union
#print axioms Kreps.DynamicChoice.jointMenuPreference_reward_strict
#print axioms Kreps.DynamicChoice.costly_flexibility_inconsistent
#print axioms Kreps.DynamicChoice.costly_restriction_joint_inconsistent
#print axioms Kreps.DynamicChoice.observed_costly_flexibility_inconsistent
#print axioms Kreps.DynamicChoice.observed_costly_restriction_inconsistent
#print axioms Kreps.DynamicChoice.joint_reward_hypotheses_witness
#print axioms Kreps.DynamicChoice.UnionEither
#print axioms Kreps.DynamicChoice.unionEither_representative
#print axioms Kreps.DynamicChoice.selectedOutcome
#print axioms Kreps.DynamicChoice.selectedOutcome_mem
#print axioms Kreps.DynamicChoice.selectedOutcome_value
#print axioms Kreps.DynamicChoice.selectedOutcome_singleton
#print axioms Kreps.DynamicChoice.selectedOutcome_union
#print axioms Kreps.DynamicChoice.selectedOutcome_contraction
#print axioms Kreps.DynamicChoice.pairMenu
#print axioms Kreps.DynamicChoice.LaterPreference
#print axioms Kreps.DynamicChoice.laterPreference_iff_selected
#print axioms Kreps.DynamicChoice.laterPreference_complete
#print axioms Kreps.DynamicChoice.laterPreference_antisymmetric
#print axioms Kreps.DynamicChoice.selectedOutcome_best
#print axioms Kreps.DynamicChoice.laterPreference_transitive
#print axioms Kreps.DynamicChoice.changing_tastes_representation
#print axioms Kreps.DynamicChoice.CommitmentPreference
#print axioms Kreps.DynamicChoice.RevealedLaterPreference
#print axioms Kreps.DynamicChoice.problem_7_3
#print axioms Kreps.DynamicChoice.Meal
#print axioms Kreps.DynamicChoice.chickenMenu
#print axioms Kreps.DynamicChoice.steakMenu
#print axioms Kreps.DynamicChoice.fishMenu
#print axioms Kreps.DynamicChoice.chickenSteak
#print axioms Kreps.DynamicChoice.fishChicken
#print axioms Kreps.DynamicChoice.fishSteak
#print axioms Kreps.DynamicChoice.allMeals
#print axioms Kreps.DynamicChoice.strategicMealUtility
#print axioms Kreps.DynamicChoice.seven_menus
#print axioms Kreps.DynamicChoice.eight_outcome_plans
#print axioms Kreps.DynamicChoice.forty_eight_complete_plans
#print axioms Kreps.DynamicChoice.exampleMenu
#print axioms Kreps.DynamicChoice.CondensedMealPlan
#print axioms Kreps.DynamicChoice.CompleteMealPlan
#print axioms Kreps.DynamicChoice.condensed_plan_card
#print axioms Kreps.DynamicChoice.complete_plan_card
#print axioms Kreps.DynamicChoice.fish_plan_card
#print axioms Kreps.DynamicChoice.strategic_menu_values
#print axioms Kreps.DynamicChoice.temptedMeal
#print axioms Kreps.DynamicChoice.temptedMeal_mem
#print axioms Kreps.DynamicChoice.laterMealUtility
#print axioms Kreps.DynamicChoice.temptedMeal_maximizes
#print axioms Kreps.DynamicChoice.changingTasteValue
#print axioms Kreps.DynamicChoice.changing_tastes_literal_values
#print axioms Kreps.DynamicChoice.selfControlUtility
#print axioms Kreps.DynamicChoice.selfControlValue
#print axioms Kreps.DynamicChoice.self_control_literal_values
#print axioms Kreps.DynamicChoice.flexibilityStateUtility
#print axioms Kreps.DynamicChoice.flexibilityExampleValue
#print axioms Kreps.DynamicChoice.flexibility_literal_values
#print axioms Kreps.DynamicChoice.alternative_examples_rational
#print axioms Kreps.DynamicChoice.changing_tastes_not_standard
#print axioms Kreps.DynamicChoice.self_control_not_standard
#print axioms Kreps.DynamicChoice.flexibility_not_standard
#print axioms Kreps.DynamicChoice.FlexibilityAxioms
#print axioms Kreps.DynamicChoice.menuUnion_comm
#print axioms Kreps.DynamicChoice.menuUnion_assoc
#print axioms Kreps.DynamicChoice.menuUnion_self
#print axioms Kreps.DynamicChoice.menu_subset_union_left
#print axioms Kreps.DynamicChoice.menu_subset_union_right
#print axioms Kreps.DynamicChoice.union_no_gain_iff
#print axioms Kreps.DynamicChoice.flexibilitySignal
#print axioms Kreps.DynamicChoice.flexibilityVector
#print axioms Kreps.DynamicChoice.flexibilityVector_nonneg
#print axioms Kreps.DynamicChoice.flexibilityVector_le_one
#print axioms Kreps.DynamicChoice.flexibilityVector_eq_zero_iff
#print axioms Kreps.DynamicChoice.flexibilityVector_self
#print axioms Kreps.DynamicChoice.flexibilityVector_order
#print axioms Kreps.DynamicChoice.flexibilityVector_eq_of_comparable_tie
#print axioms Kreps.DynamicChoice.flexibilityVector_strict
#print axioms Kreps.DynamicChoice.flexibilityAggregator
#print axioms Kreps.DynamicChoice.flexibilityAggregator_value
#print axioms Kreps.DynamicChoice.flexibilityAggregator_strictMonoOn
#print axioms Kreps.DynamicChoice.statewise_representation_flexibility
#print axioms Kreps.DynamicChoice.flexibility_representation
#print axioms Kreps.DynamicChoice.MenuFlexibility
#print axioms Kreps.DynamicChoice.problem_7_4
#print axioms Kreps.DynamicChoice.logAllocationUtility
#print axioms Kreps.DynamicChoice.extendedLogUtility
#print axioms Kreps.DynamicChoice.log_tangent_bound
#print axioms Kreps.DynamicChoice.logAllocation_optimal
#print axioms Kreps.DynamicChoice.extendedLogUtility_optimal
#print axioms Kreps.DynamicChoice.stableVegetables
#print axioms Kreps.DynamicChoice.stableVegetableWeights
#print axioms Kreps.DynamicChoice.stableVegetables_budget
#print axioms Kreps.DynamicChoice.problem_7_1a
#print axioms Kreps.DynamicChoice.futureVegetables
#print axioms Kreps.DynamicChoice.futureVegetableWeights
#print axioms Kreps.DynamicChoice.futureVegetables_budget
#print axioms Kreps.DynamicChoice.futureVegetables_pos
#print axioms Kreps.DynamicChoice.futureVegetables_optimal
#print axioms Kreps.DynamicChoice.zero_savings_plan
#print axioms Kreps.DynamicChoice.stable_future_optimal
#print axioms Kreps.DynamicChoice.sequentialVegetables_budget
#print axioms Kreps.DynamicChoice.problem_7_1b
#print axioms Kreps.DynamicChoice.naiveVegetables
#print axioms Kreps.DynamicChoice.problem_7_1d
#print axioms Kreps.DynamicChoice.sophisticatedVegetablePolynomial
#print axioms Kreps.DynamicChoice.sophisticatedVegetable_root_exists
#print axioms Kreps.DynamicChoice.sophisticatedAsparagus
#print axioms Kreps.DynamicChoice.sophisticatedAsparagus_spec
#print axioms Kreps.DynamicChoice.sophisticatedVegetableProduct
#print axioms Kreps.DynamicChoice.sophisticatedVegetablePolynomial_difference
#print axioms Kreps.DynamicChoice.sophisticatedVegetable_cofactor_neg
#print axioms Kreps.DynamicChoice.sophisticatedVegetableProduct_hasDerivAt
#print axioms Kreps.DynamicChoice.sophisticatedVegetableProduct_optimal
#print axioms Kreps.DynamicChoice.sophisticatedSequentialPlan
#print axioms Kreps.DynamicChoice.sophisticatedVegetables
#print axioms Kreps.DynamicChoice.sophisticatedSequentialPlan_budget
#print axioms Kreps.DynamicChoice.sophisticatedVegetables_pos
#print axioms Kreps.DynamicChoice.sophisticatedVegetables_budget
#print axioms Kreps.DynamicChoice.broccoli_savings_product_bound
#print axioms Kreps.DynamicChoice.sophisticatedSequentialPlan_product_bound
#print axioms Kreps.DynamicChoice.sophisticatedVegetables_product
#print axioms Kreps.DynamicChoice.stableVegetableUtility_product_order
#print axioms Kreps.DynamicChoice.problem_7_1e
#print axioms Kreps.DynamicChoice.acquiredTasteValue
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal
#print axioms Kreps.DynamicChoice.acquiredTasteValue_hasDerivAt
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal_hasDerivAt
#print axioms Kreps.DynamicChoice.acquiredTaste_reciprocal_bound
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal_strictAnti
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal_log_form
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal_at_25
#print axioms Kreps.DynamicChoice.acquiredTasteMarginal_at_90
#print axioms Kreps.DynamicChoice.acquiredTaste_root_exists
#print axioms Kreps.DynamicChoice.acquiredAsparagus
#print axioms Kreps.DynamicChoice.acquiredAsparagus_spec
#print axioms Kreps.DynamicChoice.acquiredTasteValue_optimal
#print axioms Kreps.DynamicChoice.acquiredTailWeights
#print axioms Kreps.DynamicChoice.acquiredTail
#print axioms Kreps.DynamicChoice.acquiredTail_pos
#print axioms Kreps.DynamicChoice.acquiredTail_budget
#print axioms Kreps.DynamicChoice.acquiredTail_optimal
#print axioms Kreps.DynamicChoice.acquiredPlan
#print axioms Kreps.DynamicChoice.acquiredWeights
#print axioms Kreps.DynamicChoice.acquiredVegetableUtility
#print axioms Kreps.DynamicChoice.acquiredPlan_value
#print axioms Kreps.DynamicChoice.acquiredVegetables
#print axioms Kreps.DynamicChoice.acquiredVegetables_pos
#print axioms Kreps.DynamicChoice.acquiredVegetables_budget
#print axioms Kreps.DynamicChoice.acquiredVegetables_optimal
#print axioms Kreps.DynamicChoice.acquiredVegetables_sequential
#print axioms Kreps.DynamicChoice.problem_7_1c
#print axioms Kreps.DynamicChoice.sqrtAllocationUtility
#print axioms Kreps.DynamicChoice.sqrtAllocation
#print axioms Kreps.DynamicChoice.sqrtAllocation_nonneg
#print axioms Kreps.DynamicChoice.sqrtAllocation_sqrt
#print axioms Kreps.DynamicChoice.sqrtAllocation_budget
#print axioms Kreps.DynamicChoice.sqrtAllocation_utility
#print axioms Kreps.DynamicChoice.sqrtAllocation_support
#print axioms Kreps.DynamicChoice.sqrtAllocation_optimal
#print axioms Kreps.DynamicChoice.sqrtAllocation_strict_optimal
#print axioms Kreps.DynamicChoice.initialDiscountWeights
#print axioms Kreps.DynamicChoice.commitmentConsumption
#print axioms Kreps.DynamicChoice.commitmentScale
#print axioms Kreps.DynamicChoice.commitmentScale_pos
#print axioms Kreps.DynamicChoice.commitmentConsumption_eq_allocation
#print axioms Kreps.DynamicChoice.commitmentConsumption_budget
#print axioms Kreps.DynamicChoice.problem_7_2a
#print axioms Kreps.DynamicChoice.laterDiscountWeights
#print axioms Kreps.DynamicChoice.laterConsumption
#print axioms Kreps.DynamicChoice.laterConsumption_budget
#print axioms Kreps.DynamicChoice.laterConsumption_optimal
#print axioms Kreps.DynamicChoice.naiveConsumption
#print axioms Kreps.DynamicChoice.problem_7_2b
#print axioms Kreps.DynamicChoice.sophisticatedSavingsWeight
#print axioms Kreps.DynamicChoice.sophisticatedWeights
#print axioms Kreps.DynamicChoice.sophisticatedInitialPlan
#print axioms Kreps.DynamicChoice.sophisticatedConsumption
#print axioms Kreps.DynamicChoice.sophisticatedSavingsWeight_sq
#print axioms Kreps.DynamicChoice.sophisticatedInitialPlan_eq_allocation
#print axioms Kreps.DynamicChoice.sophisticatedInitialPlan_budget
#print axioms Kreps.DynamicChoice.sophisticated_utility_reduction
#print axioms Kreps.DynamicChoice.sophisticatedInitialPlan_optimal
#print axioms Kreps.DynamicChoice.sophisticated_plan_consistency
#print axioms Kreps.DynamicChoice.problem_7_2c
#print axioms Kreps.DynamicChoice.discreteExpectation
#print axioms Kreps.DynamicChoice.discreteExpectation_mono
#print axioms Kreps.DynamicChoice.discreteExpectation_one
#print axioms Kreps.DynamicChoice.discreteExpectation_point
#print axioms Kreps.DynamicChoice.tsum_iSup_directed
#print axioms Kreps.DynamicChoice.contingent_expectation_sup
#print axioms Kreps.DynamicChoice.discreteExpectation_iSup
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.mk
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.value
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.transition
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.probability
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.tower
#print axioms Kreps.DynamicChoice.DiscreteDecisionProblem.paste
#print axioms Kreps.DynamicChoice.optimalValue
#print axioms Kreps.DynamicChoice.oneStep
#print axioms Kreps.DynamicChoice.value_le_optimal
#print axioms Kreps.DynamicChoice.bellman_nonnegative
#print axioms Kreps.DynamicChoice.EverywhereOptimal
#print axioms Kreps.DynamicChoice.Conserving
#print axioms Kreps.DynamicChoice.Unimprovable
#print axioms Kreps.DynamicChoice.optimal_conserving_unimprovable
#print axioms Kreps.DynamicChoice.unimprovable_iff_oneStep
#print axioms Kreps.DynamicChoice.transitionIterate
#print axioms Kreps.DynamicChoice.transitionIterate_mono
#print axioms Kreps.DynamicChoice.value_transitionIterate
#print axioms Kreps.DynamicChoice.conserving_transitionIterate
#print axioms Kreps.DynamicChoice.unimprovable_transitionIterate
#print axioms Kreps.DynamicChoice.conserving_optimal_finite
#print axioms Kreps.DynamicChoice.unimprovable_optimal_finite
#print axioms Kreps.DynamicChoice.onePeriodProblem
#print axioms Kreps.DynamicChoice.onePeriod_initial_value
#print axioms Kreps.DynamicChoice.onePeriod_terminal_value
#print axioms Kreps.DynamicChoice.onePeriod_optimal
#print axioms Kreps.DynamicChoice.binary_onePeriod_example
#print axioms Kreps.DynamicChoice.truncatedReward
#print axioms Kreps.DynamicChoice.totalReward
#print axioms Kreps.DynamicChoice.truncatedRewardValue
#print axioms Kreps.DynamicChoice.totalRewardValue
#print axioms Kreps.DynamicChoice.truncatedReward_monotone
#print axioms Kreps.DynamicChoice.totalReward_eq_iSup
#print axioms Kreps.DynamicChoice.truncatedReward_measurable
#print axioms Kreps.DynamicChoice.truncatedRewardValue_monotone
#print axioms Kreps.DynamicChoice.totalRewardValue_eq_iSup
#print axioms Kreps.DynamicChoice.positive_strategy_value_converges
#print axioms Kreps.DynamicChoice.optimal_value_le_liminf
#print axioms Kreps.DynamicChoice.positive_optimal_value_eq_iSup
#print axioms Kreps.DynamicChoice.positive_optimal_value_converges
#print axioms Kreps.DynamicChoice.extendedExpectation
#print axioms Kreps.DynamicChoice.QuasiIntegrable
#print axioms Kreps.DynamicChoice.finite_component_ae
#print axioms Kreps.DynamicChoice.ennreal_difference_neg
#print axioms Kreps.DynamicChoice.ennreal_difference_cancel
#print axioms Kreps.DynamicChoice.extendedExpectation_difference
#print axioms Kreps.DynamicChoice.quasiIntegrable_difference
#print axioms Kreps.DynamicChoice.positiveReward
#print axioms Kreps.DynamicChoice.negativeReward
#print axioms Kreps.DynamicChoice.signedTruncatedReward
#print axioms Kreps.DynamicChoice.signedTotalReward
#print axioms Kreps.DynamicChoice.real_reward_decomposition
#print axioms Kreps.DynamicChoice.signedTruncatedReward_decomposition
#print axioms Kreps.DynamicChoice.positiveReward_measurable
#print axioms Kreps.DynamicChoice.negativeReward_measurable
#print axioms Kreps.DynamicChoice.truncatedReward_le_total
#print axioms Kreps.DynamicChoice.truncatedRewardValue_le_total
#print axioms Kreps.DynamicChoice.signedTruncatedValue_decomposition
#print axioms Kreps.DynamicChoice.signedTotalValue_decomposition
#print axioms Kreps.DynamicChoice.signed_strategy_value_converges
#print axioms Kreps.DynamicChoice.signedTotalReward_quasiIntegrable
#print axioms Kreps.DynamicChoice.signed_reward_path_converges
#print axioms Kreps.DynamicChoice.totalRewardValue_finite_of_uniform_bound
#print axioms Kreps.DynamicChoice.proposition_A6_11
#print axioms Kreps.DynamicChoice.proposition_A6_12a
#print axioms Kreps.DynamicChoice.totalReward_shift_le
#print axioms Kreps.DynamicChoice.signed_strategy_value_converges_from_date
#print axioms Kreps.DynamicChoice.signed_parts_scaled_shift_bound
#print axioms Kreps.DynamicChoice.signed_strategy_value_converges_scaled_from_date
#print axioms Kreps.DynamicChoice.nonnegative_signed_strategy_value_converges
#print axioms Kreps.DynamicChoice.nonpositive_signed_strategy_value_converges
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_positive
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_negative
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_positive_total
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_negative_total
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_total
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_measurable
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_expectation
#print axioms Kreps.DynamicChoice.mixedInfiniteLoss_values_converge
#print axioms Kreps.DynamicChoice.HistoryRefines
#print axioms Kreps.DynamicChoice.upperHistoryEnvelope
#print axioms Kreps.DynamicChoice.lowerHistoryEnvelope
#print axioms Kreps.DynamicChoice.utility_le_upperHistoryEnvelope
#print axioms Kreps.DynamicChoice.lowerHistoryEnvelope_le_utility
#print axioms Kreps.DynamicChoice.upperHistoryEnvelope_antitone
#print axioms Kreps.DynamicChoice.lowerHistoryEnvelope_monotone
#print axioms Kreps.DynamicChoice.upperHistoryEnvelope_le
#print axioms Kreps.DynamicChoice.RewardAdapted
#print axioms Kreps.DynamicChoice.truncatedReward_le_lowerEnvelope
#print axioms Kreps.DynamicChoice.positive_rewards_lower_envelope
#print axioms Kreps.DynamicChoice.positive_rewards_lower_convergence
#print axioms Kreps.DynamicChoice.discountedTotal
#print axioms Kreps.DynamicChoice.discountedTruncation
#print axioms Kreps.DynamicChoice.discountedReward_summable
#print axioms Kreps.DynamicChoice.discountedTotal_norm_le
#print axioms Kreps.DynamicChoice.discountedTotal_split
#print axioms Kreps.DynamicChoice.discounted_tail_bound
#print axioms Kreps.DynamicChoice.discountedTotal_measurable
#print axioms Kreps.DynamicChoice.discountedTruncation_measurable
#print axioms Kreps.DynamicChoice.discountedTotal_integrable
#print axioms Kreps.DynamicChoice.discountedTruncation_integrable
#print axioms Kreps.DynamicChoice.discounted_expectation_tail_bound
#print axioms Kreps.DynamicChoice.boundedAbove_of_uniform_distance
#print axioms Kreps.DynamicChoice.supremum_uniform_distance
#print axioms Kreps.DynamicChoice.optimal_values_converge_of_uniform_error
#print axioms Kreps.DynamicChoice.discountedStrategyValue
#print axioms Kreps.DynamicChoice.discountedTruncatedStrategyValue
#print axioms Kreps.DynamicChoice.discountedStrategyValues_bddAbove
#print axioms Kreps.DynamicChoice.discounted_optimal_value_error
#print axioms Kreps.DynamicChoice.proposition_A6_12b_discounted
#print axioms Kreps.DynamicChoice.extendedExpectation_coe_integral
#print axioms Kreps.DynamicChoice.signedTotalReward_eq_coe_tsum
#print axioms Kreps.DynamicChoice.signedDiscountedTotal_eq_real
#print axioms Kreps.DynamicChoice.signedDiscountedExpectation_eq_real
#print axioms Kreps.DynamicChoice.signedDiscountedTruncationExpectation_eq_real
#print axioms Kreps.DynamicChoice.SignedRewardAdapted
#print axioms Kreps.DynamicChoice.discountedTruncation_eq_of_history
#print axioms Kreps.DynamicChoice.discounted_compatible_history_bound
#print axioms Kreps.DynamicChoice.discounted_upper_envelope_bound
#print axioms Kreps.DynamicChoice.discounted_lower_envelope_bound
#print axioms Kreps.DynamicChoice.discounted_upper_envelope_converges
#print axioms Kreps.DynamicChoice.discounted_lower_envelope_converges
#print axioms Kreps.DynamicChoice.delayedLossReward
#print axioms Kreps.DynamicChoice.delayedLossTruncation
#print axioms Kreps.DynamicChoice.delayedLossTotal
#print axioms Kreps.DynamicChoice.delayedLossTruncation_eq
#print axioms Kreps.DynamicChoice.delayedLossTotal_eq
#print axioms Kreps.DynamicChoice.delayedLoss_strategy_converges
#print axioms Kreps.DynamicChoice.delayedLoss_avoids_finite_horizon
#print axioms Kreps.DynamicChoice.delayedLoss_finite_optimum
#print axioms Kreps.DynamicChoice.delayedLoss_infinite_optimum
#print axioms Kreps.DynamicChoice.delayedLoss_optima_converge_zero
#print axioms Kreps.DynamicChoice.delayedLoss_value_iteration_fails
#print axioms Kreps.DynamicChoice.extendedExpectation_lower_shift
#print axioms Kreps.DynamicChoice.extendedExpectation_tendsto_monotone
#print axioms Kreps.DynamicChoice.quasiIntegrable_of_lower_bound
#print axioms Kreps.DynamicChoice.extendedExpectation_neg
#print axioms Kreps.DynamicChoice.quasiIntegrable_of_upper_bound
#print axioms Kreps.DynamicChoice.extendedExpectation_mono
#print axioms Kreps.DynamicChoice.extendedExpectation_const
#print axioms Kreps.DynamicChoice.extendedExpectation_mono_ae
#print axioms Kreps.DynamicChoice.extendedExpectation_congr_ae
#print axioms Kreps.DynamicChoice.extendedExpectation_const_ereal
#print axioms Kreps.DynamicChoice.extendedExpectation_tendsto_antitone
#print axioms Kreps.DynamicChoice.negative_rewards_upper_envelope_bound
#print axioms Kreps.DynamicChoice.negative_rewards_upper_convergence
#print axioms Kreps.DynamicChoice.extendedExpectation_comp_lower
#print axioms Kreps.DynamicChoice.extendedExpectation_comp_upper
#print axioms Kreps.DynamicChoice.PartialHistory
#print axioms Kreps.DynamicChoice.HistoryTransition
#print axioms Kreps.DynamicChoice.conditionalPathLaw
#print axioms Kreps.DynamicChoice.conditionalPathLaw_isMarkov
#print axioms Kreps.DynamicChoice.conditionalPathLaw_marginal
#print axioms Kreps.DynamicChoice.conditionalPathLaw_past
#print axioms Kreps.DynamicChoice.conditionalPathLaw_next
#print axioms Kreps.DynamicChoice.conditionalPathLaw_unique
#print axioms Kreps.DynamicChoice.conditionalPathLaw_comp
#print axioms Kreps.DynamicChoice.conditionalPathLaw_lintegral
#print axioms Kreps.DynamicChoice.conditionalPathLaw_expectation
#print axioms Kreps.DynamicChoice.conditionalPathLaw_support
#print axioms Kreps.DynamicChoice.SignedPathProblem
#print axioms Kreps.DynamicChoice.SignedPathProblem.mk
#print axioms Kreps.DynamicChoice.SignedPathProblem.path
#print axioms Kreps.DynamicChoice.SignedPathProblem.next
#print axioms Kreps.DynamicChoice.SignedPathProblem.path_probability
#print axioms Kreps.DynamicChoice.SignedPathProblem.next_probability
#print axioms Kreps.DynamicChoice.SignedPathProblem.history
#print axioms Kreps.DynamicChoice.SignedPathProblem.history_measurable
#print axioms Kreps.DynamicChoice.SignedPathProblem.support
#print axioms Kreps.DynamicChoice.SignedPathProblem.tower
#print axioms Kreps.DynamicChoice.SignedPathProblem.record
#print axioms Kreps.DynamicChoice.signedPathValue
#print axioms Kreps.DynamicChoice.signedOptimalValue
#print axioms Kreps.DynamicChoice.SignedConserving
#print axioms Kreps.DynamicChoice.SignedUnimprovable
#print axioms Kreps.DynamicChoice.signedPathValue_tower
#print axioms Kreps.DynamicChoice.signed_optimal_conserving
#print axioms Kreps.DynamicChoice.signedUnimprovable_iff_maximum
#print axioms Kreps.DynamicChoice.observed_expectation
#print axioms Kreps.DynamicChoice.signed_conservation_iterates
#print axioms Kreps.DynamicChoice.signed_no_improvement_iterates
#print axioms Kreps.DynamicChoice.signedPathValue_le_upperEnvelope
#print axioms Kreps.DynamicChoice.lowerEnvelope_le_signedPathValue
#print axioms Kreps.DynamicChoice.upperEnvelope_measurable
#print axioms Kreps.DynamicChoice.lowerEnvelope_measurable
#print axioms Kreps.DynamicChoice.conserving_optimal_upper_convergent
#print axioms Kreps.DynamicChoice.unimprovable_optimal_lower_convergent
#print axioms Kreps.DynamicChoice.fullyObservedProblem
#print axioms Kreps.DynamicChoice.fullyObservedProblem_value
#print axioms Kreps.DynamicChoice.fullyObservedProblem_optimal
#print axioms Kreps.DynamicChoice.positive_rewards_ereal_lower_convergence
#print axioms Kreps.DynamicChoice.proposition_A6_8a
#print axioms Kreps.DynamicChoice.proposition_A6_8b
#print axioms Kreps.DynamicChoice.proposition_A6_8c
#print axioms Kreps.DynamicChoice.trajectoryProblem
#print axioms Kreps.DynamicChoice.trajectoryProblem_perfect_recall
#print axioms Kreps.DynamicChoice.trajectoryProblem_value
#print axioms Kreps.DynamicChoice.constructed_conserving_optimal
#print axioms Kreps.DynamicChoice.constructed_unimprovable_optimal
#print axioms Kreps.DynamicChoice.constructed_discounted_optimal
#print axioms Kreps.DynamicChoice.ereal_add_preserves_lower_bound
#print axioms Kreps.DynamicChoice.extendedExpectation_add_lower
#print axioms Kreps.DynamicChoice.extendedExpectation_sub_upper
#print axioms Kreps.DynamicChoice.exists_signed_epsilon_choice
#print axioms Kreps.DynamicChoice.exists_signed_cofinal_sequence
#print axioms Kreps.DynamicChoice.signed_contingent_sup_lower
#print axioms Kreps.DynamicChoice.signed_contingent_sup_upper
#print axioms Kreps.DynamicChoice.continuationKernel
#print axioms Kreps.DynamicChoice.continuationKernel_isMarkov
#print axioms Kreps.DynamicChoice.KernelPasting
#print axioms Kreps.DynamicChoice.kernelPasting_values
#print axioms Kreps.DynamicChoice.bellman_signed
#print axioms Kreps.DynamicChoice.signed_optimal_unimprovable
#print axioms Kreps.DynamicChoice.partialTrajectory_one_step_congr
#print axioms Kreps.DynamicChoice.partialTrajectory_support
#print axioms Kreps.DynamicChoice.partialTrajectory_congr_on_extensions
#print axioms Kreps.DynamicChoice.conditionalPathLaw_congr_on_extensions
#print axioms Kreps.DynamicChoice.HistoryStrategy
#print axioms Kreps.DynamicChoice.historyStrategy_nonempty
#print axioms Kreps.DynamicChoice.strategyKernel
#print axioms Kreps.DynamicChoice.strategyKernel_isMarkov
#print axioms Kreps.DynamicChoice.controlledProblem
#print axioms Kreps.DynamicChoice.pasteHistoryStrategy
#print axioms Kreps.DynamicChoice.pasteHistoryStrategy_current
#print axioms Kreps.DynamicChoice.pasteHistoryStrategy_extension
#print axioms Kreps.DynamicChoice.pasteHistoryStrategy_continuation
#print axioms Kreps.DynamicChoice.controlledProblem_pasting
#print axioms Kreps.DynamicChoice.controlled_bellman
#print axioms Kreps.DynamicChoice.kernel_comapRight_comp
#print axioms Kreps.DynamicChoice.restrictPathProblem
#print axioms Kreps.DynamicChoice.restricted_path_value
#print axioms Kreps.DynamicChoice.restricted_optimal_value
#print axioms Kreps.DynamicChoice.restricted_conserving_iff
#print axioms Kreps.DynamicChoice.restricted_unimprovable_iff
#print axioms Kreps.DynamicChoice.restricted_kernelPasting
#print axioms Kreps.DynamicChoice.bellman_signed_on_full_set
#print axioms Kreps.DynamicChoice.restricted_history_refines
#print axioms Kreps.DynamicChoice.conserving_optimal_on_full_set
#print axioms Kreps.DynamicChoice.unimprovable_optimal_on_full_set
#print axioms Kreps.DynamicChoice.extendHistoryLaw
#print axioms Kreps.DynamicChoice.controlled_next_eq_extend
#print axioms Kreps.DynamicChoice.finite_admissible_law_maximum
#print axioms Kreps.DynamicChoice.controlled_exists_conserving_of_bellman
#print axioms Kreps.DynamicChoice.controlled_exists_conserving
#print axioms Kreps.DynamicChoice.controlled_exists_conserving_on_full_set
#print axioms Kreps.DynamicChoice.controlled_exists_optimal_upper
#print axioms Kreps.DynamicChoice.controlled_exists_optimal_on_full_set
#print axioms Kreps.DynamicChoice.signedPathValues_one_sided_bound
#print axioms Kreps.DynamicChoice.signed_terminal_value
#print axioms Kreps.DynamicChoice.signed_conserving_optimal_finite
#print axioms Kreps.DynamicChoice.signed_unimprovable_optimal_finite
#print axioms Kreps.DynamicChoice.reindexStrategies
#print axioms Kreps.DynamicChoice.reindexed_path_value
#print axioms Kreps.DynamicChoice.reindexed_optimal_value
#print axioms Kreps.DynamicChoice.reindexed_conserving_iff
#print axioms Kreps.DynamicChoice.reindexed_kernelPasting
#print axioms Kreps.DynamicChoice.PureActionStrategy
#print axioms Kreps.DynamicChoice.feasibleActionLaws
#print axioms Kreps.DynamicChoice.actionLawStrategy
#print axioms Kreps.DynamicChoice.actionLawStrategy_surjective
#print axioms Kreps.DynamicChoice.feasibleActionLaws_nonempty
#print axioms Kreps.DynamicChoice.feasibleActionLaws_finite
#print axioms Kreps.DynamicChoice.actionProblem
#print axioms Kreps.DynamicChoice.actionProblem_pasting
#print axioms Kreps.DynamicChoice.action_bellman
#print axioms Kreps.DynamicChoice.action_exists_conserving
#print axioms Kreps.DynamicChoice.action_exists_optimal_upper
#print axioms Kreps.DynamicChoice.action_exists_optimal_on_full_set
#print axioms Kreps.DynamicChoice.discountedTotal_zero
#print axioms Kreps.DynamicChoice.delayedBinaryReward
#print axioms Kreps.DynamicChoice.delayedBinaryReward_bound
#print axioms Kreps.DynamicChoice.delayedBinaryReward_original
#print axioms Kreps.DynamicChoice.delayedBinaryReward_continuation
#print axioms Kreps.DynamicChoice.zero_discount_optimality_counterexample
#print axioms Kreps.DynamicChoice.positive_discount_continuation_order
#print axioms Kreps.DynamicChoice.priced_logAllocation_optimal
#print axioms Kreps.DynamicChoice.priced_extendedLogUtility_optimal
#print axioms Kreps.DynamicChoice.FourDateSolvent
#print axioms Kreps.DynamicChoice.fourDateExpenditure
#print axioms Kreps.DynamicChoice.fourDate_budget_iff
#print axioms Kreps.DynamicChoice.fourDateConsumption
#print axioms Kreps.DynamicChoice.fourDateConsumption_pos
#print axioms Kreps.DynamicChoice.fourDateConsumption_budget
#print axioms Kreps.DynamicChoice.fourDateConsumption_solvent
#print axioms Kreps.DynamicChoice.example_1_consumption_optimal
#print axioms Kreps.DynamicChoice.logSavingsObjective
#print axioms Kreps.DynamicChoice.logSavingsObjective_maximum
#print axioms Kreps.DynamicChoice.example_1_date_two
#print axioms Kreps.DynamicChoice.logSavingsConstant
#print axioms Kreps.DynamicChoice.logSavingsObjective_value
#print axioms Kreps.DynamicChoice.logAffineValue
#print axioms Kreps.DynamicChoice.logAffine_bellman_identity
#print axioms Kreps.DynamicChoice.finiteSavingsWeight
#print axioms Kreps.DynamicChoice.finiteSavingsConstant
#print axioms Kreps.DynamicChoice.finiteSavingsValue
#print axioms Kreps.DynamicChoice.finiteSavingsWeight_pos
#print axioms Kreps.DynamicChoice.finiteSavingsValue_terminal
#print axioms Kreps.DynamicChoice.finiteSavings_step_attained
#print axioms Kreps.DynamicChoice.finiteSavings_step_maximum
#print axioms Kreps.DynamicChoice.finiteSavings_choice_feasible
#print axioms Kreps.DynamicChoice.finiteSavings_bellman
#print axioms Kreps.DynamicChoice.example_1_backward_weights
#print axioms Kreps.DynamicChoice.finiteSavings_terminal_maximum
#print axioms Kreps.DynamicChoice.fourDateWealth
#print axioms Kreps.DynamicChoice.fourDateConsumption_backward
#print axioms Kreps.DynamicChoice.example_1_date_two_value
#print axioms Kreps.DynamicChoice.sqrtSavings_upper_bound
#print axioms Kreps.DynamicChoice.sqrtSavings_saving_identity
#print axioms Kreps.DynamicChoice.sqrtSavings_attained
#print axioms Kreps.DynamicChoice.sqrtReturnCoefficient
#print axioms Kreps.DynamicChoice.sqrtReturnCoefficient_bounds
#print axioms Kreps.DynamicChoice.sqrtSavings_fair_return
#print axioms Kreps.DynamicChoice.sqrtSavingsCoefficient
#print axioms Kreps.DynamicChoice.sqrtSavingsCoefficient_nonneg
#print axioms Kreps.DynamicChoice.sqrtSavingsCoefficient_sq
#print axioms Kreps.DynamicChoice.sqrtSavingsLimit
#print axioms Kreps.DynamicChoice.sqrtSavingsCoefficient_converges
#print axioms Kreps.DynamicChoice.sqrtSavingsFraction
#print axioms Kreps.DynamicChoice.sqrtSavingsFraction_bounds
#print axioms Kreps.DynamicChoice.sqrtSavingsLimit_characterization
#print axioms Kreps.DynamicChoice.sqrtSavingsLimit_fixed
#print axioms Kreps.DynamicChoice.sqrtSavings_fraction_identity
#print axioms Kreps.DynamicChoice.sqrtSavings_bellman_bound
#print axioms Kreps.DynamicChoice.sqrtSavings_bellman_attained
#print axioms Kreps.DynamicChoice.sqrtReturnCoefficient_decimal_bounds
#print axioms Kreps.DynamicChoice.sqrtSavingsFraction_decimal_bounds
#print axioms Kreps.DynamicChoice.sqrtSavingsLimit_decimal_bounds
#print axioms Kreps.DynamicChoice.sqrtSavings_finite_bellman
#print axioms Kreps.DynamicChoice.binaryExpectation
#print axioms Kreps.DynamicChoice.binaryExpectation_const
#print axioms Kreps.DynamicChoice.binaryExpectation_add
#print axioms Kreps.DynamicChoice.binaryExpectation_mul
#print axioms Kreps.DynamicChoice.binaryExpectation_mono
#print axioms Kreps.DynamicChoice.binaryExpectation_nonneg
#print axioms Kreps.DynamicChoice.binaryExpectation_succ_end
#print axioms Kreps.DynamicChoice.binaryDiscountedTruncation
#print axioms Kreps.DynamicChoice.binaryExpectation_bellman_bound
#print axioms Kreps.DynamicChoice.binaryDiscountedTruncation_bound
#print axioms Kreps.DynamicChoice.binaryDiscountedTruncation_le
#print axioms Kreps.DynamicChoice.binary_rewards_summable
#print axioms Kreps.DynamicChoice.binary_total_reward_le
#print axioms Kreps.DynamicChoice.savingsReturn
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.mk
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.wealth
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.consumption
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.wealth_nonneg
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.consumption_nonneg
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.consumption_le
#print axioms Kreps.DynamicChoice.ContingentSavingsPlan.next_wealth
#print axioms Kreps.DynamicChoice.contingentSavingsValue
#print axioms Kreps.DynamicChoice.contingentSavings_bellman_bound
#print axioms Kreps.DynamicChoice.contingentSavings_summable
#print axioms Kreps.DynamicChoice.contingentSavings_value_bound
#print axioms Kreps.DynamicChoice.fixedFractionWealth
#print axioms Kreps.DynamicChoice.fixedFractionWealth_nonneg
#print axioms Kreps.DynamicChoice.fixedFractionPlan
#print axioms Kreps.DynamicChoice.sqrtSavingsGrowth
#print axioms Kreps.DynamicChoice.fixedFractionWealth_mean
#print axioms Kreps.DynamicChoice.fixedFractionWealth_expectation
#print axioms Kreps.DynamicChoice.fixedFraction_reward_expectation
#print axioms Kreps.DynamicChoice.sqrtSavingsLimit_reciprocal
#print axioms Kreps.DynamicChoice.fixedFractionPlan_value
#print axioms Kreps.DynamicChoice.example_2_contingent_optimal
#print axioms Kreps.DynamicChoice.example_2_conditional_optimal
#print axioms Kreps.DynamicChoice.example_2_initial_consumption
#print axioms Kreps.DynamicChoice.fairHistoryTransition
#print axioms Kreps.DynamicChoice.fairHistoryTransition_isMarkov
#print axioms Kreps.DynamicChoice.fairHistoryPathLaw
#print axioms Kreps.DynamicChoice.fairHistoryPathLaw_probability
#print axioms Kreps.DynamicChoice.binaryNonnegativeExpectation
#print axioms Kreps.DynamicChoice.binaryExpectation_ofReal
#print axioms Kreps.DynamicChoice.fairHistoryPathLaw_coordinate
#print axioms Kreps.DynamicChoice.savingsPathUtility
#print axioms Kreps.DynamicChoice.savingsPathUtility_measurable
#print axioms Kreps.DynamicChoice.savingsPathUtility_expectation
#print axioms Kreps.DynamicChoice.example_2_path_optimal
#print axioms Kreps.DynamicChoice.example_2_path_value
#print axioms Kreps.DynamicChoice.example_2_conditional_path_optimal
#print axioms Kreps.DynamicChoice.FinsetFlexibility
#print axioms Kreps.DynamicChoice.menuRankClosure
#print axioms Kreps.DynamicChoice.RankClosed
#print axioms Kreps.DynamicChoice.subset_menuRankClosure
#print axioms Kreps.DynamicChoice.rank_union_of_no_gain
#print axioms Kreps.DynamicChoice.menuRankClosure_rank
#print axioms Kreps.DynamicChoice.menuRankClosure_mono
#print axioms Kreps.DynamicChoice.rankClosed_iff_closure_eq
#print axioms Kreps.DynamicChoice.menuRankClosure_closed
#print axioms Kreps.DynamicChoice.closed_superset_iff
#print axioms Kreps.DynamicChoice.rank_lt_of_closed_ssubset
#print axioms Kreps.DynamicChoice.closedMenuWeight
#print axioms Kreps.DynamicChoice.closedMenuWeight_bounds
#print axioms Kreps.DynamicChoice.closedMenuWeight_zero
#print axioms Kreps.DynamicChoice.closedMenuWeight_sum_closed
#print axioms Kreps.DynamicChoice.closedMenuWeight_sum
#print axioms Kreps.DynamicChoice.closedStateUtility
#print axioms Kreps.DynamicChoice.closedStateUtility_max
#print axioms Kreps.DynamicChoice.closedStateUtility_representation
#print axioms Kreps.DynamicChoice.rankDecayFactor
#print axioms Kreps.DynamicChoice.rankDecayFactor_bounds
#print axioms Kreps.DynamicChoice.rankDecay_superset
#print axioms Kreps.DynamicChoice.rankDecay_weights_nonneg
#print axioms Kreps.DynamicChoice.additiveRankUtility
#print axioms Kreps.DynamicChoice.additiveRankUtility_value
#print axioms Kreps.DynamicChoice.additiveRankUtility_order
#print axioms Kreps.DynamicChoice.extendedMenuRank
#print axioms Kreps.DynamicChoice.extendedMenuRank_menu
#print axioms Kreps.DynamicChoice.extendedMenuRank_represents
#print axioms Kreps.DynamicChoice.extendedMenuRank_flexibility
#print axioms Kreps.DynamicChoice.problem_7_4_additive
#print axioms Kreps.DynamicChoice.finite_sum_strictMono
#print axioms Kreps.DynamicChoice.problem_7_4_additive_iff
#print axioms Kreps.DynamicChoice.extendedExpectation_tendsto_monotone_ae
#print axioms Kreps.DynamicChoice.extendedExpectation_tendsto_antitone_ae
#print axioms Kreps.DynamicChoice.UpperTransient
#print axioms Kreps.DynamicChoice.LowerTransient
#print axioms Kreps.DynamicChoice.signed_improvement_iterates
#print axioms Kreps.DynamicChoice.proposition_A6_10a_of_upper_bound
#print axioms Kreps.DynamicChoice.proposition_A6_10b_of_lower_bound
#print axioms Kreps.DynamicChoice.proposition_A6_10c_of_lower_bound
#print axioms Kreps.DynamicChoice.proposition_A6_10d_of_upper_bound
#print axioms Kreps.DynamicChoice.envelopeGapUtility
#print axioms Kreps.DynamicChoice.envelopeGapHistory
#print axioms Kreps.DynamicChoice.envelopeGapHistory_refines
#print axioms Kreps.DynamicChoice.envelopeGap_upper
#print axioms Kreps.DynamicChoice.envelopeGapLaw
#print axioms Kreps.DynamicChoice.envelopeGapLaw_probability
#print axioms Kreps.DynamicChoice.envelopeGapUtility_nonneg
#print axioms Kreps.DynamicChoice.envelopeGap_upper_tendsto
#print axioms Kreps.DynamicChoice.envelopeGap_full_probability
#print axioms Kreps.DynamicChoice.envelopeGap_expectation
#print axioms Kreps.DynamicChoice.envelopeGap_value
#print axioms Kreps.DynamicChoice.envelopeGap_no_expectation_convergence
#print axioms Kreps.DynamicChoice.firstTake
#print axioms Kreps.DynamicChoice.firstTake_ge
#print axioms Kreps.DynamicChoice.firstTake_now
#print axioms Kreps.DynamicChoice.firstTake_wait
#print axioms Kreps.DynamicChoice.firstTake_never
#print axioms Kreps.DynamicChoice.firstTake_prescribed
#print axioms Kreps.DynamicChoice.stopObservation
#print axioms Kreps.DynamicChoice.stopObservation_firstTake
#print axioms Kreps.DynamicChoice.stoppingOutcome
#print axioms Kreps.DynamicChoice.stoppingOutcome_support
#print axioms Kreps.DynamicChoice.stopObservation_next_take
#print axioms Kreps.DynamicChoice.stopObservation_next_wait
#print axioms Kreps.DynamicChoice.stoppingOutcome_consistent
#print axioms Kreps.DynamicChoice.stoppingProblem
#print axioms Kreps.DynamicChoice.extendedExpectation_dirac
#print axioms Kreps.DynamicChoice.stoppingProblem_value
#print axioms Kreps.DynamicChoice.stoppingProblem_next
#print axioms Kreps.DynamicChoice.risingStopUtility
#print axioms Kreps.DynamicChoice.lossStopUtility
#print axioms Kreps.DynamicChoice.risingStopUtility_lt_one
#print axioms Kreps.DynamicChoice.stopping_optimal_stopped
#print axioms Kreps.DynamicChoice.rising_stopping_value_lt_one
#print axioms Kreps.DynamicChoice.rising_stopping_optimal_value
#print axioms Kreps.DynamicChoice.rising_never_conserving
#print axioms Kreps.DynamicChoice.rising_never_value
#print axioms Kreps.DynamicChoice.rising_conserving_iff
#print axioms Kreps.DynamicChoice.rising_no_optimum
#print axioms Kreps.DynamicChoice.rising_never_not_unimprovable
#print axioms Kreps.DynamicChoice.loss_stopping_optimal_value
#print axioms Kreps.DynamicChoice.loss_never_optimal
#print axioms Kreps.DynamicChoice.loss_always_unimprovable
#print axioms Kreps.DynamicChoice.loss_always_not_optimal
#print axioms Kreps.DynamicChoice.loss_cofinal_value
#print axioms Kreps.DynamicChoice.loss_cofinal_unimprovable
#print axioms Kreps.DynamicChoice.loss_even_unimprovable
#print axioms Kreps.DynamicChoice.BinaryControl.expectation
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_const
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_add
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_mul
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_succ_end
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_mono
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_nonneg
#print axioms Kreps.DynamicChoice.BinaryControl.truncation
#print axioms Kreps.DynamicChoice.BinaryControl.expected_bellman_bound
#print axioms Kreps.DynamicChoice.BinaryControl.truncation_bound
#print axioms Kreps.DynamicChoice.BinaryControl.truncation_le
#print axioms Kreps.DynamicChoice.BinaryControl.rewards_summable
#print axioms Kreps.DynamicChoice.BinaryControl.total_le
#print axioms Kreps.DynamicChoice.BinaryControl.truncation_eq
#print axioms Kreps.DynamicChoice.BinaryControl.total_eq
#print axioms Kreps.DynamicChoice.BinaryControl.fair_expectation
#print axioms Kreps.DynamicChoice.BinaryControl.transition
#print axioms Kreps.DynamicChoice.BinaryControl.transition_isMarkov
#print axioms Kreps.DynamicChoice.BinaryControl.pathLaw
#print axioms Kreps.DynamicChoice.BinaryControl.pathLaw_probability
#print axioms Kreps.DynamicChoice.BinaryControl.nonnegativeExpectation
#print axioms Kreps.DynamicChoice.BinaryControl.expectation_ofReal
#print axioms Kreps.DynamicChoice.BinaryControl.pathLaw_coordinate
#print axioms Kreps.DynamicChoice.BinaryControl.pathPayoff
#print axioms Kreps.DynamicChoice.BinaryControl.pathPayoff_expectation
#print axioms Kreps.DynamicChoice.ButtonMachine.high
#print axioms Kreps.DynamicChoice.ButtonMachine.probability
#print axioms Kreps.DynamicChoice.ButtonMachine.payment
#print axioms Kreps.DynamicChoice.ButtonMachine.nextHigh
#print axioms Kreps.DynamicChoice.ButtonMachine.oneStep
#print axioms Kreps.DynamicChoice.ButtonMachine.valueY
#print axioms Kreps.DynamicChoice.ButtonMachine.valueX
#print axioms Kreps.DynamicChoice.ButtonMachine.valueY_equation
#print axioms Kreps.DynamicChoice.ButtonMachine.valueY_bellman_dependent
#print axioms Kreps.DynamicChoice.ButtonMachine.valueY_bellman_action
#print axioms Kreps.DynamicChoice.ButtonMachine.valueX_equation
#print axioms Kreps.DynamicChoice.ButtonMachine.valueX_bellman_action
#print axioms Kreps.DynamicChoice.ButtonMachine.Policy
#print axioms Kreps.DynamicChoice.ButtonMachine.step
#print axioms Kreps.DynamicChoice.ButtonMachine.reward
#print axioms Kreps.DynamicChoice.ButtonMachine.history_bellman
#print axioms Kreps.DynamicChoice.ButtonMachine.reward_nonneg
#print axioms Kreps.DynamicChoice.ButtonMachine.total
#print axioms Kreps.DynamicChoice.ButtonMachine.total_le_certificate
#print axioms Kreps.DynamicChoice.ButtonMachine.total_eq_certificate
#print axioms Kreps.DynamicChoice.ButtonMachine.valueY_bounds
#print axioms Kreps.DynamicChoice.ButtonMachine.valueX_bounds
#print axioms Kreps.DynamicChoice.ButtonMachine.alwaysY_total
#print axioms Kreps.DynamicChoice.ButtonMachine.alwaysX_total
#print axioms Kreps.DynamicChoice.ButtonMachine.signal_dependent_optimal
#print axioms Kreps.DynamicChoice.ButtonMachine.action_only_Y_optimal
#print axioms Kreps.DynamicChoice.ButtonMachine.action_only_X_optimal
#print axioms Kreps.DynamicChoice.ButtonMachine.realizedPayment
#print axioms Kreps.DynamicChoice.ButtonMachine.realizedPayment_nonneg
#print axioms Kreps.DynamicChoice.ButtonMachine.reward_le
#print axioms Kreps.DynamicChoice.ButtonMachine.total_summable
#print axioms Kreps.DynamicChoice.ButtonMachine.expectedPayoff
#print axioms Kreps.DynamicChoice.ButtonMachine.expectedPayoff_eq
#print axioms Kreps.DynamicChoice.ButtonMachine.example_6_optimal
#print axioms Kreps.DynamicChoice.ButtonMachine.example_6_value
#print axioms Kreps.DynamicChoice.ButtonMachine.problem_8b
#print axioms Kreps.DynamicChoice.ButtonMachine.problem_8a
#print axioms Kreps.DynamicChoice.ButtonMachine.initialXValue
#print axioms Kreps.DynamicChoice.ButtonMachine.mixedValue
#print axioms Kreps.DynamicChoice.ButtonMachine.mixedPolicy
#print axioms Kreps.DynamicChoice.ButtonMachine.initialX_equation
#print axioms Kreps.DynamicChoice.ButtonMachine.initialX_total
#print axioms Kreps.DynamicChoice.ButtonMachine.initialX_printed_rounding
#print axioms Kreps.DynamicChoice.ButtonMachine.initialX_deviations
#print axioms Kreps.DynamicChoice.ButtonMachine.mixed_equation
#print axioms Kreps.DynamicChoice.ButtonMachine.mixed_total
#print axioms Kreps.DynamicChoice.ButtonMachine.mixed_deviations
#print axioms Kreps.DynamicChoice.ButtonMachine.policy_iteration_values
#print axioms Kreps.DynamicChoice.ButtonMachine.policy_iteration_expected
#print axioms Kreps.DynamicChoice.RandomReturnControl.state
#print axioms Kreps.DynamicChoice.RandomReturnControl.Policy
#print axioms Kreps.DynamicChoice.RandomReturnControl.reward
#print axioms Kreps.DynamicChoice.RandomReturnControl.probability
#print axioms Kreps.DynamicChoice.RandomReturnControl.step
#print axioms Kreps.DynamicChoice.RandomReturnControl.value
#print axioms Kreps.DynamicChoice.RandomReturnControl.value_bounds
#print axioms Kreps.DynamicChoice.RandomReturnControl.reward_nonneg
#print axioms Kreps.DynamicChoice.RandomReturnControl.bellman_bound
#print axioms Kreps.DynamicChoice.RandomReturnControl.bellman_equality
#print axioms Kreps.DynamicChoice.RandomReturnControl.alpha_gap
#print axioms Kreps.DynamicChoice.RandomReturnControl.total
#print axioms Kreps.DynamicChoice.RandomReturnControl.total_le
#print axioms Kreps.DynamicChoice.RandomReturnControl.beta_total
#print axioms Kreps.DynamicChoice.RandomReturnControl.realizedReward
#print axioms Kreps.DynamicChoice.RandomReturnControl.realizedReward_nonneg
#print axioms Kreps.DynamicChoice.RandomReturnControl.mean_reward
#print axioms Kreps.DynamicChoice.RandomReturnControl.expectedPayoff
#print axioms Kreps.DynamicChoice.RandomReturnControl.expectedPayoff_eq
#print axioms Kreps.DynamicChoice.RandomReturnControl.problem_9
#print axioms Kreps.DynamicChoice.RandomReturnControl.problem_9_values
