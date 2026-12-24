/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.Definitions
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Random decision selection

Chambers and Echenique, *Revealed Preference Theory*, §2.5, pp. 31-32. A subject announces a
single-valued choice function `c`; each budget `B` is associated with a state `ω_B`, and the subject
is paid the element of `c(B)` in state `ω_B`. The payoff is an act, an element of `X^Ω`. The module
defines monotonicity of a relation over acts with respect to a relation over alternatives, and
determines when announcing `c` is optimal.

Correction. The book says that `c` dominates all elements of `X^Ω` iff `c` announces a best element
of every budget. Elements of `X^Ω` that are not available in the budgets make this false
(`claim_2_5_dominance_printed_false`). The statement holds with "all acts that come from
single-valued choice functions" (`claim_2_5_dominance`).

Departures. Different budgets must have different states, otherwise the act of `c` need not exist
(`claim_2_5_shared_state`). If some states belong to no budget, the payoff there must not depend on
the announcement: `claim_2_5_unassociated_state`. The set of states, the family of budgets and the
set of alternatives are arbitrary, and the relation over acts is only assumed monotonic.
-/

namespace CE.AbstractChoice

open CE.Foundations

variable {X Ω : Type*} {c : ChoiceFunction X} {R : X → X → Prop} {Q : (Ω → X) → (Ω → X) → Prop}
  {ω : Set X → Ω} {f : Ω → X}

/-- A relation `Q` over acts is **monotonic** with respect to `R` (p. 32): an act that is weakly
better in every state is weakly better, and strictly better if moreover it is strictly better in
some state. -/
def MonotonicOverActs (Q : (Ω → X) → (Ω → X) → Prop) (R : X → X → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ s, R (f s) (g s)) →
    Q f g ∧ ((∃ s, StrictPart R (f s) (g s)) → StrictPart Q f g)

/-- `f` is the act paid by the random decision selection mechanism to a subject who announces `c`
(p. 31): in state `ω_B` it pays the single element of `c(B)`. -/
def ChoiceFunction.PaysAct (c : ChoiceFunction X) (ω : Set X → Ω) (f : Ω → X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {f (ω B)}

/-- When different budgets have different states, a single-valued choice function has exactly one
act with given payoffs `d` in the states that belong to no budget (p. 31). -/
theorem claim_2_5_act_exists_unique (hc : c.SingleValued) (hω : Set.InjOn ω c.budgets)
    (d : Ω → X) : ∃! f : Ω → X, c.PaysAct ω f ∧ ∀ s ∉ ω '' c.budgets, f s = d s := by
  classical
  choose e he using hc
  let g : Ω → X := fun s =>
    if h : s ∈ ω '' c.budgets then e h.choose h.choose_spec.1 else d s
  have hcongr : ∀ D B (hD : D ∈ c.budgets) (hB : B ∈ c.budgets), D = B → e D hD = e B hB := by
    rintro D _ hD hB rfl
    rfl
  have hg : ∀ B (hB : B ∈ c.budgets), g (ω B) = e B hB := by
    intro B hB
    have h : ω B ∈ ω '' c.budgets := ⟨B, hB, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact hcongr _ _ _ _ (hω h.choose_spec.1 hB h.choose_spec.2)
  refine ⟨g, ⟨fun B hB => by rw [he B hB, hg B hB], fun s hs => by simp only [g, hs, ↓reduceDIte]⟩,
    fun f hf => ?_⟩
  funext s
  by_cases hs : s ∈ ω '' c.budgets
  · obtain ⟨B, hB, rfl⟩ := hs
    rw [hg B hB]
    exact Set.singleton_injective ((hf.1 B hB).symm.trans (he B hB))
  · rw [hf.2 s hs]
    simp only [g, hs, ↓reduceDIte]

/-- The acts of single-valued choice functions on the given budgets are the acts that pay in each
state `ω_B` an element of `B`. -/
theorem claim_2_5_acts_iff (c : ChoiceFunction X) (ω : Set X → Ω) (g : Ω → X) :
    (∀ B ∈ c.budgets, g (ω B) ∈ B) ↔
      ∃ c' : ChoiceFunction X, c'.budgets = c.budgets ∧ c'.PaysAct ω g := by
  constructor
  · intro h
    exact ⟨⟨c.budgets, fun B => {g (ω B)}, c.budget_nonempty,
      fun B _ => Set.singleton_nonempty _, fun B hB => Set.singleton_subset_iff.2 (h B hB)⟩, rfl,
      fun _ _ => rfl⟩
  · rintro ⟨c', hb, h⟩ B hB
    rw [← hb] at hB
    exact c'.choice_subset B hB (h B hB ▸ rfl)

/-- The general principle: among the acts `g` with `g s ∈ K s` in every state `s`, the act `f` is
`Q`-best iff `f s` is `R`-best in `K s` for every `s`. The only properties used are completeness of
`R` and monotonicity of `Q`. -/
theorem elicitation_best_iff (hR : CompleteRel R) (hQ : MonotonicOverActs Q R) {K : Ω → Set X}
    (hf : ∀ s, f s ∈ K s) :
    (∀ g : Ω → X, (∀ s, g s ∈ K s) → Q f g) ↔ ∀ s, ∀ x ∈ K s, R (f s) x := by
  classical
  constructor
  · intro h s x hx
    by_contra hn
    have hs : StrictPart R x (f s) := hR.strictPart_iff.2 hn
    have hQs := (hQ (Function.update f s x) f fun t => ?_).2 ⟨s, by simpa using hs⟩
    · refine hQs.2 (h _ fun t => ?_)
      rcases eq_or_ne t s with rfl | ht
      · simpa using hx
      · simpa [ht] using hf t
    · rcases eq_or_ne t s with rfl | ht
      · simpa using hs.1
      · simpa [ht] using claim_1_1_complete_reflexive hR (f t)
  · exact fun h g hg => (hQ f g fun s => h s (g s) (hg s)).1

/-- **The claim on p. 32**, corrected. Let `≽` be a preference relation over alternatives, `≽*` a
relation over acts that is monotonic with respect to it, and let different budgets have different
states. The act of `c` is `≽*`-better than the act of every single-valued choice function on the
same budgets, given equal payoffs in the states that belong to no budget, iff `c(B) = {y}` implies
`y ≽ x` for all `x ∈ B`. -/
theorem claim_2_5_dominance (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hω : Set.InjOn ω c.budgets) (hf : c.PaysAct ω f) :
    (∀ (c' : ChoiceFunction X) (g : Ω → X), c'.budgets = c.budgets → c'.PaysAct ω g →
        (∀ s ∉ ω '' c.budgets, g s = f s) → Q f g) ↔
      ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  have hfB := (claim_2_5_acts_iff c ω f).2 ⟨c, rfl, hf⟩
  let K : Ω → Set X := fun s => {x | (∀ B ∈ c.budgets, ω B = s → x ∈ B) ∧
    (s ∉ ω '' c.budgets → x = f s)}
  have hK := elicitation_best_iff (f := f) (K := K) hR.complete hQ
    fun s => ⟨fun B hB hs => hs ▸ hfB B hB, fun _ => rfl⟩
  have h1 : (∀ (c' : ChoiceFunction X) (g : Ω → X), c'.budgets = c.budgets → c'.PaysAct ω g →
      (∀ s ∉ ω '' c.budgets, g s = f s) → Q f g) ↔ ∀ g : Ω → X, (∀ s, g s ∈ K s) → Q f g := by
    constructor
    · intro h g hg
      obtain ⟨c', hb, hc'⟩ := (claim_2_5_acts_iff c ω g).1 fun B hB => (hg (ω B)).1 B hB rfl
      exact h c' g hb hc' fun s => (hg s).2
    · intro h c' g hb hc' hs
      refine h g fun s => ⟨?_, hs s⟩
      rintro B hB rfl
      exact (claim_2_5_acts_iff c ω g).2 ⟨c', hb, hc'⟩ B hB
  rw [h1, hK]
  constructor
  · intro h B hB y hy x hx
    obtain rfl : f (ω B) = y := Set.singleton_injective ((hf B hB).symm.trans hy)
    refine h (ω B) x ⟨fun D hD hDB => hω hD hB hDB ▸ hx, fun hn => (hn ⟨B, hB, rfl⟩).elim⟩
  · intro h s x hx
    by_cases hs : s ∈ ω '' c.budgets
    · obtain ⟨B, hB, rfl⟩ := hs
      exact h B hB _ (hf B hB) x (hx.1 B hB rfl)
    · exact hx.2 hs ▸ hR.refl x

/-- The corrected claim when every state belongs to a budget: the act of `c` dominates all acts that
pay an element of `B` in state `ω_B`. -/
theorem claim_2_5_dominance_all_states (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hω : Set.InjOn ω c.budgets) (hs : ∀ s, s ∈ ω '' c.budgets) (hf : c.PaysAct ω f) :
    (∀ g : Ω → X, (∀ B ∈ c.budgets, g (ω B) ∈ B) → Q f g) ↔
      ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  rw [← claim_2_5_dominance hR hQ hω hf]
  constructor
  · exact fun h c' g hb hg _ => h g ((claim_2_5_acts_iff c ω g).2 ⟨c', hb, hg⟩)
  · intro h g hg
    obtain ⟨c', hb, hc'⟩ := (claim_2_5_acts_iff c ω g).1 hg
    exact h c' g hb hc' fun s hn => (hn (hs s)).elim

/-- What domination of all of `X^Ω` means: `f` pays an `≽`-best element of the whole of `X` in every
state. -/
theorem claim_2_5_dominates_everything (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (f : Ω → X) : (∀ g : Ω → X, Q f g) ↔ ∀ s x, R (f s) x := by
  simpa using elicitation_best_iff (f := f) (K := fun _ => Set.univ) hR.complete hQ
    fun _ => trivial

/-- The half of the printed claim that is true (p. 32): if the act of `c` dominates all of `X^Ω`,
then `c` announces best elements. -/
theorem claim_2_5_dominance_printed_only_if (hR : IsPreference R) (hQ : MonotonicOverActs Q R)
    (hf : c.PaysAct ω f) (h : ∀ g : Ω → X, Q f g) :
    ∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x := by
  intro B hB y hy x _
  obtain rfl : f (ω B) = y := Set.singleton_injective ((hf B hB).symm.trans hy)
  exact (claim_2_5_dominates_everything hR hQ f).1 h (ω B) x

/-- The statewise relation `f s ≽ g s` for all `s` is monotonic. -/
theorem elicitation_statewise_monotonic (R : X → X → Prop) :
    MonotonicOverActs (fun f g : Ω → X => ∀ s, R (f s) (g s)) R :=
  fun _ _ h => ⟨h, fun ⟨s, hs⟩ => ⟨h, fun h' => hs.2 (h' s)⟩⟩

/-- **The claim on p. 32 as printed is false**: with the single budget `{0}` in the set of
alternatives `{0, 1}`, `1` better than `0`, and one state, the only choice function announces the
best element of its budget, but the act that pays `1` is strictly better. All preferences here are
complete and transitive, and every state belongs to a budget. -/
theorem claim_2_5_dominance_printed_false :
    ∃ (R : Bool → Bool → Prop) (Q : (Unit → Bool) → (Unit → Bool) → Prop)
      (c : ChoiceFunction Bool) (ω : Set Bool → Unit) (f : Unit → Bool),
      IsPreference R ∧ IsPreference Q ∧ MonotonicOverActs Q R ∧ c.SingleValued ∧
      Set.InjOn ω c.budgets ∧ (∀ s, s ∈ ω '' c.budgets) ∧ c.PaysAct ω f ∧
      (∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x) ∧ ¬ ∀ g : Unit → Bool, Q f g := by
  refine ⟨fun a b => b ≤ a, fun f g => g () ≤ f (), ⟨{{false}}, fun _ => {false}, ?_, ?_, ?_⟩,
    fun _ => (), fun _ => false, (claim_1_1_ge_linear Bool).isPreference,
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact Set.singleton_nonempty _
  · exact fun _ _ => Set.singleton_nonempty _
  · rintro _ rfl
    exact subset_rfl
  · exact fun f g h => ⟨h (), fun ⟨_, hs⟩ => hs⟩
  · exact fun _ _ => ⟨false, rfl⟩
  · rintro _ rfl _ rfl _
    rfl
  · exact fun _ => ⟨{false}, rfl, rfl⟩
  · exact fun _ _ => rfl
  · rintro _ rfl y hy x rfl
    exact Bool.false_le y
  · exact fun h => absurd (h fun _ => true) (by decide)

/-- A state that belongs to no budget matters if payoffs there may vary with the announcement: `c`
announces the best element of its only budget, all alternatives are available there, and still some
act that respects the budget is strictly better, because it pays more in the other state. -/
theorem claim_2_5_unassociated_state :
    ∃ (R : Bool → Bool → Prop) (Q : (Bool → Bool) → (Bool → Bool) → Prop)
      (c : ChoiceFunction Bool) (ω : Set Bool → Bool) (f g : Bool → Bool),
      IsPreference R ∧ MonotonicOverActs Q R ∧ Set.InjOn ω c.budgets ∧ c.PaysAct ω f ∧
      (∀ B ∈ c.budgets, ∀ y, c.choice B = {y} → ∀ x ∈ B, R y x) ∧
      (∀ B ∈ c.budgets, g (ω B) ∈ B) ∧ StrictPart Q g f := by
  have hQ := elicitation_statewise_monotonic (Ω := Bool) fun a b : Bool => b ≤ a
  refine ⟨fun a b => b ≤ a, fun f g => ∀ s, g s ≤ f s, ⟨{Set.univ}, fun _ => {true}, ?_, ?_, ?_⟩,
    fun _ => true, id, fun _ => true, (claim_1_1_ge_linear Bool).isPreference, hQ, ?_, ?_, ?_, ?_,
    (hQ _ _ fun s => Bool.le_true _).2 ⟨false, by unfold StrictPart; decide⟩⟩
  · rintro _ rfl
    exact Set.univ_nonempty
  · exact fun _ _ => Set.singleton_nonempty _
  · rintro _ rfl
    exact Set.subset_univ _
  · rintro _ rfl _ rfl _
    rfl
  · exact fun _ _ => rfl
  · intro B _ y hy x _
    obtain rfl : true = y := Set.singleton_injective hy
    exact Bool.le_true x
  · rintro _ rfl
    trivial

/-- If two budgets share a state, a single-valued choice function may have no act. -/
theorem claim_2_5_shared_state :
    ∃ c : ChoiceFunction Bool, c.SingleValued ∧ ¬ ∃ f : Unit → Bool, c.PaysAct (fun _ => ()) f := by
  refine ⟨⟨{{false}, {true}}, id, ?_, ?_, fun _ _ => subset_rfl⟩, ?_, ?_⟩
  · rintro _ (rfl | rfl) <;> exact Set.singleton_nonempty _
  · rintro _ (rfl | rfl) <;> exact Set.singleton_nonempty _
  · rintro _ (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨f, hf⟩
    have h1 : false = f () := Set.singleton_injective (hf {false} (Or.inl rfl))
    have h2 : true = f () := Set.singleton_injective (hf {true} (Or.inr rfl))
    exact absurd (h1.trans h2.symm) (by decide)

/-- An instance of the corrected claim with two overlapping budgets, `{0, 1}` and `{1, 2}`, two
states and a complete preference over acts (the sum of the payoffs): announcing the larger element
of each budget is optimal. -/
theorem claim_2_5_dominance_instance :
    ∃ (Q : (Bool → Fin 3) → (Bool → Fin 3) → Prop) (c : ChoiceFunction (Fin 3))
      (ω : Set (Fin 3) → Bool) (f : Bool → Fin 3),
      IsPreference Q ∧ MonotonicOverActs Q (fun a b => b ≤ a) ∧ Set.InjOn ω c.budgets ∧
      (∀ s, s ∈ ω '' c.budgets) ∧ c.PaysAct ω f ∧ f false = 1 ∧ f true = 2 ∧
      ∀ g : Bool → Fin 3, (∀ B ∈ c.budgets, g (ω B) ∈ B) → Q f g := by
  classical
  let ω : Set (Fin 3) → Bool := fun B => decide ((2 : Fin 3) ∈ B)
  let f : Bool → Fin 3 := fun s => bif s then 2 else 1
  have hω₁ : ω {0, 1} = false := by simp [ω]
  have hω₂ : ω {1, 2} = true := by simp [ω]
  let c : ChoiceFunction (Fin 3) :=
    { budgets := {{0, 1}, {1, 2}}
      choice := fun B => {f (ω B)}
      budget_nonempty := by rintro _ (rfl | rfl) <;> exact ⟨1, by simp⟩
      choice_nonempty := fun _ _ => Set.singleton_nonempty _
      choice_subset := by
        rintro _ (rfl | rfl)
        · simp [hω₁, f]
        · simp [hω₂, f] }
  have hQ : MonotonicOverActs (fun f g : Bool → Fin 3 =>
      (g false).val + (g true).val ≤ (f false).val + (f true).val) (fun a b => b ≤ a) := by
    unfold MonotonicOverActs StrictPart
    decide
  have hinj : Set.InjOn ω c.budgets := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    · rfl
    · exact absurd (hω₁.symm.trans (h.trans hω₂)) (by decide)
    · exact absurd (hω₂.symm.trans (h.trans hω₁)) (by decide)
    · rfl
  have hall : ∀ s, s ∈ ω '' c.budgets := fun s => by
    cases s
    · exact ⟨_, Or.inl rfl, hω₁⟩
    · exact ⟨_, Or.inr rfl, hω₂⟩
  have hpref : IsPreference fun f g : Bool → Fin 3 =>
      (g false).val + (g true).val ≤ (f false).val + (f true).val :=
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩
  refine ⟨_, c, ω, f, hpref, hQ, hinj, hall,
    fun _ _ => rfl, rfl, rfl, (claim_2_5_dominance_all_states
      (claim_1_1_ge_linear (Fin 3)).isPreference hQ hinj hall fun _ _ => rfl).2 ?_⟩
  rintro B hB y hy x hx
  obtain rfl : f (ω B) = y := Set.singleton_injective hy
  rcases hB with rfl | rfl
  · rw [hω₁]
    rcases hx with rfl | rfl <;> decide
  · rw [hω₂]
    rcases hx with rfl | rfl <;> decide

/-- The hats and shoes of p. 31. Goods are `0` (hat), `1` (left shoe), `2` (jacket), `3` (right
shoe). There is a utility over bundles for which the hat is better than the left shoe and the jacket
better than the right shoe when one item is received, but the pair of shoes is the best combination
when both budgets are offered at once. -/
theorem claim_2_5_complementarity :
    ∃ u : Finset (Fin 4) → ℕ, u {1} < u {0} ∧ u {3} < u {2} ∧
      ∀ a ∈ ({0, 1} : Finset (Fin 4)), ∀ b ∈ ({2, 3} : Finset (Fin 4)),
        ¬ (a = 1 ∧ b = 3) → u {a, b} < u {1, 3} :=
  ⟨fun S => if S = {1, 3} then 3 else (S ∩ {0, 2}).card, by decide, by decide, by decide⟩

/-- Monotonicity requires no separability (p. 32): a preference relation over acts with three states
and payoffs `0` or `1` that is monotonic with respect to `≥`, violates Savage's sure-thing principle
(P2), and is therefore not represented by any sum of statewise utilities; in particular it is not an
expected utility preference. -/
theorem claim_2_5_no_separability :
    ∃ Q : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsPreference Q ∧
      MonotonicOverActs Q (fun a b : Bool => b ≤ a) ∧
      (∃ f g f' g' : Fin 3 → Bool, (∀ s ≠ 2, f s = f' s ∧ g s = g' s) ∧ f 2 = g 2 ∧ f' 2 = g' 2 ∧
        StrictPart Q f g ∧ StrictPart Q g' f') ∧
      ¬ ∃ v : Fin 3 → Bool → ℝ, ∀ f g, Q f g ↔ ∑ s, v s (g s) ≤ ∑ s, v s (f s) := by
  let U : (Fin 3 → Bool) → ℕ := fun f =>
    2 * (f 0).toNat + (f 1).toNat + (f 2).toNat + 2 * ((f 1).toNat * (f 2).toNat)
  refine ⟨fun f g => U g ≤ U f, ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => h2.trans h1⟩, ?_,
    ⟨![true, false, false], ![false, true, false], ![true, false, true], ![false, true, true],
      by decide, rfl, rfl, by unfold StrictPart; decide, by unfold StrictPart; decide⟩, ?_⟩
  · unfold MonotonicOverActs StrictPart
    decide
  · rintro ⟨v, hv⟩
    have h1 := (hv ![false, true, false] ![true, false, false]).not.1 (by decide)
    have h2 := (hv ![true, false, true] ![false, true, true]).not.1 (by decide)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, not_le] at h1 h2
    linarith

end CE.AbstractChoice
