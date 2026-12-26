/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.SavageTheorem

/-!
# The text on the axioms

Gilboa, Section 11.1, p. 135, and Section 11.3, pp. 139-150: the claims that accompany the axioms.

* `claim_11_1_calibration`: comparing bets with the same prizes measures probability without
  knowledge of the utility.
* `claim_11_3_sure_thing`: with P1, an act that is weakly better given `A` and given `Aᶜ` is weakly
  better; `claim_11_3_splice_symm` is the symmetry of the notation `(g, A; f, Aᶜ)`.
* `claim_11_3_null_union`, `claim_11_3_state_null`, `claim_11_3_infinite_states`: P6 makes every
  state null, unions of null events are null, and so P5 and P6 require infinitely many states.
* `claim_11_3_P3_measurement`: P3 says that the ranking of outcomes is the same on all events that
  are not null.
* `claim_11_3_closeness`: the notion of closeness of acts behind P6.
* `claim_11_3_P7_all_states`: P7 for the event `S`.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Section 11.1 -/

/-- **Calibration without the utility** (Gilboa, p. 135): if `x` (100 dollars) is better than `y`
(0 dollars), then "`x` in case `A`" against "`x` in case `R`", where `R` is an event of the roulette
wheel, reveals how the probability of `A` compares with that of `R`, whatever the utility. If the
two outcomes are equivalent, the answers are uninformative. -/
theorem claim_11_1_calibration (h : IsFiniteProb Set.univ μ) (hr : RepresentsEU μ u r) (x y : X)
    (A R : Set S) :
    (OutPref r x y ∧ ¬ OutPref r y x → (r (bet x y A) (bet x y R) ↔ μ R ≤ μ A)) ∧
      (OutPref r x y ∧ OutPref r y x → r (bet x y A) (bet x y R)) := by
  unfold OutPref
  rw [hr.const h, hr.const h, hr, faIntegral_bet h, faIntegral_bet h]
  constructor
  · rintro ⟨-, hlt⟩
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.2 (not_le.1 hlt))]
  · rintro ⟨h1, h2⟩
    rw [le_antisymm h1 h2, sub_self, zero_mul, zero_mul]

/-! ### P2 and splicing -/

/-- The notation `(g, A; f, Aᶜ)` is symmetric: `f_A^g = g_{Aᶜ}^f` (Gilboa, p. 142). -/
theorem claim_11_3_splice_symm (f g : S → X) (A : Set S) : splice f g A = splice g f Aᶜ := by
  funext s
  by_cases hs : s ∈ A <;> simp [splice, hs]

/-- **The sure-thing principle** (Gilboa, pp. 140-141): an act that is weakly better given `A` and
weakly better given `Aᶜ` is weakly better. -/
theorem claim_11_3_sure_thing (h1 : AxiomP1 r) {f g : S → X} {A : Set S} (hA : CondPref r A f g)
    (hc : CondPref r Aᶜ f g) : r f g := by
  have := condPref_union h1 disjoint_compl_right hA hc f
  rwa [Set.union_compl_self, splice_univ, splice_univ] at this

/-- The argument of footnote 75 (Gilboa, p. 141), through the act `h` that equals `g` on `A` and `f`
on `Aᶜ`; one common act off (on) `A` is enough for each conditional preference, by P2. -/
theorem footnote_75 (h1 : AxiomP1 r) (h2 : AxiomP2 r) {f g k k' : S → X} {A : Set S}
    (hA : r (splice k f A) (splice k g A)) (hc : r (splice k' f Aᶜ) (splice k' g Aᶜ)) :
    r f (splice f g A) ∧ r (splice f g A) g ∧ r f g := by
  have h3 := (condPref_iff_splice h2 A f g k).2 hA f
  have h4 := (condPref_iff_splice h2 Aᶜ f g k').2 hc g
  rw [splice_self] at h3 h4
  rw [← claim_11_3_splice_symm] at h4
  exact ⟨h3, h4, h1.trans _ _ _ h3 h4⟩

/-! ### Null events -/

/-- Parts of null events are null. -/
theorem claim_11_3_null_subset {A B : Set S} (hA : IsNullEvent r A) (hB : B ⊆ A) :
    IsNullEvent r B := by
  have key : ∀ f g, CondPref r B f g := by
    intro f g k
    have h := (hA (splice k f B) (splice k g B)).1 k
    have e : ∀ f, splice k (splice k f B) A = splice k f B := by
      intro f
      funext s
      by_cases hs : s ∈ A
      · rw [splice_mem _ _ hs]
      · rw [splice_notMem _ _ hs, splice_notMem _ _ fun h => hs (hB h)]
    rwa [e, e] at h
  exact fun f g => ⟨key f g, key g f⟩

/-- **The union of null events is null** (Gilboa, p. 149). -/
theorem claim_11_3_null_union (h1 : AxiomP1 r) {A B : Set S} (hA : IsNullEvent r A)
    (hB : IsNullEvent r B) : IsNullEvent r (A ∪ B) := by
  have hB' := claim_11_3_null_subset hB (Set.sdiff_subset (s := B) (t := A))
  rw [← Set.union_sdiff_self]
  exact fun f g => ⟨condPref_union h1 Set.disjoint_sdiff_right (hA f g).1 (hB' f g).1,
    condPref_union h1 Set.disjoint_sdiff_right (hA f g).2 (hB' f g).2⟩

/-- The union of finitely many null events is null. -/
theorem claim_11_3_null_biUnion (h1 : AxiomP1 r) {ι : Type*} (F : Finset ι) (A : ι → Set S)
    (hA : ∀ i ∈ F, IsNullEvent r (A i)) : IsNullEvent r (⋃ i ∈ F, A i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f g
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨condPref_empty h1 f g, condPref_empty h1 g f⟩
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    exact claim_11_3_null_union h1 (hA a (Finset.mem_insert_self a F))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

/-- **P6 makes every state null** (Gilboa, pp. 148-149). -/
theorem claim_11_3_state_null (h1 : AxiomP1 r) (h6 : AxiomP6 r) (s : S) : IsNullEvent r {s} := by
  have key : ∀ f g, CondPref r {s} f g := by
    intro f g k
    by_contra hn
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (splice k f {s}) (strict_of_not h1 hn)
    have hs : s ∈ ⋃ i, P i := by rw [hP.iUnion_eq]; trivial
    obtain ⟨i, hsi⟩ := Set.mem_iUnion.1 hs
    have e : splice (splice k g {s}) (splice k f {s}) (P i) = splice k f {s} := by
      funext t
      by_cases ht : t ∈ P i
      · rw [splice_mem _ _ ht]
      · have : t ∉ ({s} : Set S) := fun h => ht (by
          rw [Set.mem_singleton_iff.1 h]
          exact hsi)
        rw [splice_notMem _ _ ht, splice_notMem _ _ this, splice_notMem _ _ this]
    have h2 := (hi i).1
    rw [e] at h2
    exact h2.2 h2.1
  exact fun f g => ⟨key f g, key g f⟩

/-- **P5 and P6 need infinitely many states** (Gilboa, pp. 148-149): with finitely many, `S` itself
would be null. -/
theorem claim_11_3_infinite_states (h1 : AxiomP1 r) (h5 : AxiomP5 r) (h6 : AxiomP6 r) :
    Infinite S := by
  by_contra hS
  rw [not_infinite_iff_finite] at hS
  have hf : (Set.univ : Set S).Finite := Set.toFinite _
  have h2 := claim_11_3_null_biUnion h1 hf.toFinset (fun s => {s})
    fun s _ => claim_11_3_state_null h1 h6 s
  have e : ⋃ i ∈ hf.toFinset, ({i} : Set S) = Set.univ := by
    ext s
    simp
  rw [e] at h2
  obtain ⟨f, g, hfg⟩ := h5
  have h3 := (h2 g f).1 f
  rw [splice_univ, splice_univ] at h3
  exact hfg.2 h3

/-! ### P3 -/

/-- On a null event a better outcome does not make the act strictly better, so P3 has to exclude
null events (Gilboa, p. 143). -/
theorem claim_11_3_P3_null {A : Set S} (hA : IsNullEvent r A) (f : S → X) (x y : X) :
    ¬ StrictPart r (splice f (constAct S x) A) (splice f (constAct S y) A) :=
  fun h => h.2 ((hA _ _).2 f)

/-- **P3 as independence of the measuring event** (Gilboa, p. 145): P3 holds iff the comparison of
two outcomes does not depend on the event, not null, on which they are received. -/
theorem claim_11_3_P3_measurement : AxiomP3 r ↔ ∀ (f : S → X) (A B : Set S), ¬ IsNullEvent r A →
    ¬ IsNullEvent r B → ∀ x y : X,
      (r (splice f (constAct S x) A) (splice f (constAct S y) A) ↔
        r (splice f (constAct S x) B) (splice f (constAct S y) B)) := by
  constructor
  · intro h3 f A B hA hB x y
    exact (h3 f A hA x y).symm.trans (h3 f B hB x y)
  · intro h f A hA x y
    have hS : ¬ IsNullEvent r (Set.univ : Set S) := fun hS =>
      hA (claim_11_3_null_subset hS (Set.subset_univ A))
    have := h f Set.univ A hS hA x y
    rwa [splice_univ, splice_univ] at this

/-! ### P6 and P7 -/

/-- **Closeness of acts** (Gilboa, p. 148): for expected utility with a bounded utility, `f ≻ g`
survives a change of either act on an event of small probability. -/
theorem claim_11_3_closeness (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) {f g : S → X} (hfg : StrictPart r f g) :
    ∃ ε > 0, ∀ f' : S → X, (μ {s | f s ≠ f' s} < ε → StrictPart r f' g) ∧
      (μ {s | g s ≠ f' s} < ε → StrictPart r f f') := by
  obtain ⟨C, hC⟩ := id hb
  have hlt := hr.strict.1 hfg
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hC' : ∀ x, |u x| ≤ |C| := fun x => (hC x).trans (le_abs_self C)
  set d := faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s)) with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have key : ∀ k f' : S → X, μ {s | k s ≠ f' s} < d / (2 * |C| + 1) →
      |faIntegral μ (fun s => u (f' s)) - faIntegral μ (fun s => u (k s))| < d := by
    intro k f' hs
    rw [← evInt_compl h (bounded_act hb f') {s | k s ≠ f' s},
      ← evInt_compl h (bounded_act hb k) {s | k s ≠ f' s}]
    have e : evInt μ (fun s => u (f' s)) {s | k s ≠ f' s}ᶜ =
        evInt μ (fun s => u (k s)) {s | k s ≠ f' s}ᶜ :=
      evInt_congr fun s hs => by
        have : k s = f' s := not_not.1 hs
        rw [this]
    have h1 := abs_le.1 (abs_evInt_le h (fun s => hC' (f' s)) {s | k s ≠ f' s})
    have h2 := abs_le.1 (abs_evInt_le h (fun s => hC' (k s)) {s | k s ≠ f' s})
    have h3 := (lt_div_iff₀ (by positivity)).1 hs
    have h4 := prob_nonneg h {s | k s ≠ f' s}
    rw [e, abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨d / (2 * |C| + 1), by positivity, fun f' => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [hr.strict]
    linarith [(abs_lt.1 (key f f' hs)).1]
  · rw [hr.strict]
    linarith [(abs_lt.1 (key g f' hs)).2]

/-- **P7 for the event `S`** (Gilboa, p. 150): an act that is weakly better than every outcome `g`
may give is weakly better than `g`. -/
theorem claim_11_3_P7_all_states (h7 : AxiomP7 r) (f g : S → X) :
    ((∀ s, r f (constAct S (g s))) → r f g) ∧ ((∀ s, r (constAct S (g s)) f) → r g f) := by
  constructor
  · intro h
    have := (h7 f g Set.univ).1 (fun s _ k => by rw [splice_univ, splice_univ]; exact h s) f
    rwa [splice_univ, splice_univ] at this
  · intro h
    have := (h7 f g Set.univ).2 (fun s _ k => by rw [splice_univ, splice_univ]; exact h s) f
    rwa [splice_univ, splice_univ] at this

end Gilboa.Savage
