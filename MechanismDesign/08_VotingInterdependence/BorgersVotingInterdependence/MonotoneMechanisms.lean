/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.VotingDefinitions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic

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
