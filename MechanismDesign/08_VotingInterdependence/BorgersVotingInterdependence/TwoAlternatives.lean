/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.GibbardSatterthwaite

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
