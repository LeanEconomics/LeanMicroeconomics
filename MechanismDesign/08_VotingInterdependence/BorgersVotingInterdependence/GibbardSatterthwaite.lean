/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.RenyFigures
import Mathlib.SetTheory.Cardinal.Finite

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
