/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.GibbardSatterthwaite
import MWGSocialChoice.SinglePeaked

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
