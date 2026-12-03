/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.NashImplementation
import MWGSocialChoice.SocialChoiceFunctions

/-!
# Maskin's theorem: sufficient conditions for Nash implementation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.4 "Nash Implementation",
pp. 186-189: Proposition 187.2 (Maskin) with Repullo's game form, the claims in its proof, the
p. 186 claim on own-relation announcements and the p. 189 claims on choice functions with no
veto power (up to Example 189.1).

* **Repullo's game form** (`repulloForm`): actions `Aᵢ = P × C × ℕ`. Rule 1: if all players
  except `j` play `(≿, c, m)` with `c ∈ f(≿)`, the outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c`
  otherwise. Rule 2: otherwise the outcome is `cₖ` for a player `k` with the largest number (the
  tie-break is a fixed choice). Rule 1 is well defined when `|N| ≥ 3` and a largest number
  exists (`claim_10_4_h`).
* **Proposition 187.2** (`proposition_187_2`): with `|N| ≥ 3`, a monotonic choice rule with no
  veto power is Nash-implemented by Repullo's game form, for an arbitrary set `P` of profiles of
  weak orders (not necessarily a product set) and set-valued `f` (values may be empty). The two
  halves are `claim_10_4_i` (each `c ∈ f(≿)` is an equilibrium outcome) and `claim_10_4_j` (each
  equilibrium outcome lies in `f(≿)`). Bridge: on type profiles with Bernoulli utilities
  (MWG's product setting) the statement also follows from MWG's `maskin_fullyImplements`
  (`proposition_187_2_mwg`); MWG's messages range over type profiles and utilities need not
  exist for O&R's weak orders on an arbitrary `C`, so the general case is proved directly.
* **Correction (inventory E3).** The proof says a deviation from `((≿, c, 0))ᵢ` that affects the
  outcome yields `c' ≺ⱼ c`; rule 1 only gives `c ≿ⱼ c'` (`claim_10_4_i`), and the strict
  version is false (`claim_10_4_i_printed_false`). The equilibrium claim is unaffected. The
  undefined `≿'` in the third case's deviation `(≿', b, m'')` may be any profile in `P`.
* **Own-relation announcements** (`claim_10_4_c`, p. 186). Lemma 185.2 fails if each player
  announces only his own preference relation: three players, three outcomes and a two-profile
  set `P` on which a monotonic rule with no veto power (so Nash-implementable, and also
  truthfully Nash-implementable with profile announcements) has no game form with own-relation
  announcements in which truth is a Nash equilibrium with outcome in `f(≿)`. (Solomon's example
  is not a counterexample: it is not Nash-implementable at all.)
* **Choice functions** (p. 189). If `|C| ≥ 3` and `P` is all profiles, no monotonic choice
  function has no veto power (`claim_10_4_k`; via MWG Proposition 21.E.1, the Muller-Satterthwaite
  theorem: monotonic (SPA, `claim_10_4_l`) and weakly Paretian imply dictatorial).
-/

namespace OR.Implementation

universe u v

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Repullo's game form -/

/-- An action in Repullo's game form: a profile in `P`, an outcome and a nonnegative integer. -/
abbrev RepulloMsg (P : Set (PrefProfile ι C)) (C : Type v) : Type (max u v) := P × C × ℕ

open Classical in
/-- The outcome function of Repullo's game form (O&R, proof of Proposition 187.2, pp. 187-188).
Rule 1: if for some `j` every player other than `j` plays `x = (≿, c, m)` with `c ∈ f(≿)`, the
outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c` otherwise. Rule 2: otherwise, the outcome announced by a
player with the largest number (a fixed choice among ties). -/
noncomputable def repulloOutcome [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) (m : ι → RepulloMsg P C) : C :=
  if h : ∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → m i = x.2 then
    if h.choose.2.1.1 h.choose.1 h.choose.2.2.1 (m h.choose.1).2.1 then (m h.choose.1).2.1
    else h.choose.2.2.1
  else (m (Finset.univ.exists_max_image (fun k => (m k).2.2) Finset.univ_nonempty).choose).2.1

/-- Repullo's game form: actions `P × C × ℕ` for every player. -/
noncomputable def repulloForm [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) : StrategicGameForm (fun _ : ι => RepulloMsg P C) C :=
  ⟨repulloOutcome P f⟩

open Classical in
/-- Rule 1 of Repullo's game form, with `|N| ≥ 3`: if every player other than `j` plays
`x = (≿, c, m)` with `c ∈ f(≿)`, the outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c` otherwise. -/
theorem repullo_rule1 [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} {m : ι → RepulloMsg P C} {j : ι}
    {x : RepulloMsg P C} (hx : x.2.1 ∈ f x.1.1) (h : ∀ i, i ≠ j → m i = x) :
    repulloOutcome P f m = if x.1.1 j x.2.1 (m j).2.1 then (m j).2.1 else x.2.1 := by
  have hex : ∃ y : ι × RepulloMsg P C, y.2.2.1 ∈ f y.2.1.1 ∧ ∀ i, i ≠ y.1 → m i = y.2 :=
    ⟨(j, x), hx, h⟩
  unfold repulloOutcome
  rw [dite_eq_left hex]
  obtain ⟨-, hy⟩ := hex.choose_spec
  generalize hex.choose = y at hy ⊢
  obtain ⟨j0, x0⟩ := y
  simp only at hy ⊢
  obtain ⟨k, hkj, hkj0⟩ := MWG.MechanismDesign.nash_exists_third h3 j j0
  have e : x0 = x := (hy k hkj0).symm.trans (h k hkj)
  subst e
  by_cases hj : j0 = j
  · rw [hj]
  · have h1 : m j = x0 := hy j (Ne.symm hj)
    have h2 : m j0 = x0 := h j0 hj
    rw [h1, h2, ite_self, ite_self]

/-- The outcome function of `repulloForm`. -/
theorem repulloForm_outcome [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) (m : ι → RepulloMsg P C) :
    (repulloForm P f).outcome m = repulloOutcome P f m :=
  rfl

/-- Rule 2 of Repullo's game form: when rule 1 does not apply, a player announcing a strictly
largest number obtains the outcome he announces. -/
theorem repullo_rule2 [Fintype ι] [Nonempty ι] {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C}
    {m : ι → RepulloMsg P C} {k : ι}
    (hno : ¬∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → m i = x.2)
    (hwin : ∀ i, i ≠ k → (m i).2.2 < (m k).2.2) : repulloOutcome P f m = (m k).2.1 := by
  unfold repulloOutcome
  rw [dite_eq_right hno]
  have hw := (Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty).choose_spec
  generalize (Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty).choose
    = w at hw ⊢
  by_cases hwk : w = k
  · rw [hwk]
  · exact absurd (hw.2 k (Finset.mem_univ k)) (not_le.2 (hwin w hwk))

open Classical in
/-- **Claim** (O&R, §10.4, pp. 187-188). Repullo's outcome function is well defined when
`|N| ≥ 3`: (i) if rule 1 applies with two descriptions `(j, (≿, c, m))` and `(j', (≿', c', m'))`,
the two prescribed outcomes coincide; (ii) since the numbers are nonnegative integers and `N`
is finite, a largest number exists; (iii) if all players play the same `(≿, c, m)` with
`c ∈ f(≿)` the outcome is `c`. -/
theorem claim_10_4_h [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} (m : ι → RepulloMsg P C) :
    (∀ (j j' : ι) (x x' : RepulloMsg P C), x.2.1 ∈ f x.1.1 → (∀ i, i ≠ j → m i = x) →
      x'.2.1 ∈ f x'.1.1 → (∀ i, i ≠ j' → m i = x') →
      (if x.1.1 j x.2.1 (m j).2.1 then (m j).2.1 else x.2.1) =
        if x'.1.1 j' x'.2.1 (m j').2.1 then (m j').2.1 else x'.2.1) ∧
      (∃ k, ∀ i, (m i).2.2 ≤ (m k).2.2) ∧
      ∀ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 → (∀ i, m i = x) → repulloOutcome P f m = x.2.1 := by
  refine ⟨fun j j' x x' hx h hx' h' => ?_, ?_, fun x hx h => ?_⟩
  · rw [← repullo_rule1 h3 hx h, ← repullo_rule1 h3 hx' h']
  · obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty
    exact ⟨k, fun i => hk i (Finset.mem_univ i)⟩
  · obtain ⟨j⟩ := ‹Nonempty ι›
    rw [repullo_rule1 h3 hx (j := j) fun i _ => h i, h j, ite_self]

/-- In Repullo's game form, a player `k` such that the other players do not all play a common
`(≿, c, m)` with `c ∈ f(≿)` obtains any outcome `b` by announcing it with a number larger than
everybody else's (rule 2; uses `|N| ≥ 3`). -/
theorem repullo_win [Fintype ι] [Nonempty ι] [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} {m : ι → RepulloMsg P C} {k : ι}
    (hno : ¬∃ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 ∧ ∀ i, i ≠ k → m i = x) (q : P) (b : C) :
    repulloOutcome P f (update m k (q, b, ∑ i, (m i).2.2 + 1)) = b := by
  have hle : ∀ i, (m i).2.2 < ∑ i, (m i).2.2 + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => (m i).2.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have h := repullo_rule2 (P := P) (f := f) (m := update m k (q, b, ∑ i, (m i).2.2 + 1))
    (k := k) ?_ ?_
  · rw [h, update_self]
  · rintro ⟨⟨j', x'⟩, hx', hall⟩
    simp only at hx' hall
    by_cases hj : j' = k
    · subst hj
      exact hno ⟨x', hx', fun i hi => by rw [← hall i hi, update_of_ne hi]⟩
    · obtain ⟨h0, h0j, h0k⟩ := MWG.MechanismDesign.nash_exists_third h3 j' k
      have e1 := hall k (Ne.symm hj)
      have e2 := hall h0 h0j
      rw [update_self] at e1
      rw [update_of_ne h0k, ← e1] at e2
      have := hle h0
      rw [e2] at this
      exact lt_irrefl _ this
  · intro i hi
    rw [update_of_ne hi, update_self]
    exact hle i

/-- **Claim** (O&R, §10.4, p. 188, proof of Proposition 187.2), corrected (inventory E3). If
`c ∈ f(≿)`, the profile in which every player plays `(≿, c, 0)` is a Nash equilibrium of
`⟨G, ≿⟩` with outcome `c`: any deviation of a player `j` yields an outcome `c'` with
`c ≿ⱼ c'` (weakly; the book's strict `c' ≺ⱼ c` is false, `claim_10_4_i_printed_false`). -/
theorem claim_10_4_i [Fintype ι] [Nonempty ι] [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} (hP : ∀ p ∈ P, IsPrefProfile p) (f : ChoiceRule ι C)
    {p : PrefProfile ι C} (hp : p ∈ P) {c : C} (hc : c ∈ f p) :
    (fun _ => (⟨p, hp⟩, c, 0)) ∈ nashSet (repulloForm P f) p ∧
      (repulloForm P f).outcome (fun _ => (⟨p, hp⟩, c, 0)) = c ∧
      ∀ j (y : RepulloMsg P C),
        p j c ((repulloForm P f).outcome (update (fun _ => (⟨p, hp⟩, c, 0)) j y)) := by
  classical
  have hout : (repulloForm P f).outcome (fun _ => (⟨p, hp⟩, c, 0)) = c :=
    (claim_10_4_h h3 _).2.2 (⟨p, hp⟩, c, 0) hc fun _ => rfl
  have hdev : ∀ j (y : RepulloMsg P C),
      p j c ((repulloForm P f).outcome (update (fun _ => (⟨p, hp⟩, c, 0)) j y)) := by
    intro j y
    change p j c (repulloOutcome P f _)
    rw [repullo_rule1 h3 (x := (⟨p, hp⟩, c, 0)) (j := j) hc
      fun i hi => by rw [update_of_ne hi], update_self]
    split_ifs with hcy
    · exact hcy
    · exact (hP p hp j).refl c
  refine ⟨?_, hout, hdev⟩
  rw [mem_nashSet_iff_update]
  intro j y
  rw [hout]
  exact hdev j y

/-- **Claim** (O&R, §10.4, p. 188, proof of Proposition 187.2). If `|N| ≥ 3` and `f` is
monotonic with no veto power, every Nash equilibrium outcome of `⟨G, ≿⟩` (Repullo's game form)
lies in `f(≿)`. The three cases of the book: (1) all players play `(≿', c*, m)` with
`c* ∈ f(≿')`: if `c* ∉ f(≿)`, monotonicity gives `i`, `b` with `c* ≿'ᵢ b` and `b ≻ᵢ c*`, and
`i` obtains `b` by deviating to `(≿', b, 0)`; (2) all players except one, `j`, play such an
action: every `k ≠ j` obtains any outcome by announcing it with a larger number, so `c*` is a
favourite of all players except `j`; (3) otherwise every player can do so, and `c*` is a
favourite of everybody. In cases (2) and (3) no veto power gives `c* ∈ f(≿)`. -/
theorem claim_10_4_j [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C}
    (hM : IsMonotonic P f) (hV : HasNoVetoPower P f) {p : PrefProfile ι C} (hp : p ∈ P)
    {a : ι → RepulloMsg P C} (ha : a ∈ nashSet (repulloForm P f) p) :
    (repulloForm P f).outcome a ∈ f p := by
  classical
  rw [mem_nashSet_iff_update] at ha
  change repulloOutcome P f a ∈ f p
  have key : ∀ k, (¬∃ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 ∧ ∀ i, i ≠ k → a i = x) →
      ∀ y, p k (repulloOutcome P f a) y := by
    intro k hno y
    have h := ha k (⟨p, hp⟩, y, ∑ i, (a i).2.2 + 1)
    change p k (repulloOutcome P f a) (repulloOutcome P f _) at h
    rwa [repullo_win h3 hno] at h
  by_cases A : ∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → a i = x.2
  · obtain ⟨⟨j, x⟩, hx, hA⟩ := A
    simp only at hx hA
    by_cases hj : a j = x
    · -- Case 1: consensus on `x = (≿', c*, m)` with `c* ∈ f(≿')`.
      have hout : repulloOutcome P f a = x.2.1 := by
        rw [repullo_rule1 h3 hx hA, hj, ite_self]
      rw [hout]
      by_contra hcf
      obtain ⟨i, b, hib, hs⟩ := hM x.1.1 x.1.2 p hp x.2.1 hx hcf
      have h := ha i (x.1, b, 0)
      change p i (repulloOutcome P f a) (repulloOutcome P f _) at h
      rw [hout, repullo_rule1 h3 (j := i) (x := x) hx (fun k hk => by
        rw [update_of_ne hk]
        by_cases hkj : k = j
        · rw [hkj, hj]
        · exact hA k hkj), update_self] at h
      simp only [hib, ↓reduceIte] at h
      exact hs.2 h
    · -- Case 2: all players except `j` agree on `x`; `j` does not.
      refine hV p hp _ j fun k hkj => key k ?_
      rintro ⟨x', -, hx'⟩
      obtain ⟨h0, h0j, h0k⟩ := MWG.MechanismDesign.nash_exists_third h3 j k
      have e : x' = x := (hx' h0 h0k).symm.trans (hA h0 h0j)
      exact hj (e ▸ hx' j (Ne.symm hkj))
  · -- Case 3: rule 1 does not apply.
    obtain ⟨j⟩ := ‹Nonempty ι›
    refine hV p hp _ j fun k _ => key k ?_
    rintro ⟨x, hx, hx'⟩
    exact A ⟨(k, x), hx, hx'⟩

/-- **Proposition 187.2** (Maskin; O&R, pp. 187-188, Repullo's proof). If `G` is the set of
strategic game forms and `|N| ≥ 3`, every monotonic choice rule with no veto power is
Nash-implementable: Repullo's game form Nash-implements it. `P` is any set of profiles of weak
orders and `f` is set-valued. -/
theorem proposition_187_2 [Fintype ι] (h3 : 3 ≤ Fintype.card ι) (P : Set (PrefProfile ι C))
    (hP : ∀ p ∈ P, IsPrefProfile p) (f : ChoiceRule ι C) (hM : IsMonotonic P f)
    (hV : HasNoVetoPower P f) : IsNashImplementable.{u, v, max u v} P f := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨_, repulloForm P f, Set.mem_univ _, fun p hp => Set.ext fun c => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    exact claim_10_4_j h3 hM hV hp ha
  · obtain ⟨h1, h2, -⟩ := claim_10_4_i h3 hP f hp hc
    exact ⟨_, h1, h2⟩

/-- Repullo's game form itself Nash-implements `f` (the form of Proposition 187.2 used in the
bridge and instances). -/
theorem repulloForm_implements [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} (hP : ∀ p ∈ P, IsPrefProfile p) {f : ChoiceRule ι C}
    (hM : IsMonotonic P f) (hV : HasNoVetoPower P f) :
    SImplements nash P (repulloForm P f) f := by
  classical
  intro p hp
  refine Set.ext fun c => ⟨?_, fun hc => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact claim_10_4_j h3 hM hV hp ha
  · obtain ⟨h1, h2, -⟩ := claim_10_4_i h3 hP f hp hc
    exact ⟨_, h1, h2⟩

/-- **Proposition 187.2** (O&R, p. 187), bridge to MWG: on the profiles induced by types and
Bernoulli utilities (MWG's product setting), a monotonic choice rule with no veto power is
Nash-implemented by MWG's Maskin mechanism, by MWG's `maskin_fullyImplements`
(Proposition 23.BB.3 for correspondences). -/
theorem proposition_187_2_mwg [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ) (f : ChoiceRule ι C)
    (hM : IsMonotonic (Set.range (typeProfile u)) f)
    (hV : HasNoVetoPower (Set.range (typeProfile u)) f) :
    SImplements nash (Set.range (typeProfile u))
      (MWG.MechanismDesign.maskinMech u fun θ => f (typeProfile u θ)) f := by
  classical
  exact (sImplements_nash_iff u _ f).2 (MWG.MechanismDesign.maskin_fullyImplements h3
    ((isMonotonic_range_iff u f).1 hM) ((hasNoVetoPower_range_iff u f).1 hV))

/-- With three players, outcomes `Bool` and every player indifferent, all outcomes are chosen. -/
def maskinIndiffP : Set (PrefProfile (Fin 3) Bool) := {indifferentProfile (Fin 3) Bool}

/-- **Claim** (O&R, §10.4, p. 188), as printed, is false: "any deviation ... that affects the
outcome has the property that the outcome is `c' ≺ⱼ c`". With three players, outcomes `Bool`,
everyone indifferent and `f(≿) = {true, false}` (monotonic, no veto power), from
`((≿, true, 0))ᵢ` player `0`'s deviation to `(≿, false, 0)` changes the outcome to `false`,
which is not strictly worse for him. -/
theorem claim_10_4_i_printed_false :
    IsMonotonic maskinIndiffP (fun _ => Set.univ) ∧
      HasNoVetoPower maskinIndiffP (fun _ => Set.univ) ∧
      ∃ (hp : indifferentProfile (Fin 3) Bool ∈ maskinIndiffP) (j : Fin 3)
        (y : RepulloMsg maskinIndiffP Bool),
        (repulloForm maskinIndiffP (fun _ => Set.univ)).outcome
            (update (fun _ => (⟨_, hp⟩, true, 0)) j y) ≠ true ∧
          ¬Strict (indifferentProfile (Fin 3) Bool j) true
            ((repulloForm maskinIndiffP (fun _ => Set.univ)).outcome
              (update (fun _ => (⟨_, hp⟩, true, 0)) j y)) := by
  have hp : indifferentProfile (Fin 3) Bool ∈ maskinIndiffP := Set.mem_singleton _
  refine ⟨fun _ _ _ _ _ _ hc' => absurd (Set.mem_univ _) hc',
    fun _ _ _ _ _ => Set.mem_univ _, hp, 0, (⟨_, hp⟩, false, 0), ?_, fun h => h.2 trivial⟩
  rw [repulloForm_outcome]
  rw [repullo_rule1 (by simp) (x := (⟨_, hp⟩, true, 0)) (j := 0) (Set.mem_univ _)
    fun i hi => by rw [update_of_ne hi], update_self]
  simp [indifferentProfile]

/-! ### Own-relation announcements (claim 10.4.c) -/

/-- The profile `θ` of `claim_10_4_c` over outcomes `a = 0`, `b = 1`, `d = 2`:
`d ≻₀ b ≻₀ a`, `a ≻₁ d ≻₁ b`, `a ≻₂ b ≻₂ d`. -/
def ownTheta : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![0, 1, 2], ![2, 0, 1], ![2, 1, 0]]

/-- The profile `θ'` of `claim_10_4_c`: `b ≻'₀ d ≻'₀ a`, `d ≻'₁ a ≻'₁ b`, `a ≻'₂ b ≻'₂ d`
(player `2`'s relation is the same as in `θ`). -/
def ownTheta' : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

/-- The set `P = {θ, θ'}`. -/
def ownP : Set (PrefProfile (Fin 3) (Fin 3)) := {ownTheta, ownTheta'}

/-- The rule `f(θ) = {a}`, `f(θ') = {b}` (distinguished by player `1`'s ranking of `a` and `d`). -/
def ownRule : ChoiceRule (Fin 3) (Fin 3) := fun p => {c | (c = 0 ∧ p 1 0 2) ∨ (c = 1 ∧ ¬p 1 0 2)}

/-- `f(θ) = {a}`. -/
theorem ownRule_theta : ownRule ownTheta = {0} := by
  ext c
  simp only [ownRule, ownTheta, rankProfile, MWG.SocialChoice.natPref, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  revert c
  decide

/-- `f(θ') = {b}`. -/
theorem ownRule_theta' : ownRule ownTheta' = {1} := by
  ext c
  simp only [ownRule, ownTheta', rankProfile, MWG.SocialChoice.natPref, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  revert c
  decide

/-- Every member of `ownP` is a preference profile. -/
theorem ownP_isPrefProfile : ∀ p ∈ ownP, IsPrefProfile p := by
  intro p hp
  rcases hp with rfl | hp
  · exact rankProfile_isPrefProfile _
  · rw [Set.mem_singleton_iff.1 hp]
    exact rankProfile_isPrefProfile _

/-- `ownRule` is monotonic on `ownP`. -/
theorem ownRule_monotonic : IsMonotonic ownP ownRule := by
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [ownRule_theta, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨1, 2, ?_⟩
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ownRule_theta', Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨0, 2, ?_⟩
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- `ownRule` has no veto power on `ownP`. -/
theorem ownRule_noVeto : HasNoVetoPower ownP ownRule := by
  intro p hp
  rcases hp with rfl | hp
  · rw [ownRule_theta]
    simp only [ownTheta, rankProfile, MWG.SocialChoice.natPref, Set.mem_singleton_iff]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ownRule_theta']
    simp only [ownTheta', rankProfile, MWG.SocialChoice.natPref, Set.mem_singleton_iff]
    decide

/-- **Claim** (O&R, §10.4, p. 186). In Lemma 185.2 it is essential that each player announce a
preference *profile*, not only his own preference relation (unlike Lemma 181.4(b)). With three
players, outcomes `{a, b, d}` and `P = {θ, θ'}` (player `2`'s relation the same in both), the
rule `f(θ) = {a}`, `f(θ') = {b}` is monotonic with no veto power, hence Nash-implementable
(Proposition 187.2) and truthfully Nash-implementable (Lemma 185.2), but no game form whose
actions are the preference relations on `C` has, for every `≿ ∈ P`, the own-relation profile
`(≿ᵢ)ᵢ` as a Nash equilibrium of `⟨G*, ≿⟩` with outcome in `f(≿)`: at the announcement
`(θ'₀, θ₁, θ₂)`, a deviation from `θ` by player `0` and from `θ'` by player `1`, the outcome
would have to be `a` (player `0`'s strict worst under `θ`) and `b` (player `1`'s strict worst
under `θ'`). -/
theorem claim_10_4_c :
    IsNashImplementable.{0, 0, 0} ownP ownRule ∧ IsTruthfullyNashImplementable ownP ownRule ∧
      ¬∃ G' : StrategicGameForm (fun _ : Fin 3 => PrefRel (Fin 3)) (Fin 3),
        ∀ p (hp : p ∈ ownP), reportProfile p (ownP_isPrefProfile p hp) ∈ nashSet G' p ∧
          G'.outcome (reportProfile p (ownP_isPrefProfile p hp)) ∈ ownRule p := by
  have hN : IsNashImplementable.{0, 0, 0} ownP ownRule :=
    proposition_187_2 (by simp) ownP ownP_isPrefProfile ownRule ownRule_monotonic ownRule_noVeto
  refine ⟨hN, lemma_185_2 ownP ownRule (fun p hp => ?_) hN, ?_⟩
  · rcases hp with rfl | hp
    · rw [ownRule_theta]
      exact Set.singleton_nonempty _
    · rw [Set.mem_singleton_iff.1 hp, ownRule_theta']
      exact Set.singleton_nonempty _
  · rintro ⟨G', hG'⟩
    have hT : ownTheta ∈ ownP := Set.mem_insert _ _
    have hT' : ownTheta' ∈ ownP := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    obtain ⟨hn, ho⟩ := hG' ownTheta hT
    obtain ⟨hn', ho'⟩ := hG' ownTheta' hT'
    rw [ownRule_theta, Set.mem_singleton_iff] at ho
    rw [ownRule_theta', Set.mem_singleton_iff] at ho'
    set r := reportProfile ownTheta (ownP_isPrefProfile _ hT)
    set r' := reportProfile ownTheta' (ownP_isPrefProfile _ hT')
    have hm : update r 0 (r' 0) = update r' 1 (r 1) := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · simp only [Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne]
        rfl
    have h0 := (mem_nashSet_iff_update G' ownTheta r).1 hn 0 (r' 0)
    have h1 := (mem_nashSet_iff_update G' ownTheta' r').1 hn' 1 (r 1)
    rw [ho] at h0
    rw [ho', ← hm] at h1
    revert h0 h1
    generalize G'.outcome (update r 0 (r' 0)) = z
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref]
    revert z
    decide

/-- **Proposition 187.2** (O&R, p. 187), non-vacuity: the rule of `claim_10_4_c` is monotonic
with no veto power on a set of preference profiles with three players, and Repullo's game form
Nash-implements it. -/
theorem proposition_187_2_instance :
    (∀ p ∈ ownP, IsPrefProfile p) ∧ IsMonotonic ownP ownRule ∧ HasNoVetoPower ownP ownRule ∧
      SImplements nash ownP (repulloForm ownP ownRule) ownRule :=
  ⟨ownP_isPrefProfile, ownRule_monotonic, ownRule_noVeto,
    repulloForm_implements (by simp) ownP_isPrefProfile ownRule_monotonic ownRule_noVeto⟩

/-! ### Choice functions with no veto power (p. 189) -/

/-- **Claim** (O&R, §10.4, p. 189). A monotonic choice function on all profiles satisfies Muller
and Satterthwaite's strong positive association (MWG's monotonicity, Definition 21.E.4, on the
domain `𝓡^I` of all rational profiles): if the chosen outcome maintains its position from `≿`
to `≿'`, it is still chosen at `≿'`. Conversely such a choice function is monotonic. -/
theorem claim_10_4_l (f : ChoiceRule ι C) (φ : PrefProfile ι C → C)
    (hφ : ∀ p ∈ allProfiles ι C, f p = {φ p}) :
    IsMonotonic (allProfiles ι C) f ↔
      MWG.SocialChoice.Monotonic (MWG.SocialChoice.RationalProfiles ι C) φ := by
  have hR : ∀ p, p ∈ MWG.SocialChoice.RationalProfiles ι C ↔ p ∈ allProfiles ι C :=
    fun p => ⟨fun h i => isPreference_iff_rational.mpr (h i),
      fun h i => isPreference_iff_rational.mp (h i)⟩
  rw [claim_10_4_d (allProfiles ι C) (fun _ hp => hp)]
  constructor
  · intro h p hp p' hp' hmain
    have := h p ((hR p).1 hp) p' ((hR p').1 hp') (φ p) (by rw [hφ p ((hR p).1 hp)]; rfl)
      fun i b hb => hmain i b hb
    rw [hφ p' ((hR p').1 hp')] at this
    exact (Set.mem_singleton_iff.1 this).symm
  · intro h p hp p' hp' c hc hL
    rw [hφ p hp, Set.mem_singleton_iff] at hc
    subst hc
    rw [hφ p' hp', h p ((hR p).2 hp) p' ((hR p').2 hp') fun i b hb => hL i hb]
    rfl

/-- **Claim** (O&R, §10.4, p. 189; Muller and Satterthwaite). If `|C| ≥ 3` and `P` is the set of
all preference profiles, no monotonic choice function has no veto power (for any finite
nonempty set of players). Proof: such a function is monotonic in MWG's sense (`claim_10_4_l`)
and, by no veto power and monotonicity, weakly Paretian, so MWG Proposition 21.E.1 gives a
dictator `h`; at a profile where `h` ranks `y` strictly first and everybody else ranks `x ≠ y`
first, no veto power forces `x` while the dictator forces `y`. -/
theorem claim_10_4_k [Finite ι] [Nonempty ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hf : IsChoiceFunction (allProfiles ι C) f)
    (hM : IsMonotonic (allProfiles ι C) f) : ¬HasNoVetoPower (allProfiles ι C) f := by
  classical
  intro hV
  obtain ⟨x0, y0, z0, hxy0, hxz0, hyz0⟩ := hC
  let φ : PrefProfile ι C → C := fun p => if h : ∃ c, f p = {c} then h.choose else x0
  have hφ : ∀ p ∈ allProfiles ι C, f p = {φ p} := by
    intro p hp
    have h := hf p hp
    simp only [φ, h, ↓reduceDIte]
    exact h.choose_spec
  have hR : ∀ p, p ∈ MWG.SocialChoice.RationalProfiles ι C → p ∈ allProfiles ι C :=
    fun p h i => isPreference_iff_rational.mpr (h i)
  have hMW := (claim_10_4_l f φ hφ).1 hM
  -- a profile where every player has `x` as a favourite gives `φ = x`
  have hTop : ∀ q ∈ allProfiles ι C, ∀ x, (∀ i y, q i x y) → φ q = x := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    intro q hq x hx
    have := hV q hq x j fun i _ => hx i
    rw [hφ q hq, Set.mem_singleton_iff] at this
    exact this.symm
  have hW : MWG.SocialChoice.WeaklyParetian (MWG.SocialChoice.RationalProfiles ι C) φ := by
    intro p hp x y hxy hy
    let q : PrefProfile ι C := fun _ => MWG.SocialChoice.natPref fun z =>
      if z = x then 2 else if z = y then 1 else 0
    have hq : q ∈ allProfiles ι C :=
      fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hne : x ≠ y := fun e => (hxy i0).2 (e ▸ (hxy i0).1)
    have h1 : φ q = x := hTop q hq x fun i z => by
      simp only [q, MWG.SocialChoice.natPref]
      split_ifs <;> omega
    have h2 : φ q = φ p := hMW p hp q (fun i => isPreference_iff_rational.mp (hq i)) ?_
    · exact hne (h1.symm.trans (h2.trans hy.symm))
    · intro i z hz
      rw [← hy] at hz ⊢
      have hzx : z ≠ x := fun e => (hxy i).2 (e ▸ hz)
      simp only [q, MWG.SocialChoice.natPref, hne.symm, hzx, ↓reduceIte]
      split_ifs <;> omega
  obtain ⟨h, hh⟩ := MWG.SocialChoice.proposition_21_E_1 ⟨x0, y0, z0, hxy0, hxz0, hyz0⟩
    (Or.inl rfl) hW hMW
  let q : PrefProfile ι C := fun i => MWG.SocialChoice.natPref fun z =>
    if i = h then (if z = y0 then 1 else 0) else (if z = x0 then 1 else 0)
  have hq : q ∈ allProfiles ι C :=
    fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
  have hx : x0 ∈ f q := hV q hq x0 h fun i hi z => by
    simp only [q, MWG.SocialChoice.natPref, hi, ↓reduceIte]
    split_ifs <;> omega
  rw [hφ q hq, Set.mem_singleton_iff] at hx
  have hd := hh q (fun i => isPreference_iff_rational.mp (hq i)) y0
  rw [← hx] at hd
  simp only [q, MWG.SocialChoice.natPref, ↓reduceIte, hxy0] at hd
  omega

/-- **Claim** (O&R, §10.4, p. 189), non-vacuity: monotonic choice functions on all profiles
exist (a constant rule `≿ ↦ {c₀}`), it agrees with MWG monotonicity (`claim_10_4_l`), and, as
`claim_10_4_k` says, with three outcomes it has veto power. -/
theorem claim_10_4_k_instance [Finite ι] [Nonempty ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (c₀ : C) :
    IsChoiceFunction (allProfiles ι C) (fun _ => {c₀}) ∧
      IsMonotonic (allProfiles ι C) (fun _ => {c₀}) ∧
      MWG.SocialChoice.Monotonic (MWG.SocialChoice.RationalProfiles ι C) (fun _ => c₀) ∧
      ¬HasNoVetoPower (allProfiles ι C) (fun _ => {c₀}) := by
  have hf : IsChoiceFunction (allProfiles ι C) (fun _ => {c₀}) := fun _ _ => ⟨c₀, rfl⟩
  have hM : IsMonotonic (allProfiles ι C) (fun _ => {c₀}) :=
    fun _ _ _ _ _ hc hc' => absurd hc hc'
  exact ⟨hf, hM, (claim_10_4_l _ (fun _ => c₀) fun _ _ => rfl).1 hM, claim_10_4_k hC _ hf hM⟩

end OR.Implementation
