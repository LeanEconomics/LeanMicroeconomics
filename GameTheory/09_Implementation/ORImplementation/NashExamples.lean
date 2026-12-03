/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.NashImplementation

/-!
# Nash implementation: examples

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.4 "Nash Implementation",
end of §10.4, pp. 189-191: Example 189.1, Example 190.1, Exercise 191.1 and the claims
`claim_10_4_m`, `claim_10_4_n`, `claim_10_4_o`.

* **Example 189.1** (an object to be assigned to one of the players; outcome `k` = "player `k`
  gets the object"). (i) The Yes/No game form (`yesNoForm`: the lowest index saying Yes gets
  it, else the last player). If player `i` prefers to have the object (`WantsObject`) and every
  other player strictly prefers not to have it (`ShunsObject`), the only Nash equilibrium
  outcome is that `i` gets it (`example_189_1`), so the form Nash-implements the rule
  (`example_189_1_implements`, instance `yesNoProfile_mem`). The book assumes only that `i` is
  the single player who prefers to have it; that is not enough
  (`example_189_1_printed_false`: an indifferent player `0` saying Yes gets the object in an
  equilibrium). (ii) With two privileged players the Yes/No game has no equilibrium giving the
  object to player `2` (`claim_10_4_m`), so it does not implement the rule
  (`claim_10_4_m_not_implements`). The name-and-number game form (`nameNumberForm`, `|N| ≥ 3`;
  a fixed choice among ties for the largest number) Nash-implements it (`example_189_1_ii`):
  every profile in which all players name the same privileged player is an equilibrium
  (`example_189_1_ii_equilibrium`) and every equilibrium gives the object to a privileged player
  (`example_189_1_ii_outcome`). The book's "any other action profile is not an equilibrium" is
  false (`example_189_1_ii_printed_false`: three players, `0` and `2` name `0`, `1` names `2`).
* **Example 190.1** (Solomon's predicament with fines). Outcomes `(x, m₁, m₂)`
  (`FineOutcome`), payoffs `finePay`, profiles `fineProfile` (`P = {≿, ≿'}`, not a product
  set), the game form of Figure 190.1 (`fineForm`). The unique Nash equilibria are (Mine, Hers)
  under `≿` and (His, Mine) under `≿'` (`example_190_1_nash`), the rule is monotonic
  (`example_190_1_monotonic`, with the witnesses `claim_10_4_n`) and Nash-implemented
  (`example_190_1`), for every `ε > 0`: the book's "`ε` small enough" is unnecessary.
  Proposition 187.2 does not apply only because `|N| = 2` (`claim_10_4_o`: the rule has no veto
  power, vacuously).
* **Exercise 191.1** (`exercise_191_1`): a monotonic choice function on a two-profile set that
  no strategic game form (any action sets, any universe) Nash-implements; the proof uses the
  strict-worst outcomes of the two players.

Departures: in Example 189.1 the players' preferences over the other players' receipt of the
object are left open by the book; the hypotheses `WantsObject` and `ShunsObject` fix only the
comparisons used. Players `1, …, n` are `0, …, n` (`Fin (n + 1)`) in (i), and an arbitrary
finite set with `|N| ≥ 3` in (ii) (the book's `n − 1` consensus is ambiguous for `n = 2`).
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

/-! ### Example 189.1: assigning an object -/

/-- Player `j` prefers to have the object than not to have it: the outcome `j` ("the object
goes to `j`") is strictly better for `j` than every outcome `k ≠ j` (O&R, Example 189.1). -/
def WantsObject {ι : Type u} (p : PrefProfile ι ι) (j : ι) : Prop :=
  ∀ k, k ≠ j → Strict (p j) j k

/-- Player `j` strictly prefers not to have the object: every outcome `k ≠ j` is strictly better
for `j` than `j` itself. -/
def ShunsObject {ι : Type u} (p : PrefProfile ι ι) (j : ι) : Prop :=
  ∀ k, k ≠ j → Strict (p j) k j

/-- The outcome of the Yes/No game form of Example 189.1 (players `0, …, n`; `true` = Yes): the
object goes to the player with the lowest index who announces Yes, and to the last player if
nobody does. -/
def yesNoOutcome {n : ℕ} (a : Fin (n + 1) → Bool) : Fin (n + 1) :=
  if h : (Finset.univ.filter fun j => a j = true).Nonempty then
    (Finset.univ.filter fun j => a j = true).min' h
  else Fin.last n

/-- The Yes/No game form of Example 189.1 (O&R, p. 189). -/
def yesNoForm (n : ℕ) : StrategicGameForm (fun _ : Fin (n + 1) => Bool) (Fin (n + 1)) :=
  ⟨yesNoOutcome⟩

/-- The outcome function of the Yes/No game form. -/
theorem yesNoForm_outcome (n : ℕ) : (yesNoForm n).outcome = yesNoOutcome := rfl

/-- If `k` says Yes and every player below `k` says No, the object goes to `k`. -/
theorem yesNoOutcome_eq {n : ℕ} (a : Fin (n + 1) → Bool) (k : Fin (n + 1)) (hk : a k = true)
    (hlt : ∀ j, j < k → a j = false) : yesNoOutcome a = k := by
  have hne : (Finset.univ.filter fun j => a j = true).Nonempty := ⟨k, by simp [hk]⟩
  simp only [yesNoOutcome, hne, ↓reduceDIte]
  apply le_antisymm (Finset.min'_le _ _ (by simp [hk]))
  by_contra hlt'
  have hm := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [hlt _ (lt_of_not_ge hlt')] at hm
  exact Bool.false_ne_true hm

/-- If everybody says No, the object goes to the last player. -/
theorem yesNoOutcome_all_false {n : ℕ} (a : Fin (n + 1) → Bool) (h : ∀ j, a j = false) :
    yesNoOutcome a = Fin.last n := by
  have hne : ¬(Finset.univ.filter fun j => a j = true).Nonempty := by
    rintro ⟨j, hj⟩
    simp [h j] at hj
  simp only [yesNoOutcome, hne, ↓reduceDIte]

/-- Every player below the recipient says No, and the recipient says Yes or is the last
player. -/
theorem yesNoOutcome_spec {n : ℕ} (a : Fin (n + 1) → Bool) :
    (∀ j, j < yesNoOutcome a → a j = false) ∧
      (a (yesNoOutcome a) = true ∨ yesNoOutcome a = Fin.last n) := by
  by_cases hne : (Finset.univ.filter fun j => a j = true).Nonempty
  · have hm := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    simp only [yesNoOutcome, hne, ↓reduceDIte]
    refine ⟨fun j hj => ?_, Or.inl hm⟩
    by_contra hj'
    have hjm : j ∈ Finset.univ.filter fun j => a j = true := by
      simpa using hj'
    exact absurd (Finset.min'_le _ _ hjm) (not_le.2 hj)
  · have hall : ∀ j, a j = false := by
      intro j
      by_contra hj
      exact hne ⟨j, by simpa using hj⟩
    exact ⟨fun j _ => hall j, Or.inr (yesNoOutcome_all_false a hall)⟩

/-- If `k` says Yes, the recipient has index at most `k`. -/
theorem yesNoOutcome_le {n : ℕ} (a : Fin (n + 1) → Bool) (k : Fin (n + 1)) (hk : a k = true) :
    yesNoOutcome a ≤ k := by
  by_contra h
  rw [(yesNoOutcome_spec a).1 k (lt_of_not_ge h)] at hk
  exact Bool.false_ne_true hk

/-- **Example 189.1 (i)** (O&R, p. 189), corrected. In the Yes/No game form, if player `i`
prefers to have the object than not and every other player strictly prefers not to have it,
the only Nash equilibrium outcome is that `i` gets the object. (The book assumes only that `i`
is the single player who prefers to have the object; that is not enough:
`example_189_1_printed_false`.) -/
theorem example_189_1 {n : ℕ} (p : PrefProfile (Fin (n + 1)) (Fin (n + 1)))
    (hp : IsPrefProfile p) (i : Fin (n + 1)) (hi : WantsObject p i)
    (hs : ∀ j, j ≠ i → ShunsObject p j) :
    (yesNoForm n).outcome '' nashSet (yesNoForm n) p = {i} := by
  ext o
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_nashSet_iff_update] at ha
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- the recipient is below `i`: he says Yes and prefers to say No
      set k := yesNoOutcome a with hk
      have hkl : k ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i))
      have hak : a k = true := ((yesNoOutcome_spec a).2.resolve_right hkl)
      have hdev := ha k false
      set k' := yesNoOutcome (update a k false) with hk'
      have hkk : k' ≠ k := by
        intro he
        rcases (yesNoOutcome_spec (update a k false)).2 with h | h
        · rw [← hk', he, update_self] at h
          exact Bool.false_ne_true h
        · rw [← hk', he] at h
          exact hkl h
      exact (hs k hne k' hkk).2 hdev
    · -- the recipient is above `i`: `i` says No and prefers to say Yes
      have hai : a i = false := (yesNoOutcome_spec a).1 i hlt
      have hdev := ha i true
      have e : yesNoOutcome (update a i true) = i := by
        refine yesNoOutcome_eq _ _ (update_self _ _ _) fun j hj => ?_
        rw [update_of_ne (ne_of_lt hj)]
        exact (yesNoOutcome_spec a).1 j (lt_trans hj hlt)
      change p i (yesNoOutcome a) (yesNoOutcome (update a i true)) at hdev
      rw [e] at hdev
      exact (hi _ (Ne.symm (ne_of_lt hlt))).2 hdev
  · intro ho
    rw [ho]
    refine ⟨fun j => decide (j = i), ?_, ?_⟩
    · rw [mem_nashSet_iff_update]
      intro j x
      have e0 : yesNoOutcome (fun j => decide (j = i)) = i :=
        yesNoOutcome_eq _ _ (by simp) fun j hj => by simp [ne_of_lt hj]
      change p j (yesNoOutcome _) (yesNoOutcome _)
      rw [e0]
      set o := yesNoOutcome (update (fun j => decide (j = i)) j x) with ho
      by_cases hoi : o = i
      · rw [hoi]
        exact (hp j).refl i
      by_cases hji : j = i
      · subst hji
        exact (hi o hoi).1
      · -- the deviation of `j ≠ i` can only give the object to `j`
        have hle : o ≤ i := yesNoOutcome_le _ _ (by simp [update_of_ne (Ne.symm hji)])
        have hol : o < i := lt_of_le_of_ne hle hoi
        have hoj : o = j := by
          rcases (yesNoOutcome_spec (update (fun j => decide (j = i)) j x)).2 with h | h
          · by_contra hoj
            rw [← ho, update_of_ne hoj] at h
            simp only [decide_eq_true_eq] at h
            exact hoi h
          · rw [← ho] at h
            exact absurd (h ▸ Fin.le_last i) (not_le.2 hol)
        rw [hoj]
        exact (hs j hji i (Ne.symm hji)).1
    · exact yesNoOutcome_eq _ _ (by simp) fun j hj => by simp [ne_of_lt hj]

/-- The profile of `example_189_1_printed_false` (two players, outcome `k` = the object goes to
`k`): player `0` is indifferent between all outcomes, player `1` prefers to have the object. -/
def yesNoIndiff : PrefProfile (Fin 2) (Fin 2) := rankProfile ![![0, 0], ![0, 1]]

/-- **Example 189.1 (i)** (O&R, p. 189), as printed, is false. "If player `i` is the one who
prefers to have the object than not to have it then the only equilibrium outcome is that `i`
gets the object": with two players, player `1` the only one who prefers to have the object and
player `0` indifferent between all outcomes, the profile (Yes, No) is a Nash equilibrium of the
Yes/No game in which player `0` gets the object. -/
theorem example_189_1_printed_false :
    IsPrefProfile yesNoIndiff ∧ WantsObject yesNoIndiff 1 ∧
      (∀ j, WantsObject yesNoIndiff j → j = 1) ∧
      (yesNoForm 1).outcome '' nashSet (yesNoForm 1) yesNoIndiff ≠ {1} := by
  refine ⟨rankProfile_isPrefProfile _, ?_, ?_, ?_⟩
  · simp only [WantsObject, yesNoIndiff, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · simp only [WantsObject, yesNoIndiff, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · intro h
    have e0 : yesNoOutcome ![true, false] = 0 :=
      yesNoOutcome_eq _ _ rfl fun j hj => absurd hj (Fin.not_lt_zero j)
    have h0 : (0 : Fin 2) ∈ (yesNoForm 1).outcome '' nashSet (yesNoForm 1) yesNoIndiff := by
      refine ⟨![true, false], ?_, e0⟩
      rw [mem_nashSet_iff_update, yesNoForm_outcome]
      intro j x
      fin_cases j
      · have hind : ∀ y z : Fin 2, yesNoIndiff 0 z y := by
          simp only [yesNoIndiff, rankProfile, MWG.SocialChoice.natPref]
          decide
        exact hind _ _
      · have e1 : yesNoOutcome (update ![true, false] (1 : Fin 2) x) = 0 :=
          yesNoOutcome_eq _ _ rfl fun j hj => absurd hj (Fin.not_lt_zero j)
        simp only [Fin.mk_one, Fin.isValue]
        rw [e0, e1]
        exact (rankProfile_isPrefProfile _ 1).refl 0
    rw [h] at h0
    exact absurd h0 (by decide)

/-- The set of profiles of Example 189.1 (i), corrected: one player prefers to have the object
and every other player strictly prefers not to have it. -/
def yesNoP (n : ℕ) : Set (PrefProfile (Fin (n + 1)) (Fin (n + 1))) :=
  {p | IsPrefProfile p ∧ ∃ i, WantsObject p i ∧ ∀ j, j ≠ i → ShunsObject p j}

/-- The choice rule of Example 189.1: the object goes to a player who prefers to have it. -/
def wantsRule {ι : Type u} : ChoiceRule ι ι := fun p => {i | WantsObject p i}

/-- If `i` prefers to have the object and everybody else prefers not to, the rule gives the
object to `i`. -/
theorem wantsRule_eq {ι : Type u} {p : PrefProfile ι ι} {i : ι} (hi : WantsObject p i)
    (hs : ∀ j, j ≠ i → ShunsObject p j) : wantsRule p = {i} := by
  ext j
  simp only [wantsRule, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hj
    by_contra hji
    exact (hs j hji i (Ne.symm hji)).2 (hj i (Ne.symm hji)).1
  · rintro rfl
    exact hi

/-- **Example 189.1 (i)** (O&R, p. 189), corrected: the Yes/No game form Nash-implements the
rule assigning the object to the player who prefers to have it, on the profiles in which every
other player strictly prefers not to have it. -/
theorem example_189_1_implements (n : ℕ) :
    SImplements nash (yesNoP n) (yesNoForm n) wantsRule := by
  rintro p ⟨hp, i, hi, hs⟩
  rw [wantsRule_eq hi hs]
  exact example_189_1 p hp i hi hs

/-- A profile of `yesNoP`: player `i` prefers to have the object, every other player prefers
that someone else has it, and is indifferent about who. -/
def yesNoProfile {n : ℕ} (i : Fin (n + 1)) : PrefProfile (Fin (n + 1)) (Fin (n + 1)) :=
  rankProfile fun j x => if j = i then (if x = i then 1 else 0) else (if x = j then 0 else 1)

/-- The hypotheses of `example_189_1` have an instance for every `n` and every `i`. -/
theorem yesNoProfile_mem {n : ℕ} (i : Fin (n + 1)) : yesNoProfile i ∈ yesNoP n := by
  refine ⟨rankProfile_isPrefProfile _, i, fun k hk => ?_, fun j hj k hk => ?_⟩
  · simp [yesNoProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [yesNoProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hj, hk]

/-- **Claim** (O&R, §10.4, p. 189, Example 189.1 (ii)). If players `1` and `2` (here `0` and
`1`) both prefer to have the object, the Yes/No game has no Nash equilibrium in which player `2`
gets it: player `1` says No there and would rather say Yes. (Only `0`'s preference is used.) -/
theorem claim_10_4_m {n : ℕ} (p : PrefProfile (Fin (n + 2)) (Fin (n + 2)))
    (h0 : WantsObject p 0) :
    ¬∃ a ∈ nashSet (yesNoForm (n + 1)) p, (yesNoForm (n + 1)).outcome a = 1 := by
  rintro ⟨a, ha, h1⟩
  change yesNoOutcome a = 1 at h1
  have hdev := (mem_nashSet_iff_update _ _ _).1 ha 0 true
  change p 0 (yesNoOutcome a) (yesNoOutcome (update a 0 true)) at hdev
  rw [h1, yesNoOutcome_eq _ 0 (update_self _ _ _)
    fun j hj => absurd hj (Fin.not_lt_zero j)] at hdev
  exact (h0 1 Fin.zero_lt_one.ne').2 hdev

/-- Every player except possibly `k` names `i` (the first component of an action `(name,
number)`). -/
def NamedByAllBut {ι : Type u} (a : ι → ι × ℕ) (i k : ι) : Prop :=
  ∀ l, l ≠ k → (a l).1 = i

open Classical in
/-- The outcome of the name-and-number game form of Example 189.1 (ii) (O&R, pp. 189-190).
If `|N| − 1` players name the same player `i`, the object goes to the player `i` names (to `i`
unless `i` is the odd player out and names `j ≠ i`, in which case `j` gets it); otherwise it
goes to a player who names the largest number (a fixed choice among ties). -/
noncomputable def nameNumberOutcome {ι : Type u} [Fintype ι] [Nonempty ι] (a : ι → ι × ℕ) : ι :=
  if h : ∃ i k, NamedByAllBut a i k then (a h.choose).1
  else (Finset.univ.exists_max_image (fun k => (a k).2) Finset.univ_nonempty).choose

/-- The name-and-number game form of Example 189.1 (ii): every player announces a player and a
number. -/
noncomputable def nameNumberForm (ι : Type u) [Fintype ι] [Nonempty ι] :
    StrategicGameForm (fun _ : ι => ι × ℕ) ι :=
  ⟨nameNumberOutcome⟩

/-- The outcome function of the name-and-number game form. -/
theorem nameNumberForm_outcome (ι : Type u) [Fintype ι] [Nonempty ι] :
    (nameNumberForm ι).outcome = nameNumberOutcome := rfl

/-- With `|N| ≥ 3` two groups of `|N| − 1` players overlap, so the commonly named player is
unique. -/
theorem namedByAllBut_unique {ι : Type u} [Fintype ι] (h3 : 3 ≤ Fintype.card ι)
    {a : ι → ι × ℕ} {i i' k k' : ι} (h : NamedByAllBut a i k) (h' : NamedByAllBut a i' k') :
    i = i' := by
  obtain ⟨l, hlk, hlk'⟩ := MWG.MechanismDesign.nash_exists_third h3 k k'
  exact (h l hlk).symm.trans (h' l hlk')

/-- If all players except possibly `k` name `i`, the object goes to the player named by `i`. -/
theorem nameNumberOutcome_consensus {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {a : ι → ι × ℕ} {i k : ι} (hik : NamedByAllBut a i k) :
    nameNumberOutcome a = (a i).1 := by
  have hex : ∃ i k, NamedByAllBut a i k := ⟨i, k, hik⟩
  unfold nameNumberOutcome
  rw [dite_eq_left hex]
  obtain ⟨k0, hk0⟩ := hex.choose_spec
  rw [namedByAllBut_unique h3 hk0 hik]

/-- Without such a group, a player whose number is strictly the largest gets the object. -/
theorem nameNumberOutcome_number {ι : Type u} [Fintype ι] [Nonempty ι] {a : ι → ι × ℕ}
    (hno : ¬∃ i k, NamedByAllBut a i k) {j : ι} (hj : ∀ l, l ≠ j → (a l).2 < (a j).2) :
    nameNumberOutcome a = j := by
  unfold nameNumberOutcome
  rw [dite_eq_right hno]
  obtain ⟨-, hmax⟩ :=
    (Finset.univ.exists_max_image (fun k => (a k).2) Finset.univ_nonempty).choose_spec
  by_contra hne
  have h1 := hj _ hne
  have h2 := hmax j (Finset.mem_univ j)
  omega

/-- **Example 189.1 (ii)** (O&R, p. 190), first claim: with `|N| ≥ 3`, any action profile in
which all players name the same player `q` who prefers to have the object is a Nash equilibrium
of the name-and-number game, and `q` gets the object. -/
theorem example_189_1_ii_equilibrium {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) (p : PrefProfile ι ι) (hp : IsPrefProfile p) {q : ι}
    (hq : WantsObject p q) (a : ι → ι × ℕ) (ha : ∀ l, (a l).1 = q) :
    a ∈ nashSet (nameNumberForm ι) p ∧ (nameNumberForm ι).outcome a = q := by
  classical
  have hout : nameNumberOutcome a = q :=
    (nameNumberOutcome_consensus h3 (i := q) (k := q) fun l _ => ha l).trans (ha q)
  refine ⟨?_, hout⟩
  rw [mem_nashSet_iff_update, nameNumberForm_outcome]
  intro j x
  rw [hout, nameNumberOutcome_consensus h3 (i := q) (k := j)
    (fun l hl => by rw [update_of_ne hl]; exact ha l)]
  by_cases hjq : j = q
  · subst hjq
    rw [update_self]
    by_cases hx : x.1 = j
    · rw [hx]
      exact (hp j).refl j
    · exact (hq x.1 hx).1
  · rw [update_of_ne (Ne.symm hjq), ha q]
    exact (hp j).refl q

/-- In a Nash equilibrium of the name-and-number game in which a player `q` who prefers to have
the object does not get it, all players other than `q` name the same player `i ≠ q`: otherwise
`q` could get the object by naming himself with a number larger than everybody else's. -/
theorem nameNumber_grab {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {p : PrefProfile ι ι} {q : ι} (hq : WantsObject p q)
    {a : ι → ι × ℕ} (ha : a ∈ nashSet (nameNumberForm ι) p) (hne : nameNumberOutcome a ≠ q) :
    ∃ i, i ≠ q ∧ NamedByAllBut a i q := by
  classical
  rw [mem_nashSet_iff_update, nameNumberForm_outcome] at ha
  have hdev := ha q (q, ∑ l, (a l).2 + 1)
  have key : nameNumberOutcome (update a q (q, ∑ l, (a l).2 + 1)) ≠ q := by
    intro h
    rw [h] at hdev
    exact (hq _ hne).2 hdev
  by_cases hc : ∃ i k, NamedByAllBut (update a q (q, ∑ l, (a l).2 + 1)) i k
  · obtain ⟨i, k, hik⟩ := hc
    have ho := nameNumberOutcome_consensus h3 hik
    by_cases hiq : i = q
    · subst hiq
      rw [update_self] at ho
      exact absurd ho key
    · have hkq : k = q := by
        by_contra hkq
        have := hik q (Ne.symm hkq)
        rw [update_self] at this
        exact hiq this.symm
      subst hkq
      refine ⟨i, hiq, fun l hl => ?_⟩
      have := hik l hl
      rwa [update_of_ne hl] at this
  · refine absurd (nameNumberOutcome_number hc fun l hl => ?_) key
    rw [update_of_ne hl, update_self]
    have := Finset.single_le_sum (f := fun l => (a l).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    exact Nat.lt_succ_of_le this

/-- **Example 189.1 (ii)** (O&R, p. 190), the surviving part of the second claim: with
`|N| ≥ 3`, if `q₁ ≠ q₂` prefer to have the object and every other player strictly prefers not to
have it, in every Nash equilibrium of the name-and-number game `q₁` or `q₂` gets the object. -/
theorem example_189_1_ii_outcome {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {p : PrefProfile ι ι} {q₁ q₂ : ι} (hq : q₁ ≠ q₂)
    (h1 : WantsObject p q₁) (h2 : WantsObject p q₂)
    (hs : ∀ k, k ≠ q₁ → k ≠ q₂ → ShunsObject p k) {a : ι → ι × ℕ}
    (ha : a ∈ nashSet (nameNumberForm ι) p) :
    (nameNumberForm ι).outcome a = q₁ ∨ (nameNumberForm ι).outcome a = q₂ := by
  classical
  rw [nameNumberForm_outcome]
  by_contra hno
  obtain ⟨hn1, hn2⟩ := not_or.1 hno
  obtain ⟨i, hi1, hA⟩ := nameNumber_grab h3 h1 ha hn1
  obtain ⟨i', hi2, hB⟩ := nameNumber_grab h3 h2 ha hn2
  obtain rfl := namedByAllBut_unique h3 hA hB
  have hall : ∀ l, (a l).1 = i := by
    intro l
    by_cases hl : l = q₁
    · exact hB l (by rw [hl]; exact hq)
    · exact hA l hl
  have hout : nameNumberOutcome a = i :=
    (nameNumberOutcome_consensus h3 (i := i) (k := i) fun l _ => hall l).trans (hall i)
  rw [mem_nashSet_iff_update, nameNumberForm_outcome] at ha
  have hdev := ha i (q₁, 0)
  rw [hout, nameNumberOutcome_consensus h3 (i := i) (k := i)
    (fun l hl => by rw [update_of_ne hl]; exact hall l), update_self] at hdev
  exact (hs i hi1 hi2 q₁ (Ne.symm hi1)).2 hdev

/-- The set of profiles of Example 189.1 (ii): two players prefer to have the object and every
other player strictly prefers not to have it. -/
def privP (ι : Type u) : Set (PrefProfile ι ι) :=
  {p | IsPrefProfile p ∧ ∃ q₁ q₂, q₁ ≠ q₂ ∧ WantsObject p q₁ ∧ WantsObject p q₂ ∧
    ∀ k, k ≠ q₁ → k ≠ q₂ → ShunsObject p k}

/-- **Example 189.1 (ii)** (O&R, p. 190). With `|N| ≥ 3`, the name-and-number game form
Nash-implements the rule assigning the object to one of the two players who prefer to have it:
the Nash equilibrium outcomes are exactly "`q₁` gets it" and "`q₂` gets it". -/
theorem example_189_1_ii {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) : SImplements nash (privP ι) (nameNumberForm ι) wantsRule := by
  classical
  rintro p ⟨hp, q₁, q₂, hq, h1, h2, hs⟩
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases example_189_1_ii_outcome h3 hq h1 h2 hs ha with h | h
    · rw [h]
      exact h1
    · rw [h]
      exact h2
  · intro hc
    obtain ⟨hn, ho⟩ := example_189_1_ii_equilibrium h3 p hp hc (fun _ => (c, 0)) fun _ => rfl
    exact ⟨_, hn, ho⟩

/-- The profile of `example_189_1_ii_printed_false`: players `0` and `1` prefer to have the
object, player `2` prefers not to have it and is indifferent about who gets it. -/
def privEx : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]

/-- The action profile of `example_189_1_ii_printed_false`: players `0` and `2` name `0`,
player `1` names `2`. -/
def privExAction : Fin 3 → Fin 3 × ℕ := ![(0, 0), (2, 0), (0, 0)]

/-- `privEx` is a profile of Example 189.1 (ii), with privileged players `0` and `1`. -/
theorem privEx_mem : privEx ∈ privP (Fin 3) := by
  refine ⟨rankProfile_isPrefProfile _, 0, 1, by decide, ?_, ?_, ?_⟩ <;>
  · simp only [WantsObject, ShunsObject, privEx, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide

/-- **Example 189.1 (ii)** (O&R, p. 190), as printed, is false: "Any other action profile is
not an equilibrium". With three players, privileged players `0` and `1`, and player `2`
preferring not to have the object (indifferent about who gets it), the profile in which `0` and
`2` name `0` and `1` names `2` is a Nash equilibrium of the name-and-number game (`0` gets the
object; `1` cannot break the consensus of `0` and `2`), although not all players name the same
privileged player. -/
theorem example_189_1_ii_printed_false :
    ¬∀ p ∈ privP (Fin 3), ∀ a ∈ nashSet (nameNumberForm (Fin 3)) p,
      ∃ q, WantsObject p q ∧ ∀ l, (a l).1 = q := by
  have h3 : 3 ≤ Fintype.card (Fin 3) := by simp
  have hout : nameNumberOutcome privExAction = 0 :=
    nameNumberOutcome_consensus h3 (i := 0) (k := 1)
      (by unfold NamedByAllBut privExAction; decide)
  have hNE : privExAction ∈ nashSet (nameNumberForm (Fin 3)) privEx := by
    rw [mem_nashSet_iff_update, nameNumberForm_outcome, hout]
    have htop : ∀ j : Fin 3, j ≠ 1 → ∀ y, privEx j 0 y := by
      simp only [privEx, rankProfile, MWG.SocialChoice.natPref]
      decide
    intro j x
    by_cases hj : j = 1
    · subst hj
      rw [nameNumberOutcome_consensus h3 (i := 0) (k := 1)
        (fun l hl => by rw [update_of_ne hl]; revert l; decide)]
      exact (rankProfile_isPrefProfile _ 1).refl 0
    · exact htop j hj _
  intro h
  obtain ⟨q, -, hq⟩ := h privEx privEx_mem privExAction hNE
  have e0 := hq 0
  have e1 := hq 1
  rw [← e0] at e1
  exact absurd e1 (by decide)

/-- A profile of `privP`: `q₁` and `q₂` prefer to have the object, every other player prefers
that someone else has it, and is indifferent about who. -/
def privProfile {ι : Type u} [DecidableEq ι] (q₁ q₂ : ι) : PrefProfile ι ι :=
  rankProfile fun j x =>
    if j = q₁ ∨ j = q₂ then (if x = j then 1 else 0) else (if x = j then 0 else 1)

/-- `privProfile q₁ q₂` belongs to `privP` when `q₁ ≠ q₂`. -/
theorem privProfile_mem {ι : Type u} [DecidableEq ι] {q₁ q₂ : ι} (hq : q₁ ≠ q₂) :
    privProfile q₁ q₂ ∈ privP ι := by
  refine ⟨rankProfile_isPrefProfile _, q₁, q₂, hq, fun k hk => ?_, fun k hk => ?_,
    fun j hj1 hj2 k hk => ?_⟩
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hj1, hj2, hk]

/-- **Claim** (O&R, §10.4, p. 189, Example 189.1 (ii)): "the game form just described does not
work". On the profiles of Example 189.1 (ii) (here with at least two players) the Yes/No game
form does not Nash-implement the rule: at a profile in which `0` and `1` are the privileged
players, giving the object to `1` is chosen but is not an equilibrium outcome
(`claim_10_4_m`). -/
theorem claim_10_4_m_not_implements (n : ℕ) :
    ¬SImplements nash (privP (Fin (n + 2))) (yesNoForm (n + 1)) wantsRule := by
  intro h
  have hmem := privProfile_mem (ι := Fin (n + 2)) (q₁ := 0) (q₂ := 1) Fin.zero_lt_one.ne
  obtain ⟨-, q₁, q₂, -, -, -, -⟩ := hmem
  have h1 : (1 : Fin (n + 2)) ∈ wantsRule (privProfile (0 : Fin (n + 2)) 1) := by
    intro k hk
    simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  rw [← h _ (privProfile_mem Fin.zero_lt_one.ne)] at h1
  obtain ⟨a, ha, h1⟩ := h1
  refine claim_10_4_m _ (fun k hk => ?_) ⟨a, ha, h1⟩
  simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]

/-! ### Example 190.1: Solomon's predicament with fines -/

/-- Outcomes `(x, m₁, m₂)` of Example 190.1: `x = 0` (nobody gets the object) or `x ∈ {1, 2}`
(player `x` gets it), and fines `m₁`, `m₂`. -/
abbrev FineOutcome : Type := Fin 3 × ℝ × ℝ

/-- Payoffs of Example 190.1 (O&R, p. 190); O&R's players `1`, `2` are `0`, `1` here, and
player `i` receives the object at `x = i + 1`. If `owner` is the legitimate owner, player `i`'s
payoff is `v_H − mᵢ` if he is the owner and gets the object, `v_L − mᵢ` if he is not the owner
and gets it, and `−mᵢ` if he does not get it. -/
def finePay (vH vL : ℝ) (i : Fin 2) (c : FineOutcome) (owner : Fin 2) : ℝ :=
  (if c.1 = i.succ then (if i = owner then vH else vL) else 0) - (if i = 0 then c.2.1 else c.2.2)

/-- The preference profile of Example 190.1 in which `owner` is the legitimate owner (`≿` for
`owner = 0`, `≿'` for `owner = 1`), represented by `finePay`. -/
def fineProfile (vH vL : ℝ) (owner : Fin 2) : PrefProfile (Fin 2) FineOutcome :=
  typeProfile (Θ := fun _ => Fin 2) (fun i c o => finePay vH vL i c o) fun _ => owner

/-- Figure 190.1 (O&R, p. 190): rows are player `1`'s actions Mine, His, Mine+ (`0`, `1`, `2`),
columns player `2`'s actions Mine, Hers, Mine+. -/
def fineTable (ε M : ℝ) : Fin 3 → Fin 3 → FineOutcome :=
  ![![(0, ε, ε), (1, 0, 0), (2, ε, M)],
    ![(2, 0, 0), (0, ε, ε), (0, 0, 0)],
    ![(1, M, ε), (0, 0, 0), (0, 2 * ε, 2 * ε)]]

/-- The game form of Figure 190.1 with `M = (v_H + v_L)/2`. -/
noncomputable def fineForm (vH vL ε : ℝ) : StrategicGameForm (fun _ : Fin 2 => Fin 3) FineOutcome :=
  ⟨fun a => fineTable ε ((vH + vL) / 2) (a 0) (a 1)⟩

/-- Nash equilibrium in a two-player game form: neither player gains by changing his action. -/
theorem mem_nashSet_fin_two {B : Fin 2 → Type w} {D : Type v} (G : StrategicGameForm B D)
    (p : PrefProfile (Fin 2) D) (a : Profile B) :
    a ∈ nashSet G p ↔ (∀ x, p 0 (G.outcome a) (G.outcome (update a 0 x))) ∧
      ∀ y, p 1 (G.outcome a) (G.outcome (update a 1 y)) := by
  rw [mem_nashSet_iff_update, Fin.forall_fin_two]

/-- The Nash equilibria of the game of Figure 190.1 at both profiles, for every `ε > 0`. -/
theorem fine_mem_nashSet_iff {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε)
    (o : Fin 2) (r s : Fin 3) :
    ![r, s] ∈ nashSet (fineForm vH vL ε) (fineProfile vH vL o) ↔
      (o = 0 ∧ r = 0 ∧ s = 1) ∨ (o = 1 ∧ r = 1 ∧ s = 0) := by
  rw [mem_nashSet_fin_two]
  constructor
  · rintro ⟨h1, h2⟩
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h2 0
    have b1 := h2 1
    have b2 := h2 2
    simp only [fineForm, fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay,
      update_self, Fin.isValue] at a0 a1 a2 b0 b1 b2
    fin_cases o <;> fin_cases r <;> fin_cases s <;>
      simp [fineTable] at a0 a1 a2 b0 b1 b2 ⊢ <;> linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> refine ⟨fun x => ?_, fun x => ?_⟩ <;>
      fin_cases x <;>
      simp [fineForm, fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay,
        fineTable] <;> linarith

/-- **Example 190.1** (O&R, p. 190), the equilibria: for every `ε > 0` (not only for `ε` small
enough), the game of Figure 190.1 has the unique Nash equilibrium (Mine, Hers) when player `1`
is the owner and the unique Nash equilibrium (His, Mine) when player `2` is. -/
theorem example_190_1_nash {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε) :
    nashSet (fineForm vH vL ε) (fineProfile vH vL 0) = {![0, 1]} ∧
      nashSet (fineForm vH vL ε) (fineProfile vH vL 1) = {![1, 0]} := by
  have hpair : ∀ r s r' s' : Fin 3, ![r, s] = ![r', s'] ↔ r = r' ∧ s = s' := by
    intro r s r' s'
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have hrs : ∀ a : Fin 2 → Fin 3, a = ![a 0, a 1] := by
    intro a
    ext i
    fin_cases i <;> rfl
  constructor
  · ext a
    rw [hrs a, Set.mem_singleton_iff, fine_mem_nashSet_iff hL hLH hε, hpair]
    simp
  · ext a
    rw [hrs a, Set.mem_singleton_iff, fine_mem_nashSet_iff hL hLH hε, hpair]
    simp

/-- **Claim** (O&R, §10.4, p. 190, Example 190.1). With `M = (v_H + v_L)/2`:
`(1, 0, 0) ≻₂ (2, 0, M)` and `(2, 0, M) ≻'₂ (1, 0, 0)`; and (the witness for the other
direction, left implicit by the book) `(1, M, 0) ≻₁ (2, 0, 0)` and `(2, 0, 0) ≻'₁ (1, M, 0)`. -/
theorem claim_10_4_n {vH vL : ℝ} (hLH : vL < vH) :
    Strict (fineProfile vH vL 0 1) (1, 0, 0) (2, 0, (vH + vL) / 2) ∧
      Strict (fineProfile vH vL 1 1) (2, 0, (vH + vL) / 2) (1, 0, 0) ∧
      Strict (fineProfile vH vL 0 0) (1, (vH + vL) / 2, 0) (2, 0, 0) ∧
      Strict (fineProfile vH vL 1 0) (2, 0, 0) (1, (vH + vL) / 2, 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay] <;> linarith

/-- The two profiles of Example 190.1 are distinct. -/
theorem fineProfile_ne {vH vL : ℝ} (hLH : vL < vH) :
    fineProfile vH vL 0 ≠ fineProfile vH vL 1 := by
  intro h
  obtain ⟨h1, h2, -, -⟩ := claim_10_4_n hLH
  rw [h] at h1
  exact h1.2 h2.1

/-- The set `P = {≿, ≿'}` of Example 190.1 (not a product set). -/
def fineP (vH vL : ℝ) : Set (PrefProfile (Fin 2) FineOutcome) :=
  {fineProfile vH vL 0, fineProfile vH vL 1}

/-- Solomon's choice function of Example 190.1: `f(≿) = (1, 0, 0)` and `f(≿') = (2, 0, 0)`. -/
def fineRule (vH vL : ℝ) : ChoiceRule (Fin 2) FineOutcome :=
  fun p => {c | (p = fineProfile vH vL 0 ∧ c = (1, 0, 0)) ∨
    (p = fineProfile vH vL 1 ∧ c = (2, 0, 0))}

/-- `f(≿) = {(1, 0, 0)}`. -/
theorem fineRule_zero {vH vL : ℝ} (hLH : vL < vH) :
    fineRule vH vL (fineProfile vH vL 0) = {(1, 0, 0)} := by
  ext c
  simp [fineRule, fineProfile_ne hLH]

/-- `f(≿') = {(2, 0, 0)}`. -/
theorem fineRule_one {vH vL : ℝ} (hLH : vL < vH) :
    fineRule vH vL (fineProfile vH vL 1) = {(2, 0, 0)} := by
  ext c
  simp [fineRule, (fineProfile_ne hLH).symm]

/-- **Example 190.1** (O&R, p. 190), monotonicity: Solomon's choice function with fines is
monotonic, with the witnesses of `claim_10_4_n`. -/
theorem example_190_1_monotonic {vH vL : ℝ} (hLH : vL < vH) :
    IsMonotonic (fineP vH vL) (fineRule vH vL) := by
  obtain ⟨n1, n2, n3, n4⟩ := claim_10_4_n hLH
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [fineRule_zero hLH, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨1, _, n1.1, n2⟩
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [fineRule_one hLH, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨0, _, n4.1, n3⟩
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- **Claim** (O&R, §10.4, p. 190, Example 190.1). "Proposition 187.2 does not apply since
there are only two players": its hypothesis `|N| ≥ 3` fails, and it is the only one that fails.
`f` is monotonic (`example_190_1_monotonic`) and has no veto power, vacuously: fines are
unbounded below, so no outcome is at the top of any player's ranking (lowering both fines by one
is strictly better for both players). -/
theorem claim_10_4_o (vH vL : ℝ) :
    ¬3 ≤ Fintype.card (Fin 2) ∧ HasNoVetoPower (fineP vH vL) (fineRule vH vL) := by
  refine ⟨by simp, ?_⟩
  rintro p hp c j h
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  have hc := h i hij (c.1, c.2.1 - 1, c.2.2 - 1)
  have key : ∀ o : Fin 2, ¬fineProfile vH vL o i c (c.1, c.2.1 - 1, c.2.2 - 1) := by
    intro o ho
    simp only [fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay] at ho
    split_ifs at ho <;> linarith
  exfalso
  rcases hp with rfl | hp
  · exact key 0 hc
  · rw [Set.mem_singleton_iff.1 hp] at hc
    exact key 1 hc

/-- **Example 190.1** (Solomon's predicament with fines; O&R, p. 190). For `v_H > v_L > 0` and
every `ε > 0`, the game form of Figure 190.1 with `M = (v_H + v_L)/2` Nash-implements Solomon's
choice function `f(≿) = (1, 0, 0)`, `f(≿') = (2, 0, 0)` on `P = {≿, ≿'}`, and `f` is monotonic.
(The book asks for `ε` "small enough"; every `ε > 0` works.) -/
theorem example_190_1 {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε) :
    SImplements nash (fineP vH vL) (fineForm vH vL ε) (fineRule vH vL) ∧
      IsMonotonic (fineP vH vL) (fineRule vH vL) ∧
      IsNashImplementable.{0, 0, 0} (fineP vH vL) (fineRule vH vL) := by
  obtain ⟨e0, e1⟩ := example_190_1_nash hL hLH hε
  have hI : SImplements nash (fineP vH vL) (fineForm vH vL ε) (fineRule vH vL) := by
    intro p hp
    rcases hp with rfl | hp
    · change (fineForm vH vL ε).outcome '' nashSet _ _ = _
      rw [e0, Set.image_singleton, fineRule_zero hLH]
      rfl
    · obtain rfl := Set.mem_singleton_iff.1 hp
      change (fineForm vH vL ε).outcome '' nashSet _ _ = _
      rw [e1, Set.image_singleton, fineRule_one hLH]
      rfl
  exact ⟨hI, example_190_1_monotonic hLH, _, fineForm vH vL ε, Set.mem_univ _, hI⟩

/-! ### Exercise 191.1: a monotonic choice function that is not Nash-implementable -/

/-- The profile `≿` of Exercise 191.1 (outcomes `a, b, c` = `0, 1, 2`; O&R's players `1, 2` are
`0, 1`): `a ≻₁ c ≻₁ b` and `c ≻₂ b ≻₂ a`. -/
def ex191Theta : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![2, 0, 1], ![0, 1, 2]]

/-- The profile `≿'` of Exercise 191.1: `c ≻'₁ a ≻'₁ b` and `b ≻'₂ c ≻'₂ a`. -/
def ex191Theta' : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![1, 0, 2], ![0, 2, 1]]

/-- The set `P = {≿, ≿'}` of Exercise 191.1. -/
def ex191P : Set (PrefProfile (Fin 2) (Fin 3)) := {ex191Theta, ex191Theta'}

/-- The choice function of Exercise 191.1: `a` when player `2` prefers `c` to `b`, else `b`. -/
def ex191Rule : ChoiceRule (Fin 2) (Fin 3) :=
  fun p => {x | (x = 0 ∧ p 1 2 1) ∨ (x = 1 ∧ ¬p 1 2 1)}

/-- `f(≿) = {a}`. -/
theorem ex191Rule_theta : ex191Rule ex191Theta = {0} := by
  ext c
  simp only [ex191Rule, ex191Theta, rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- `f(≿') = {b}`. -/
theorem ex191Rule_theta' : ex191Rule ex191Theta' = {1} := by
  ext c
  simp only [ex191Rule, ex191Theta', rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- **Exercise 191.1** (O&R, p. 191), monotonicity: `a ∈ f(≿) \ f(≿')` with `a ≿₁ c` and
`c ≻'₁ a`; `b ∈ f(≿') \ f(≿)` with `b ≿'₂ c` and `c ≻₂ b`. -/
theorem exercise_191_1_monotonic : IsMonotonic ex191P ex191Rule := by
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [ex191Rule_theta, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨0, 2, ?_⟩
    simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ex191Rule_theta', Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨1, 2, ?_⟩
    simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- **Exercise 191.1** (O&R, p. 191). The choice function `f(≿) = a`, `f(≿') = b` is monotonic
but not Nash-implementable by any strategic game form (arbitrary action sets in any universe).
Proof: if `G` implemented `f`, take a Nash equilibrium `a*` of `⟨G, ≿⟩` with outcome `a` and a
Nash equilibrium `b*` of `⟨G, ≿'⟩` with outcome `b`. Since `a` is player `2`'s strict worst
outcome under `≿`, every deviation of player `2` from `a*` yields `a`, so `g(a*₁, b*₂) = a`;
since `b` is player `1`'s strict worst outcome under `≿'`, every deviation of player `1` from
`b*` yields `b`, so `g(a*₁, b*₂) = b`; but `a ≠ b`. -/
theorem exercise_191_1 :
    IsMonotonic ex191P ex191Rule ∧ ¬IsNashImplementable.{0, 0, w} ex191P ex191Rule := by
  refine ⟨exercise_191_1_monotonic, ?_⟩
  rintro ⟨B, G, -, hG⟩
  have hT : ex191Theta ∈ ex191P := Set.mem_insert _ _
  have hT' : ex191Theta' ∈ ex191P := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have ha : (0 : Fin 3) ∈ G.outcome '' nashSet G ex191Theta := by
    change (0 : Fin 3) ∈ G.outcome '' nash B G ex191Theta
    rw [hG _ hT, ex191Rule_theta]
    rfl
  have hb : (1 : Fin 3) ∈ G.outcome '' nashSet G ex191Theta' := by
    change (1 : Fin 3) ∈ G.outcome '' nash B G ex191Theta'
    rw [hG _ hT', ex191Rule_theta']
    rfl
  obtain ⟨a, haN, hag⟩ := ha
  obtain ⟨b, hbN, hbg⟩ := hb
  -- the profile `(a*₁, b*₂)`
  have hz1 : others (update a 1 (b 1)) 1 = others a 1 := others_update a 1 (b 1)
  have hz0 : others (update a 1 (b 1)) 0 = others b 0 := by
    funext j
    obtain ⟨j, hj⟩ := j
    have hj1 : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    subst hj1
    simp
  have h0 := haN 1 _ hz1
  have h1 := hbN 0 _ hz0
  rw [hag] at h0
  rw [hbg] at h1
  generalize G.outcome (update a 1 (b 1)) = y at h0 h1
  revert y
  simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref]
  decide

end OR.Implementation
