/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.RevelationDSE

/-!
# The Gibbard-Satterthwaite theorem for weak orders and choice rules

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.3, pp. 181-183:
Proposition 181.2 (Gibbard-Satterthwaite), Lemma 182.2 (whose proof the book omits) and the
proof of Proposition 181.2 on p. 183.

O&R's domain is the set of *all* profiles of weak orders (indifference allowed) on an arbitrary
set `C`, and the rule in Proposition 181.2 is set-valued. MWG prove the theorem for strict
preferences: Proposition 23.C.3 with real-valued types, whose core is the preference-form
Proposition 21.E.2 (a weakly Paretian social choice function on the strict domain `𝓟^I` with no
incentive to misrepresent is dictatorial). Weak orders on an arbitrary `C` need not have real
representations, so we bridge to the preference form `MWG.SocialChoice.proposition_21_E_2`
(with MWG 23's `topTwo` profiles) and prove the extensions:

* **Lemma 182.2** (`lemma_182_2`, via `gs_weak` for single-valued rules). A strategy-proof rule
  on all weak profiles is (i) strategy-proof on `𝓟^I` (`noIncentive_of_isStrategyProof`), hence
  monotonic there (MWG); (ii) onto `C` already on `𝓟^I` (move the chosen outcome strictly to the
  top of everyone's ranking, one player at a time: `sp_change_all`); (iii) weakly Paretian on
  `𝓟^I` (MWG's `topTwo` argument); so MWG 21.E.2 gives a dictator `d` on `𝓟^I`. (iv) The
  dictator extends to weak profiles: refine every `≿ᵢ` to a strict order that breaks ties in
  favour of the chosen outcome (`lexRefine`); the outcome does not change, and `d`'s top under
  the refinement is a top under `≿_d`.
* **Proposition 181.2** (`proposition_181_2`). The book's proof ("any selection `g*` of `f` is
  strategy-proof, hence dictatorial, so `f` is dictatorial") overclaims twice (inventory E1):
  an arbitrary selection of `f` need not be strategy-proof (`claim_10_3_h_printed_false`), and
  dictatorship of each selection gives `f` dictatorial only with one dictator for all
  selections. Repair: use *product selections* `g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` with `σᵢ(≿ᵢ)` a dominant
  action (`IsProductSelection`, `selRule`); they are strategy-proof selections of `f` and every
  element of `f(≿)` is the value of one (`claim_10_3_h`); two product selections that differ in
  one player's choices have the same dictator (`dictator_eq_of_agree_off`), so all have the
  same dictator (change the players one at a time), and that player is a dictator for `f`.
* **Correction**: Proposition 181.2 needs `f(≿) ≠ ∅` for all `≿` (inventory E2). Without it
  the median game form (two players and a phantom voter on `{0, 1, 2}`) DSE-implements a
  non-dictatorial rule satisfying (181.3): `proposition_181_2_printed_false`.
* Non-vacuity: `lemma_182_2_instance`, `proposition_181_2_instance`.
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Strategy-proofness and single changes -/

/-- A single-valued rule `φ` on all profiles is *strategy-proof* (O&R, Lemma 182.2, p. 182):
for every preference profile `≿`, player `j` and preference relation `≿'ⱼ`,
`φ(≿₋ⱼ, ≿ⱼ) ≿ⱼ φ(≿₋ⱼ, ≿'ⱼ)`. -/
def IsStrategyProof [DecidableEq ι] (φ : PrefProfile ι C → C) : Prop :=
  ∀ p, IsPrefProfile p → ∀ j r, IsPreference r → p j (φ p) (φ (update p j r))

/-- Changing one player's relation to a preference relation keeps a preference profile. -/
theorem isPrefProfile_update [DecidableEq ι] {p : PrefProfile ι C} (hp : IsPrefProfile p)
    (j : ι) {r : C → C → Prop} (hr : IsPreference r) : IsPrefProfile (update p j r) := by
  intro i
  by_cases hi : i = j
  · subst hi
    simpa using hr
  · simpa [update_of_ne hi] using hp i

/-- One player's change. If `φ` is strategy-proof, and player `j`'s new relation ranks
`φ(≿)` strictly above every other outcome it was weakly above, then `φ` does not change. -/
theorem sp_single_change [DecidableEq ι] {φ : PrefProfile ι C → C} (hφ : IsStrategyProof φ)
    {p : PrefProfile ι C} (hp : IsPrefProfile p) {j : ι} {r : C → C → Prop}
    (hr : IsPreference r) (h : ∀ c, p j (φ p) c → c ≠ φ p → Strict r (φ p) c) :
    φ (update p j r) = φ p := by
  by_contra hne
  have h1 := hφ p hp j r hr
  have h2 := hφ _ (isPrefProfile_update hp j hr) j (p j) (hp j)
  rw [update_idem, update_eq_self, update_self] at h2
  exact (h _ h1 hne).2 h2

/-- All players' changes (finitely many players). If `φ` is strategy-proof and every `≿'ᵢ`
ranks `φ(≿)` strictly above every other outcome that `≿ᵢ` ranks weakly below it, then
`φ(≿') = φ(≿)`. -/
theorem sp_change_all [Finite ι] [DecidableEq ι] {φ : PrefProfile ι C → C}
    (hφ : IsStrategyProof φ) {p q : PrefProfile ι C} (hp : IsPrefProfile p)
    (hq : IsPrefProfile q) (h : ∀ i c, p i (φ p) c → c ≠ φ p → Strict (q i) (φ p) c) :
    φ q = φ p := by
  have := Fintype.ofFinite ι
  let z : Finset ι → PrefProfile ι C := fun T i => if i ∈ T then q i else p i
  have hz : ∀ T, IsPrefProfile (z T) := fun T i => by
    by_cases hi : i ∈ T
    · simpa [z, hi] using hq i
    · simpa [z, hi] using hp i
  have key : ∀ T, φ (z T) = φ p := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert k T hkT ih =>
      have hupd : z (insert k T) = update (z T) k (q k) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp [z]
        · simp [z, hi]
      have hzk : z T k = p k := by simp [z, hkT]
      rw [hupd, ← ih]
      refine sp_single_change hφ (hz T) (hq k) ?_
      rw [hzk, ih]
      exact h k
  have huniv : z Finset.univ = q := by
    funext i
    simp [z]
  rw [← huniv]
  exact key _

/-! ### Strict orders on an arbitrary set -/

open Classical in
/-- A strict order on `C` ranking `a` first (ties among the rest broken by a well-ordering of
`C`; MWG's `scorePref`). -/
noncomputable def topStrict (a : C) : C → C → Prop :=
  MWG.SocialChoice.scorePref fun c => if c = a then 1 else 0

/-- `topStrict a` has no indifference. -/
theorem topStrict_mem (a : C) : topStrict a ∈ MWG.SocialChoice.StrictPrefs C :=
  MWG.SocialChoice.scorePref_mem _

/-- `topStrict a` is a preference relation. -/
theorem topStrict_isPreference (a : C) : IsPreference (topStrict a) :=
  isPreference_iff_rational.mpr (topStrict_mem a).1

/-- `a` is first under `topStrict a`. -/
theorem topStrict_top (a c : C) : topStrict a a c := by
  by_cases hc : c = a
  · subst hc
    exact (topStrict_isPreference c).refl c
  · unfold topStrict MWG.SocialChoice.scorePref
    left
    simp [hc]

/-- `a` is strictly above every other outcome under `topStrict a`. -/
theorem topStrict_strict {a c : C} (hc : c ≠ a) : Strict (topStrict a) a c :=
  ⟨topStrict_top a c, fun h => hc ((topStrict_mem a).2 c a h (topStrict_top a c))⟩

/-- The lexicographic refinement of a weak order `r` by a strict order `t`: `x` above `y` if
`x ≻ y` under `r`, or `x ∼ y` under `r` and `x` is above `y` under `t`. -/
def lexRefine (r t : C → C → Prop) : C → C → Prop :=
  fun x y => Strict r x y ∨ (r x y ∧ r y x ∧ t x y)

/-- The refinement implies the original weak order. -/
theorem lexRefine_le {r t : C → C → Prop} {x y : C} (h : lexRefine r t x y) : r x y := by
  rcases h with h | h
  · exact h.1
  · exact h.1

/-- The lexicographic refinement of a preference relation by a strict order is strict. -/
theorem lexRefine_mem {r t : C → C → Prop} (hr : IsPreference r)
    (ht : t ∈ MWG.SocialChoice.StrictPrefs C) : lexRefine r t ∈ MWG.SocialChoice.StrictPrefs C := by
  refine ⟨⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun x y hxy hyx => ?_⟩
  · rcases hr.strict_or_indifferent_or_strict x y with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases ht.1.1 x y with h' | h'
      · exact Or.inl (Or.inr ⟨h.1, h.2, h'⟩)
      · exact Or.inr (Or.inr ⟨h.2, h.1, h'⟩)
    · exact Or.inr (Or.inl h)
  · rcases hxy with h1 | ⟨a1, b1, c1⟩ <;> rcases hyz with h2 | ⟨a2, b2, c2⟩
    · exact Or.inl (hr.strict_trans h1 h2)
    · exact Or.inl (hr.strict_of_strict_of_pref h1 a2)
    · exact Or.inl (hr.strict_of_pref_of_strict a1 h2)
    · exact Or.inr ⟨hr.trans _ _ _ a1 a2, hr.trans _ _ _ b2 b1, ht.1.2 _ _ _ c1 c2⟩
  · rcases hxy with h1 | ⟨a1, -, c1⟩
    · exact absurd (lexRefine_le hyx) h1.2
    · rcases hyx with h2 | ⟨-, -, c2⟩
      · exact absurd a1 h2.2
      · exact ht.2 x y c1 c2

/-- Refining by `topStrict x` puts `x` strictly above everything `r` ranks weakly below `x`. -/
theorem lexRefine_top_strict {r : C → C → Prop} (hr : IsPreference r) {x c : C} (hxc : r x c)
    (hc : c ≠ x) : Strict (lexRefine r (topStrict x)) x c := by
  have hmem := lexRefine_mem hr (topStrict_mem x)
  have h : lexRefine r (topStrict x) x c := by
    by_cases hcx : r c x
    · exact Or.inr ⟨hxc, hcx, topStrict_top x c⟩
    · exact Or.inl ⟨hxc, hcx⟩
  exact ⟨h, fun h' => hc (hmem.2 c x h' h)⟩

/-! ### Lemma 182.2 -/

/-- Bridge to MWG Proposition 21.E.2: on the strict domain `𝓟^I`, O&R's strategy-proofness
gives MWG's no-incentive-to-misrepresent condition. -/
theorem noIncentive_of_isStrategyProof [DecidableEq ι] {φ : PrefProfile ι C → C}
    (hφ : IsStrategyProof φ) : MWG.SocialChoice.NoIncentiveToMisrepresent φ :=
  fun p hp h r hr => hφ p (fun i => isPreference_iff_rational.mpr (hp i).1) h r
    (isPreference_iff_rational.mpr hr.1)

/-- **Lemma 182.2** (O&R, p. 182), for single-valued rules on all profiles. With finitely many
players and at least three outcomes, a strategy-proof rule `φ` onto `C` has a dictator `d`:
`φ(≿) ≿_d b` for every preference profile `≿` and every `b`. Restriction to `𝓟^I` and MWG
Proposition 21.E.2 give a dictator on strict profiles; tie-breaking refinements extend it. -/
theorem gs_weak [Finite ι] [DecidableEq ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : PrefProfile ι C → C} (hon : ∀ a, ∃ p, IsPrefProfile p ∧ φ p = a)
    (hφ : IsStrategyProof φ) : ∃ d, ∀ p, IsPrefProfile p → ∀ b, p d (φ p) b := by
  have hSP : ∀ p ∈ MWG.SocialChoice.StrictProfiles ι C, IsPrefProfile p := fun p hp i =>
    isPreference_iff_rational.mpr (hp i).1
  have hNI := noIncentive_of_isStrategyProof hφ
  have hM := MWG.SocialChoice.monotonic_of_noIncentive hNI
  -- there is a player
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨a, b, -, hab, -, -⟩ := hC
    obtain ⟨p, -, rfl⟩ := hon a
    obtain ⟨p', -, hp'⟩ := hon b
    exact hab (by rw [show p = p' from funext fun i => isEmptyElim i]; exact hp')
  -- `φ` is onto `C` on strict profiles
  have honS : ∀ x, ∃ q ∈ MWG.SocialChoice.StrictProfiles ι C, φ q = x := by
    intro x
    obtain ⟨p, hp, rfl⟩ := hon x
    exact ⟨fun _ => topStrict (φ p), fun _ => topStrict_mem _,
      sp_change_all hφ hp (fun _ => topStrict_isPreference _) fun _ _ _ hc => topStrict_strict hc⟩
  -- `φ` is weakly Paretian on strict profiles
  have hW : MWG.SocialChoice.WeaklyParetian (MWG.SocialChoice.StrictProfiles ι C) φ := by
    intro p hp x y hxy hy
    obtain ⟨i₀⟩ := hne
    have hxy' : y ≠ x := fun e => by subst e; exact (hxy i₀).2 (hxy i₀).1
    obtain ⟨q, hq, hqx⟩ := honS x
    let p'' : PrefProfile ι C := fun i => MWG.MechanismDesign.topTwo x y (p i)
    have hp'' : p'' ∈ MWG.SocialChoice.StrictProfiles ι C := fun i =>
      MWG.MechanismDesign.topTwo_mem (hp i)
    have e1 : φ p'' = x := by
      rw [← hqx]
      refine hM q hq p'' hp'' fun i z _ => ?_
      rw [hqx]
      exact MWG.MechanismDesign.topTwo_first (hp i) z
    have e2 : φ p'' = y := by
      rw [hy]
      refine hM p hp p'' hp'' fun i z hz => ?_
      rw [← hy] at hz ⊢
      have hzx : z ≠ x := fun e => (hxy i).2 (e ▸ hz)
      exact MWG.MechanismDesign.topTwo_second (hp i) hxy' hzx
    exact hxy' (e2.symm.trans e1)
  obtain ⟨d, hd⟩ := MWG.SocialChoice.proposition_21_E_2 hC hW hNI
  refine ⟨d, fun p hp b => ?_⟩
  by_contra hnb
  let q : PrefProfile ι C := fun i => lexRefine (p i) (topStrict (φ p))
  have hq : q ∈ MWG.SocialChoice.StrictProfiles ι C := fun i =>
    lexRefine_mem (hp i) (topStrict_mem _)
  have hqφ : φ q = φ p :=
    sp_change_all hφ hp (hSP q hq) fun i _ hc hne' => lexRefine_top_strict (hp i) hc hne'
  have h := hd q hq b
  rw [hqφ] at h
  exact hnb (lexRefine_le h)

/-- **Lemma 182.2** (O&R, p. 182). Let `C` have at least three members and `P` be the set of all
profiles (finitely many players). If a choice function `f` satisfies (181.3) (every `a ∈ C` is
`f(≿) = {a}` for some `≿`) and is strategy-proof (`f(≿₋ⱼ, ≿ⱼ) ≿ⱼ f(≿₋ⱼ, ≿'ⱼ)` for every
preference relation `≿'ⱼ`), then `f` is dictatorial. The book omits the proof; ours bridges to
MWG Proposition 21.E.2 (`gs_weak`). -/
theorem lemma_182_2 [Finite ι] [DecidableEq ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hf : IsChoiceFunction (allProfiles ι C) f)
    (h181_3 : ∀ a, ∃ p ∈ allProfiles ι C, f p = {a})
    (hsp : ∀ p ∈ allProfiles ι C, ∀ j r, IsPreference r → ∀ a ∈ f p,
      ∀ b ∈ f (update p j r), p j a b) :
    IsDictatorial (allProfiles ι C) f := by
  have : Nonempty C := by
    obtain ⟨c₀, -⟩ := hC
    exact ⟨c₀⟩
  let φ : PrefProfile ι C → C := fun p => Classical.epsilon fun c => c ∈ f p
  have hφ : ∀ p, IsPrefProfile p → f p = {φ p} := by
    intro p hp
    obtain ⟨c, hc⟩ := hf p hp
    have hmem : φ p ∈ f p := Classical.epsilon_spec (p := fun c => c ∈ f p) ⟨c, hc ▸ rfl⟩
    rw [hc] at hmem ⊢
    rw [hmem]
  have hsp' : IsStrategyProof φ := fun p hp j r hr => by
    have hq := isPrefProfile_update hp j hr
    exact hsp p hp j r hr _ ((hφ p hp).symm ▸ rfl) _ ((hφ _ hq).symm ▸ rfl)
  have hon : ∀ a, ∃ p, IsPrefProfile p ∧ φ p = a := by
    intro a
    obtain ⟨p, hp, hfa⟩ := h181_3 a
    refine ⟨p, hp, ?_⟩
    have h := hφ p hp
    rw [hfa] at h
    exact (Set.singleton_eq_singleton_iff.1 h).symm
  obtain ⟨d, hd⟩ := gs_weak hC hon hsp'
  refine ⟨d, fun p hp a ha b => ?_⟩
  rw [hφ p hp, Set.mem_singleton_iff] at ha
  rw [ha]
  exact hd p hp b

/-- `lemma_182_2`, non-vacuity: on three outcomes, the rule choosing the smallest label among
player `j`'s favourites (MWG's `smallestTopLabel`) is a choice function on all profiles,
satisfies (181.3), is strategy-proof and is dictatorial. -/
theorem lemma_182_2_instance [Finite ι] [DecidableEq ι] (j : ι) :
    IsChoiceFunction (allProfiles ι (Fin 3))
        (fun p => {MWG.SocialChoice.smallestTopLabel j p}) ∧
      (∀ a, ∃ p ∈ allProfiles ι (Fin 3),
        (fun p => {MWG.SocialChoice.smallestTopLabel j p} : ChoiceRule ι (Fin 3)) p = {a}) ∧
      (∀ p ∈ allProfiles ι (Fin 3), ∀ k r, IsPreference r →
        ∀ a ∈ ({MWG.SocialChoice.smallestTopLabel j p} : Set (Fin 3)),
        ∀ b ∈ ({MWG.SocialChoice.smallestTopLabel j (update p k r)} : Set (Fin 3)),
          p k a b) ∧
      IsDictatorial (allProfiles ι (Fin 3))
        (fun p => {MWG.SocialChoice.smallestTopLabel j p}) := by
  have hC : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨0, 1, 2, by decide, by decide, by decide⟩
  have hcf : IsChoiceFunction (allProfiles ι (Fin 3))
      (fun p => {MWG.SocialChoice.smallestTopLabel j p}) := fun p _ => ⟨_, rfl⟩
  have h3 : ∀ a, ∃ p ∈ allProfiles ι (Fin 3),
      (fun p => {MWG.SocialChoice.smallestTopLabel j p} : ChoiceRule ι (Fin 3)) p = {a} := by
    intro a
    refine ⟨fun _ => topStrict a, fun _ => topStrict_isPreference a, ?_⟩
    have hs := (MWG.SocialChoice.smallestTopLabel_spec j (p := fun _ => topStrict a)
      (topStrict_mem a).1).1 a
    have e : MWG.SocialChoice.smallestTopLabel j (fun _ => topStrict a) = a :=
      (topStrict_mem a).2 _ _ hs (topStrict_top a _)
    simp only [e]
  have hsp : ∀ p ∈ allProfiles ι (Fin 3), ∀ k r, IsPreference r →
      ∀ a ∈ ({MWG.SocialChoice.smallestTopLabel j p} : Set (Fin 3)),
      ∀ b ∈ ({MWG.SocialChoice.smallestTopLabel j (update p k r)} : Set (Fin 3)), p k a b := by
    intro p hp k r _ a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    by_cases hk : k = j
    · subst hk
      exact (MWG.SocialChoice.smallestTopLabel_spec k (isPreference_iff_rational.mp (hp k))).1 _
    · have e : MWG.SocialChoice.smallestTopLabel j (update p k r) =
          MWG.SocialChoice.smallestTopLabel j p := by
        unfold MWG.SocialChoice.smallestTopLabel
        rw [update_of_ne (Ne.symm hk)]
      rw [e]
      exact (hp k).refl _
  exact ⟨hcf, h3, hsp, lemma_182_2 hC _ hcf h3 hsp⟩

/-! ### Product selections (proof of Proposition 181.2) -/

/-- A *product selection* for the game form `G`: for each player and each preference relation
a dominant action of `G` for that relation (O&R, proof of Lemma 181.4, `aⱼ(≿ⱼ)`). -/
def IsProductSelection {B : ι → Type w} (G : StrategicGameForm B C)
    (σ : (i : ι) → (C → C → Prop) → B i) : Prop :=
  ∀ i r, IsPreference r → σ i r ∈ domSet G i r

/-- The rule `g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` of a product selection. -/
def selRule {B : ι → Type w} (G : StrategicGameForm B C) (σ : (i : ι) → (C → C → Prop) → B i) :
    PrefProfile ι C → C :=
  fun p => G.outcome fun i => σ i (p i)

/-- A product selection is a selection of the rule that `G` DSE-implements. -/
theorem selRule_mem {B : ι → Type w} {G : StrategicGameForm B C} {f : ChoiceRule ι C}
    (hG : SImplements dse (allProfiles ι C) G f) {σ : (i : ι) → (C → C → Prop) → B i}
    (hσ : IsProductSelection G σ) {p : PrefProfile ι C} (hp : IsPrefProfile p) :
    selRule G σ p ∈ f p :=
  outcome_mem_of_domSet hG hp fun i => hσ i (p i) (hp i)

/-- A product selection is strategy-proof (O&R, proof of Lemma 181.4(b)). -/
theorem selRule_isStrategyProof [DecidableEq ι] {B : ι → Type w} {G : StrategicGameForm B C}
    {σ : (i : ι) → (C → C → Prop) → B i} (hσ : IsProductSelection G σ) :
    IsStrategyProof (selRule G σ) := by
  intro p hp j r _
  refine hσ j (p j) (hp j) _ _ (funext fun k => ?_) rfl
  simp [update_of_ne k.2]

/-- If `G` DSE-implements `f` on all profiles with nonempty values, product selections exist. -/
theorem exists_productSelection {B : ι → Type w} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) :
    ∃ σ : (i : ι) → (C → C → Prop) → B i, IsProductSelection G σ := by
  classical
  have hD : ∀ i (r : C → C → Prop), IsPreference r → (domSet G i r).Nonempty := fun i r hr =>
    domSet_nonempty (p := fun _ => r) hG hne (fun _ => hr) i
  have hI : IsPreference fun _ _ : C => True := isPrefProfile_indifferentProfile (ι := Unit) ()
  refine ⟨fun i r => if h : IsPreference r then (hD i r h).some else (hD i _ hI).some,
    fun i r hr => ?_⟩
  simp only [hr, ↓reduceDIte]
  exact (hD i r hr).some_mem

/-- Every element of `f(≿)` is the value at `≿` of some product selection. -/
theorem exists_productSelection_eq {B : ι → Type w} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) {p : PrefProfile ι C} (hp : IsPrefProfile p)
    {a : C} (ha : a ∈ f p) :
    ∃ σ : (i : ι) → (C → C → Prop) → B i, IsProductSelection G σ ∧ selRule G σ p = a := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_productSelection hG hne
  rw [← hG p hp] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  refine ⟨fun i r => if r = p i then x i else σ₀ i r, fun i r hr => ?_, ?_⟩
  · by_cases e : r = p i
    · simp only [e, ↓reduceIte]
      exact (hx : x ∈ dseSet G p) i
    · simp only [e, ↓reduceIte]
      exact hσ₀ i r hr
  · simp [selRule]

/-- **Claim** (O&R, §10.3, p. 183, proof of Proposition 181.2), corrected. If `G` DSE-implements
`f` on all profiles and `f(≿) ≠ ∅`, then product selections exist; each product selection
`g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` is a selection of `f` and is strategy-proof; and every element of
`f(≿)` is the value at `≿` of a product selection. (The printed claim, that *every* selection
of `f` is strategy-proof, is false: `claim_10_3_h_printed_false`.) -/
theorem claim_10_3_h [DecidableEq ι] {B : ι → Type w} (G : StrategicGameForm B C)
    (f : ChoiceRule ι C) (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) :
    (∃ σ, IsProductSelection G σ) ∧
      (∀ σ, IsProductSelection G σ →
        (∀ p, IsPrefProfile p → selRule G σ p ∈ f p) ∧ IsStrategyProof (selRule G σ)) ∧
      ∀ p, IsPrefProfile p → ∀ a ∈ f p,
        ∃ σ, IsProductSelection G σ ∧ selRule G σ p = a :=
  ⟨exists_productSelection hG hne, fun _ hσ => ⟨fun _ hp => selRule_mem hG hσ hp,
    selRule_isStrategyProof hσ⟩, fun _ hp _ ha => exists_productSelection_eq hG hne hp ha⟩

/-- The game form in which player `j` chooses the outcome. -/
def dictatorForm (j : ι) : StrategicGameForm (fun _ : ι => C) C := ⟨fun a => a j⟩

/-- `dictatorForm j` DSE-implements the rule choosing `j`'s favourite outcomes on all
profiles. -/
theorem dictatorForm_implements (j : ι) :
    SImplements dse (allProfiles ι C) (dictatorForm j) (dictatorTop j) := by
  classical
  intro p hp
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩ b
    have h := (mem_dseSet_iff_update (dictatorForm j) p a).1 ha j a b
    simpa [dictatorForm] using h
  · intro hx
    refine ⟨fun _ => x, ?_, rfl⟩
    change (fun _ => x) ∈ dseSet (dictatorForm j) p
    rw [mem_dseSet_iff_update]
    intro i b y
    by_cases hi : i = j
    · subst hi
      simpa [dictatorForm] using hx y
    · simp only [dictatorForm, update_of_ne (Ne.symm hi)]
      exact (hp i).refl _

/-- The preference relation on `Bool` with `true ≻ false`. -/
def boolPrefTrue : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 1 else 0

/-- The preference relation on `Bool` with `false ≻ true`. -/
def boolPrefFalse : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 0 else 1

open Classical in
/-- A selection of "player `0`'s favourites" that, when player `0` is indifferent, picks player
`1`'s reported worst outcome. -/
noncomputable def badSelection (p : PrefProfile (Fin 2) Bool) : Bool :=
  if p 0 true false then (if p 0 false true then (if p 1 true false then false else true) else true)
  else false

/-- **Claim** (O&R, §10.3, p. 183, proof of Proposition 181.2), as printed, is false: "any
selection `g*` of `f` is strategy-proof". The rule "player `0`'s favourite outcomes" on `Bool` is
DSE-implemented (with nonempty values) by the game form in which player `0` chooses the outcome,
but its selection `badSelection` (player `1`'s worst reported outcome when player `0` is
indifferent) is not strategy-proof: player `1` gains by reversing his ranking. -/
theorem claim_10_3_h_printed_false :
    SImplements dse (allProfiles (Fin 2) Bool) (dictatorForm 0) (dictatorTop 0) ∧
      (∀ p ∈ allProfiles (Fin 2) Bool, (dictatorTop 0 p).Nonempty) ∧
      (∀ p, IsPrefProfile p → badSelection p ∈ dictatorTop 0 p) ∧
      ¬IsStrategyProof badSelection := by
  refine ⟨dictatorForm_implements 0, fun p hp => ?_, fun p hp => ?_, fun h => ?_⟩
  · rcases (hp 0).complete true false with h | h
    · refine ⟨true, fun b => ?_⟩
      cases b
      · exact h
      · exact (hp 0).refl true
    · refine ⟨false, fun b => ?_⟩
      cases b
      · exact (hp 0).refl false
      · exact h
  · intro b
    unfold badSelection
    split_ifs with h1 h2 h3
    · cases b
      · exact (hp 0).refl false
      · exact h2
    · cases b
      · exact h1
      · exact (hp 0).refl true
    · cases b
      · exact h1
      · exact (hp 0).refl true
    · cases b
      · exact (hp 0).refl false
      · exact ((hp 0).complete true false).resolve_left h1
  · let p : PrefProfile (Fin 2) Bool := ![fun _ _ => True, boolPrefTrue]
    have hp : IsPrefProfile p := by
      intro i
      fin_cases i
      · exact isPrefProfile_indifferentProfile (ι := Unit) ()
      · exact isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    have hr : IsPreference boolPrefFalse :=
      isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    have h1 : badSelection p = false := by
      unfold badSelection
      split_ifs with a1 a2 a3
      · rfl
      · exact absurd (by simp [p, boolPrefTrue, MWG.SocialChoice.natPref]) a3
      · exact absurd trivial a2
      · exact absurd trivial a1
    have h2 : badSelection (update p 1 boolPrefFalse) = true := by
      unfold badSelection
      split_ifs with a1 a2 a3
      · exact absurd a3 (by simp [boolPrefFalse, MWG.SocialChoice.natPref])
      · rfl
      · exact absurd (by simp [p]) a2
      · exact absurd (by simp [p]) a1
    have := h p hp 1 boolPrefFalse hr
    rw [h1, h2] at this
    simp [p, boolPrefTrue, MWG.SocialChoice.natPref] at this

/-! ### Proposition 181.2 -/

/-- A weak order with `x` strictly first and all other outcomes indifferent. -/
def topWeak (x : C) : C → C → Prop := fun c c' => c = x ∨ c' ≠ x

/-- `topWeak x` is a preference relation. -/
theorem topWeak_isPreference (x : C) : IsPreference (topWeak x) := by
  refine ⟨fun c c' => ?_, fun c => ?_, fun a b c hab hbc => ?_⟩
  · by_cases hc : c = x
    · exact Or.inl (Or.inl hc)
    · by_cases hc' : c' = x
      · exact Or.inr (Or.inl hc')
      · exact Or.inl (Or.inr hc')
  · by_cases hc : c = x
    · exact Or.inl hc
    · exact Or.inr hc
  · rcases hab with rfl | hb
    · exact Or.inl rfl
    · rcases hbc with rfl | hc
      · exact absurd rfl hb
      · exact Or.inr hc

/-- Two product selections that differ only in player `k`'s choices have the same dictator:
`k` is indifferent between their outcomes at every profile (both actions are dominant for him),
and at the profile where the two candidate dictators have different strict favourites this
forces the candidates to coincide. -/
theorem dictator_eq_of_agree_off {B : ι → Type w} {G : StrategicGameForm B C}
    {σ σ' : (i : ι) → (C → C → Prop) → B i} (hσ : IsProductSelection G σ)
    (hσ' : IsProductSelection G σ') (k : ι) (hagree : ∀ i, i ≠ k → σ i = σ' i)
    (hx : ∃ x y : C, x ≠ y) {d d' : ι}
    (hd : ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b)
    (hd' : ∀ p, IsPrefProfile p → ∀ b, p d' (selRule G σ' p) b) : d = d' := by
  classical
  by_contra hdd
  obtain ⟨x, y, hxy⟩ := hx
  let p : PrefProfile ι C := fun i => if i = d' then topWeak y else topWeak x
  have hp : IsPrefProfile p := fun i => by
    by_cases hi : i = d'
    · simpa [p, hi] using topWeak_isPreference y
    · simpa [p, hi] using topWeak_isPreference x
  have e1 : selRule G σ p = x := by
    have h := hd p hp x
    simp only [p, hdd, ↓reduceIte, topWeak] at h
    exact h.resolve_right (fun h' => h' rfl)
  have e2 : selRule G σ' p = y := by
    have h := hd' p hp y
    simp only [p, ↓reduceIte, topWeak] at h
    exact h.resolve_right (fun h' => h' rfl)
  have hoth : others (fun i => σ i (p i)) k = others (fun i => σ' i (p i)) k :=
    funext fun i => by simp [hagree i i.2]
  have h1 : p k x y := by
    have h := hσ k (p k) (hp k) _ _ hoth rfl
    rwa [show G.outcome (fun i => σ i (p i)) = x from e1,
      show G.outcome (fun i => σ' i (p i)) = y from e2] at h
  have h2 : p k y x := by
    have h := hσ' k (p k) (hp k) _ _ hoth.symm rfl
    rwa [show G.outcome (fun i => σ i (p i)) = x from e1,
      show G.outcome (fun i => σ' i (p i)) = y from e2] at h
  by_cases hk : k = d'
  · simp only [p, hk, ↓reduceIte, topWeak] at h1
    exact hxy (h1.resolve_right (fun h' => h' rfl))
  · simp only [p, hk, ↓reduceIte, topWeak] at h2
    exact hxy (h2.resolve_right (fun h' => h' rfl)).symm

/-- **Proposition 181.2** (Gibbard-Satterthwaite; O&R, p. 181), corrected. Let `N` be finite,
`C` have at least three members and `P` be the set of all preference profiles. If the choice
rule `f` is DSE-implementable, has nonempty values, and satisfies (181.3), then `f` is
dictatorial. Proof (repairing the book's, inventory E1): every product selection is a
strategy-proof selection of `f` satisfying (181.3), hence has a dictator (Lemma 182.2,
`gs_weak`); all product selections have the same dictator (`dictator_eq_of_agree_off`, changing
one player's choices at a time); and every element of `f(≿)` is the value of a product
selection. The nonemptiness hypothesis is needed: `proposition_181_2_printed_false`. -/
theorem proposition_181_2 [Finite ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty)
    (hf : IsDSEImplementable.{u, v, w} (allProfiles ι C) f)
    (h181_3 : ∀ a, ∃ p ∈ allProfiles ι C, f p = {a}) :
    IsDictatorial (allProfiles ι C) f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, G, -, hG⟩ := hf
  have hxy : ∃ x y : C, x ≠ y := by
    obtain ⟨a, b, -, hab, -, -⟩ := hC
    exact ⟨a, b, hab⟩
  have hdict : ∀ σ, IsProductSelection G σ →
      ∃ d, ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b := by
    intro σ hσ
    refine gs_weak hC (fun a => ?_) (selRule_isStrategyProof hσ)
    obtain ⟨p, hp, hfa⟩ := h181_3 a
    have h := selRule_mem hG hσ hp
    rw [hfa] at h
    exact ⟨p, hp, h⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_productSelection hG hne
  obtain ⟨d, hd⟩ := hdict σ₀ hσ₀
  have hall : ∀ σ, IsProductSelection G σ →
      ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b := by
    intro σ hσ
    let mix : Finset ι → (i : ι) → (C → C → Prop) → B i :=
      fun T i => if i ∈ T then σ i else σ₀ i
    have hmix : ∀ T, IsProductSelection G (mix T) := fun T i r hr => by
      by_cases hi : i ∈ T
      · simpa [mix, hi] using hσ i r hr
      · simpa [mix, hi] using hσ₀ i r hr
    have key : ∀ T, ∀ p, IsPrefProfile p → ∀ b, p d (selRule G (mix T) p) b := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have e : mix ∅ = σ₀ := by
          funext i
          simp [mix]
        rw [e]
        exact hd
      | insert k T hkT ih =>
        obtain ⟨d', hd'⟩ := hdict _ (hmix (insert k T))
        have hagree : ∀ i, i ≠ k → mix (insert k T) i = mix T i := fun i hi => by
          simp [mix, hi]
        have e := dictator_eq_of_agree_off (hmix (insert k T)) (hmix T) k hagree hxy hd' ih
        rw [e] at hd'
        exact hd'
    have e : mix Finset.univ = σ := by
      funext i
      simp [mix]
    rw [← e]
    exact key _
  refine ⟨d, fun p hp a ha b => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := exists_productSelection_eq hG hne hp ha
  exact hall σ hσ p hp b

/-- `proposition_181_2`, non-vacuity: with two players and three outcomes, "player `0`'s
favourite outcomes" has nonempty values, is DSE-implemented by `dictatorForm 0`, satisfies
(181.3), and is dictatorial. -/
theorem proposition_181_2_instance :
    (∀ p ∈ allProfiles (Fin 2) (Fin 3), (dictatorTop 0 p).Nonempty) ∧
      IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) ∧
      (∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), dictatorTop 0 p = {a}) ∧
      IsDictatorial (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) := by
  have hne : ∀ p ∈ allProfiles (Fin 2) (Fin 3), (dictatorTop 0 p).Nonempty := by
    intro p hp
    obtain ⟨x, -, hx⟩ := MWG.SocialChoice.rational_acyclic (isPreference_iff_rational.mp (hp 0))
      Finset.univ Finset.univ_nonempty
    exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩
  have hf : IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) :=
    ⟨_, dictatorForm 0, Set.mem_univ _, dictatorForm_implements 0⟩
  have h3 : ∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), dictatorTop 0 p = {a} := by
    intro a
    refine ⟨fun _ => topStrict a, fun _ => topStrict_isPreference a, Set.ext fun c => ⟨?_, ?_⟩⟩
    · intro hc
      exact (topStrict_mem a).2 c a (hc a) (topStrict_top a c)
    · rintro rfl
      exact topStrict_top c
  exact ⟨hne, hf, h3, proposition_181_2 ⟨0, 1, 2, by decide, by decide, by decide⟩ _ hne hf h3⟩

/-! ### The median game form: Proposition 181.2 fails without nonempty values -/

/-- The median of `x`, `y` and the phantom vote `1` on `{0, 1, 2}`. -/
def med3 (x y : Fin 3) : Fin 3 := ![![0, 1, 1], ![1, 1, 1], ![1, 1, 2]] x y

/-- Two players vote on `{0, 1, 2}`; the outcome is the median of the two votes and `1`. -/
def medForm : StrategicGameForm (fun _ : Fin 2 => Fin 3) (Fin 3) := ⟨fun a => med3 (a 0) (a 1)⟩

/-- The rule DSE-implemented by `medForm`: the outcomes of its dominant strategy equilibria. -/
def medRule : ChoiceRule (Fin 2) (Fin 3) := inducedRule dse medForm

/-- The profile in which player `i` ranks outcomes by the score `u i`. -/
def natProfile (u : Fin 2 → Fin 3 → ℕ) : PrefProfile (Fin 2) (Fin 3) :=
  fun i => MWG.SocialChoice.natPref (u i)

/-- Score profiles are preference profiles. -/
theorem natProfile_mem (u : Fin 2 → Fin 3 → ℕ) : natProfile u ∈ allProfiles (Fin 2) (Fin 3) :=
  fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)

/-- Dominant strategy equilibria of `medForm` at a score profile, coordinate by coordinate. -/
theorem mem_dseSet_medForm (u : Fin 2 → Fin 3 → ℕ) (a : Fin 2 → Fin 3) :
    a ∈ dseSet medForm (natProfile u) ↔
      (∀ y x : Fin 3, u 0 (med3 x y) ≤ u 0 (med3 (a 0) y)) ∧
        ∀ y x : Fin 3, u 1 (med3 y x) ≤ u 1 (med3 y (a 1)) := by
  rw [mem_dseSet_iff_update]
  constructor
  · intro h
    refine ⟨fun y x => ?_, fun y x => ?_⟩
    · have := h 0 (fun _ => y) x
      simpa [medForm, natProfile, MWG.SocialChoice.natPref] using this
    · have := h 1 (fun _ => y) x
      simpa [medForm, natProfile, MWG.SocialChoice.natPref] using this
  · rintro ⟨h0, h1⟩ i b x
    fin_cases i
    · simpa [medForm, natProfile, MWG.SocialChoice.natPref] using h0 (b 1) x
    · simpa [medForm, natProfile, MWG.SocialChoice.natPref] using h1 (b 0) x

/-- `medRule` at a score profile, as the image of the pairs of dominant votes. -/
theorem medRule_natProfile (u : Fin 2 → Fin 3 → ℕ) (c : Fin 3) :
    c ∈ medRule (natProfile u) ↔ ∃ x0 x1 : Fin 3,
      ((∀ y x : Fin 3, u 0 (med3 x y) ≤ u 0 (med3 x0 y)) ∧
        ∀ y x : Fin 3, u 1 (med3 y x) ≤ u 1 (med3 y x1)) ∧ med3 x0 x1 = c := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, a 1, (mem_dseSet_medForm u a).1 ha, rfl⟩
  · rintro ⟨x0, x1, h, rfl⟩
    refine ⟨![x0, x1], (mem_dseSet_medForm u _).2 ?_, rfl⟩
    simpa using h

/-- `medRule` takes the value `{a}` at the profile in which both players have the score
`u a`, the outcome `a` being each player's unique dominant vote. -/
theorem medRule_singleton (s : Fin 3 → ℕ) (a : Fin 3)
    (hdom : ∀ x0 x1 : Fin 3, ((∀ y x : Fin 3, s (med3 x y) ≤ s (med3 x0 y)) ∧
      ∀ y x : Fin 3, s (med3 y x) ≤ s (med3 y x1)) → med3 x0 x1 = a)
    (htop : (∀ y x : Fin 3, s (med3 x y) ≤ s (med3 a y)) ∧
      (∀ y x : Fin 3, s (med3 y x) ≤ s (med3 y a)) ∧ med3 a a = a) :
    medRule (natProfile fun _ => s) = {a} := by
  ext c
  rw [medRule_natProfile, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x0, x1, h, rfl⟩
    exact hdom x0 x1 h
  · rintro rfl
    exact ⟨c, c, ⟨htop.1, htop.2.1⟩, htop.2.2⟩

/-- **Proposition 181.2** (O&R, p. 181), as printed, is false: without `f(≿) ≠ ∅`. Two players
vote on `C = {0, 1, 2}` and the outcome is the median of the votes and `1` (`medForm`). The rule
it DSE-implements satisfies (181.3) (when both players rank `a` first with single-peaked
preferences, voting `a` is the only dominant vote), but is not dictatorial: at the profile
`0 ≻₀ 1 ≻₀ 2`, `2 ≻₁ 1 ≻₁ 0` the votes `(0, 2)` are dominant and give `1`, neither player's
favourite. Its values are empty at profiles such as `0 ≻ 2 ≻ 1` for both (no dominant vote). -/
theorem proposition_181_2_printed_false :
    (∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) medRule ∧
      (∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), medRule p = {a}) ∧
      ¬IsDictatorial (allProfiles (Fin 2) (Fin 3)) medRule ∧
      ∃ p ∈ allProfiles (Fin 2) (Fin 3), medRule p = ∅ := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩,
    ⟨_, medForm, Set.mem_univ _, fun _ _ => rfl⟩, fun a => ?_, ?_, ?_⟩
  · fin_cases a
    · refine ⟨_, natProfile_mem _, medRule_singleton ![2, 1, 0] 0 ?_ ?_⟩ <;> decide
    · refine ⟨_, natProfile_mem _, medRule_singleton ![1, 2, 0] 1 ?_ ?_⟩ <;> decide
    · refine ⟨_, natProfile_mem _, medRule_singleton ![0, 1, 2] 2 ?_ ?_⟩ <;> decide
  · rintro ⟨d, hd⟩
    have h1 : (1 : Fin 3) ∈ medRule (natProfile ![![2, 1, 0], ![0, 1, 2]]) :=
      (medRule_natProfile _ _).2 ⟨0, 2, by decide, by decide⟩
    have h := hd _ (natProfile_mem _) 1 h1
    fin_cases d
    · exact absurd (h 0) (by simp [natProfile, MWG.SocialChoice.natPref])
    · exact absurd (h 2) (by simp [natProfile, MWG.SocialChoice.natPref])
  · refine ⟨_, natProfile_mem (fun _ => ![2, 0, 1]),
      Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_⟩
    obtain ⟨x0, x1, h, -⟩ := (medRule_natProfile _ c).1 hc
    revert h
    revert x0 x1
    decide

end OR.Implementation
