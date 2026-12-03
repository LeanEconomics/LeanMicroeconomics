/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.Basic
import MWGMechanismDesign.Quasilinear
import TIOGameTheoryManual.NashEquilibriumTwo

/-!
# Clarke-Groves mechanisms

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.3 "Implementation in Dominant
Strategies", pp. 183-185: the Clarke-Groves environment, the Groves mechanism (184.1),
Proposition 184.2, the remark after it (p. 185) and Exercise 185.1.

* **The environment** (p. 183). Outcomes `C = {(x, m) : x ∈ {0, 1}, m ∈ ℝᴺ}` are
  `GrovesOutcome ι = Bool × (ι → ℝ)` (`x = 1` is `true`); player `i` with value `θᵢ` ranks
  outcomes by `θᵢx − mᵢ` (`grovesUtil`), giving the profile `grovesProfile θ` (Basic's
  `typeProfile`). The set `P` is `grovesProfiles ι`, the range of `grovesProfile`; the map
  `θ ↦ ≿(θ)` is injective, so `P ≅ ℝᴺ` (`claim_10_3_i`).
* **The Groves mechanism** (184.1): `grovesForm γ h`, actions `Aᵢ = ℝ`, project iff
  `∑ᵢ aᵢ ≥ γ` (`grovesDecision`), payments
  `mⱼ(a) = x(a)(γ − ∑_{i≠j} aᵢ) + hⱼ(a₋ⱼ)` (`grovesPayment`, `hⱼ` independent of `aⱼ` in MWG's
  sense `IndepOwn`). `claim_10_3_k`: apart from the pivot term, `j`'s payment does not depend on
  `aⱼ`.
* **Proposition 184.2** is obtained through MWG's Groves theorem (MWG Proposition 23.C.4):
  O&R's environment is MWG's quasilinear one with projects `K = Bool`, valuations
  `vᵢ(1, θᵢ) = θᵢ − γ/n`, `vᵢ(0, θᵢ) = 0` (`grovesVal`) and transfers `tᵢ = x γ/n − mᵢ`
  (`grovesEncode`), under which the utilities agree (`qlU_grovesEncode`), O&R's project rule is
  efficient (`grovesVal_efficient`) and the Groves payments are MWG's Groves transfers
  (`grovesTransfer_eq`). `proposition_184_2_mwg` is the MWG statement, `proposition_184_2` the
  O&R one: truth-telling `aⱼ = θⱼ` is a dominant strategy equilibrium of the Groves mechanism with
  outcome `f(θ)`. The Tirole form (Tirole's Exercise 11.3 (ii), with the cost `C(1) = γ`) gives
  the same dominance: `proposition_184_2_tio`.
* **Reading of "truthfully DSE-implemented"** (inventory E4). Proposition 184.2 and Exercise
  185.1 use own-type announcements `Aᵢ = ℝ` (the identification `P ≅ ℝᴺ` of a *player's*
  preference with `θᵢ`), not Definition 179.2's profile announcements `Aᵢ = P`. We formalise the
  own-type reading as `OwnTypeTruthfullyDSE` (some game form with `Aᵢ = ℝ` in which truth is a
  DSE with outcome `f(θ)`), equivalent to strategy-proofness (`ownTypeTruthfullyDSE_iff`), and
  settle the literal reading too: Proposition 184.2 holds literally
  (`proposition_184_2_literal`, players report profiles and the outcome uses each player's report
  about himself), and also in the sense of Definition 179.1, since in the Groves mechanism truth
  is the only dominant action (`proposition_184_2_dse_implements`, `|N| ≥ 2`).
* **Exercise 185.1** (Green-Laffont) in the own-type reading (`exercise_185_1`), through MWG's
  Green-Laffont theorem (Proposition 23.C.5). That theorem needs every valuation `K → ℝ` to arise
  for some type, while O&R's valuations have `v(0) = 0`; we normalise by adding a type-dependent
  constant (types `ℝ × ℝ`, `grovesValExt`), which changes no incentives. In the literal
  Definition 179.2 reading the exercise is false (`exercise_185_1_printed_false`): with two
  players reporting whole profiles, player 1 can be charged `h₁` computed from player 2's report
  of player 1's value; truth stays dominant, but the induced choice function has
  `m₁(θ) = x(θ)(γ − θ₂) + θ₁`, not of the Groves form.
* **Claims**: truthful (own-type) DSE-implementability, and DSE-implementability in the sense of
  Definition 179.1 (`|N| ≥ 2`), are both equivalent to the Groves form of the payments, and the
  rule with no payments is not DSE-implementable (`claim_10_3_j`); the Groves mechanism does not
  Nash-implement such a rule: with `γ = 2`, `N = {1, 2}`, `θ = (1, 1)` the profile `(0, 0)` is a
  Nash equilibrium without the project (`claim_10_3_l`).

Departures: the book's `γ ≥ 0` is never used and is not assumed. The Groves payments carry
`+hⱼ` in Proposition 184.2 and `−hⱼ` in Exercise 185.1; both forms are stated. Results that
divide the cost among the players (the MWG encoding) assume `N ≠ ∅`.
-/

namespace OR.Implementation

universe u w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u}

/-! ### The Clarke-Groves environment (p. 183) -/

/-- The outcomes `C = {(x, m) : x ∈ {0, 1}, m ∈ ℝᴺ}` of the Clarke-Groves environment (O&R,
§10.3, p. 183): `x = true` when the project is carried out, `mᵢ` the payment of player `i`. -/
abbrev GrovesOutcome (ι : Type u) : Type u := Bool × (ι → ℝ)

/-- Player `i`'s utility `θᵢx − mᵢ` from the outcome `(x, m)` when his value is `θᵢ`. -/
def grovesUtil (i : ι) (c : GrovesOutcome ι) (θi : ℝ) : ℝ := (if c.1 then θi else 0) - c.2 i

/-- The preference profile represented by the utilities `θᵢx − mᵢ`. -/
def grovesProfile (θ : ι → ℝ) : PrefProfile ι (GrovesOutcome ι) :=
  typeProfile (Θ := fun _ => ℝ) grovesUtil θ

/-- The set `P` of the Clarke-Groves environment: the profiles in which each `≿ᵢ` is
represented by `θᵢx − mᵢ` for some `θᵢ ∈ ℝ`. -/
def grovesProfiles (ι : Type u) : Set (PrefProfile ι (GrovesOutcome ι)) :=
  Set.range grovesProfile

/-- `c ≿ᵢ c'` at `≿(θ)` iff `θᵢx − mᵢ` is at least as large at `c` as at `c'`. -/
theorem grovesProfile_apply (θ : ι → ℝ) (i : ι) (c c' : GrovesOutcome ι) :
    grovesProfile θ i c c' ↔ grovesUtil i c' (θ i) ≤ grovesUtil i c (θ i) :=
  Iff.rfl

/-- Every `≿(θ)` is a profile of preference relations. -/
theorem isPrefProfile_grovesProfile (θ : ι → ℝ) : IsPrefProfile (grovesProfile θ) :=
  isPrefProfile_typeProfile (Θ := fun _ => ℝ) grovesUtil θ

/-- Different values give different preference profiles. -/
theorem grovesProfile_injective : Injective (grovesProfile (ι := ι)) := by
  intro θ θ' heq
  funext i
  by_contra hne
  have key : ∀ s s' : ι → ℝ, grovesProfile s = grovesProfile s' → s i < s' i → False := by
    intro s s' hs hlt
    have h1 : grovesProfile s i (false, fun _ => 0) (true, fun _ => s i) := by
      rw [grovesProfile_apply]
      simp [grovesUtil]
    rw [hs, grovesProfile_apply] at h1
    simp only [grovesUtil, Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key θ θ' heq hlt
  · exact key θ' θ heq.symm hlt

/-- **Claim** (O&R, §10.3, p. 183). `P` is the set of profiles in which each `≿ᵢ` is represented
by `θᵢx − mᵢ` for some `θᵢ ∈ ℝ`, every member of `P` is a preference profile, and
`θ ↦ ≿(θ)` is a bijection `ℝᴺ ≅ P` (so `P` may be identified with `ℝᴺ`). -/
theorem claim_10_3_i :
    (∀ p, p ∈ grovesProfiles ι ↔
      ∀ i, ∃ θi : ℝ, ∀ c c', p i c c' ↔ grovesUtil i c' θi ≤ grovesUtil i c θi) ∧
      (∀ p ∈ grovesProfiles ι, IsPrefProfile p) ∧ Injective (grovesProfile (ι := ι)) ∧
      Nonempty ((ι → ℝ) ≃ grovesProfiles ι) := by
  refine ⟨fun p => ⟨?_, fun hp => ?_⟩, ?_, grovesProfile_injective,
    ⟨Equiv.ofInjective _ grovesProfile_injective⟩⟩
  · rintro ⟨θ, rfl⟩ i
    exact ⟨θ i, fun _ _ => Iff.rfl⟩
  · choose θ hθ using hp
    refine ⟨θ, funext fun i => funext fun c => funext fun c' => propext ?_⟩
    exact (hθ i c c').symm
  · rintro p ⟨θ, rfl⟩
    exact isPrefProfile_grovesProfile θ

/-- The value profile reported by a member of `P` (its unique preimage under `grovesProfile`). -/
noncomputable def reportedType (q : grovesProfiles ι) : ι → ℝ :=
  (Set.mem_range.1 q.2).choose

/-- A member of `P` is the profile of its reported values. -/
theorem grovesProfile_reportedType (q : grovesProfiles ι) :
    grovesProfile (reportedType q) = q.1 :=
  (Set.mem_range.1 q.2).choose_spec

/-- The reported values of `≿(θ)` are `θ`. -/
theorem reportedType_grovesProfile (θ : ι → ℝ) (hθ : grovesProfile θ ∈ grovesProfiles ι) :
    reportedType ⟨grovesProfile θ, hθ⟩ = θ :=
  grovesProfile_injective (grovesProfile_reportedType _)

/-- The choice rule on `P` of a choice function `f : ℝᴺ → C` (through `P ≅ ℝᴺ`). -/
def grovesRule (f : (ι → ℝ) → GrovesOutcome ι) : ChoiceRule ι (GrovesOutcome ι) :=
  fun p => {c | ∃ θ, p = grovesProfile θ ∧ c = f θ}

/-- At `≿(θ)` the rule of `f` selects `{f(θ)}`. -/
theorem grovesRule_apply (f : (ι → ℝ) → GrovesOutcome ι) (θ : ι → ℝ) :
    grovesRule f (grovesProfile θ) = {f θ} := by
  ext c
  constructor
  · rintro ⟨θ', h1, rfl⟩
    rw [grovesProfile_injective h1]
    rfl
  · intro hc
    exact ⟨θ, rfl, hc⟩

/-- The rule of `f` is a choice function on `P` (O&R, §10.2, p. 178). -/
theorem grovesRule_isChoiceFunction (f : (ι → ℝ) → GrovesOutcome ι) :
    IsChoiceFunction (grovesProfiles ι) (grovesRule f) := by
  rintro p ⟨θ, rfl⟩
  exact ⟨f θ, grovesRule_apply f θ⟩

/-! ### The Groves mechanism (184.1) -/

/-- The project decision `x(a) = 1` iff `∑ᵢ aᵢ ≥ γ`. -/
noncomputable def grovesDecision [Fintype ι] (γ : ℝ) (a : ι → ℝ) : Bool := decide (γ ≤ ∑ i, a i)

/-- `∑_{i ∈ N \ {j}} aᵢ`. -/
def othersSum [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, a i

/-- The Groves payments (184.1): `mⱼ(a) = x(a)(γ − ∑_{i≠j} aᵢ) + hⱼ(a)`. -/
noncomputable def grovesPayment [Fintype ι] [DecidableEq ι] (γ : ℝ) (h : ι → (ι → ℝ) → ℝ)
    (a : ι → ℝ) : ι → ℝ :=
  fun j => (if grovesDecision γ a then γ - othersSum a j else 0) + h j a

/-- The *Groves mechanism* (184.1) (O&R, p. 184): `Aᵢ = ℝ` and `g(a) = (x(a), m(a))`. -/
noncomputable def grovesForm [Fintype ι] [DecidableEq ι] (γ : ℝ) (h : ι → (ι → ℝ) → ℝ) :
    StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι) :=
  ⟨fun a => (grovesDecision γ a, grovesPayment γ h a)⟩

/-- The project is carried out iff the announcements sum to at least `γ`. -/
theorem grovesDecision_eq_true_iff [Fintype ι] (γ : ℝ) (a : ι → ℝ) :
    grovesDecision γ a = true ↔ γ ≤ ∑ i, a i :=
  decide_eq_true_iff

/-- `∑_{i≠j} aᵢ` does not depend on `aⱼ`. -/
theorem othersSum_update [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) (x : ℝ) :
    othersSum (update a j x) j = othersSum a j :=
  Finset.sum_congr rfl fun _ hi => update_of_ne (Finset.ne_of_mem_erase hi) x a

/-- `∑ᵢ aᵢ = aⱼ + ∑_{i≠j} aᵢ`. -/
theorem sum_eq_add_othersSum [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) :
    ∑ i, a i = a j + othersSum a j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

/-- Player `j`'s utility in the Groves mechanism, when the others play `b₋ⱼ` and `j` plays `x`:
`x(θ) (t − γ + ∑_{i≠j} bᵢ) − hⱼ(b₋ⱼ)` with `x = 1` iff `x + ∑_{i≠j} bᵢ ≥ γ`. -/
theorem grovesUtil_update [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι) (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t =
      (if γ ≤ x + othersSum b j then t - γ + othersSum b j else 0) - h j b := by
  have hs : ∑ i, update b j x i = x + othersSum b j := by
    rw [sum_eq_add_othersSum _ j, update_self, othersSum_update]
  simp only [grovesUtil, grovesForm, grovesPayment, grovesDecision, hs, othersSum_update,
    hh j b x, decide_eq_true_eq]
  split_ifs <;> ring

/-- **Claim** (O&R, §10.3, p. 184). In the Groves mechanism the payment of player `j` is
`hⱼ(a₋ⱼ)`, independent of his announcement, plus, if the project is carried out, the difference
between the cost and the sum of the others' announcements, which does not depend on `aⱼ`
either. -/
theorem claim_10_3_k [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (a : ι → ℝ) (j : ι) (x : ℝ) :
    ((grovesForm γ h).outcome (update a j x)).2 j =
      (if grovesDecision γ (update a j x) then γ - othersSum a j else 0) + h j a := by
  simp only [grovesForm, grovesPayment, othersSum_update, hh j a x]

/-- Player `i`'s relation in `≿(θ)` depends only on `θᵢ`. -/
theorem grovesProfile_apply_eq (θ : ι → ℝ) (i : ι) :
    grovesProfile θ i = MWG.MechanismDesign.inducedPref (Θ := fun _ => ℝ) grovesUtil i (θ i) :=
  rfl

/-- The others' sum of the profile with `v` at `k ≠ j` and `0` elsewhere is `v`. -/
theorem othersSum_single [Fintype ι] [DecidableEq ι] {j k : ι} (hk : k ≠ j) (v : ℝ) :
    othersSum (Pi.single k v) j = v := by
  have := sum_eq_add_othersSum (Pi.single k v) j
  rw [Finset.sum_pi_single', Pi.single_eq_of_ne hk.symm] at this
  simp only [Finset.mem_univ, ↓reduceIte, zero_add] at this
  exact this.symm

/-! ### Strategy-proofness and own-type truthful implementation -/

/-- A choice function `f : ℝᴺ → C` is *strategy-proof*: no player gains by announcing a value
`t` other than his own, whatever the others' values: `f(θ) ≿ⱼ f(θ₋ⱼ, t)` under `≿ⱼ(θⱼ)`. -/
def GrovesStrategyProof [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∀ θ j t, grovesUtil j (f (update θ j t)) (θ j) ≤ grovesUtil j (f θ) (θ j)

/-- `f` is *truthfully DSE-implementable with own-type announcements* (the reading of O&R,
pp. 183-185, inventory E4): some game form with actions `Aᵢ = ℝ` has, for every `θ`, the
truthful profile `a = θ` as a dominant strategy equilibrium of the game at `≿(θ)`, with outcome
`f(θ)`. -/
def OwnTypeTruthfullyDSE [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∃ G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι),
    ∀ θ, θ ∈ dseSet G (grovesProfile θ) ∧ G.outcome θ = f θ

/-- The payments of `f` have the Groves form of Proposition 184.2: there are `hⱼ` depending only
on `θ₋ⱼ` with `mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) + hⱼ(θ₋ⱼ)`. -/
def IsGrovesRule [Fintype ι] [DecidableEq ι] (γ : ℝ) (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
    ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ

/-- In the direct mechanism of a strategy-proof `f`, truth is a dominant strategy equilibrium. -/
theorem mem_dseSet_of_grovesStrategyProof [DecidableEq ι] {f : (ι → ℝ) → GrovesOutcome ι}
    (hf : GrovesStrategyProof f) (θ : ι → ℝ) :
    θ ∈ dseSet (⟨f⟩ : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)) (grovesProfile θ) := by
  rw [mem_dseSet_iff_update]
  intro j b x
  have := hf (update b j (θ j)) j x
  rw [update_idem, update_self] at this
  exact this

/-- Own-type truthful DSE-implementability is strategy-proofness. -/
theorem ownTypeTruthfullyDSE_iff [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) :
    OwnTypeTruthfullyDSE f ↔ GrovesStrategyProof f := by
  constructor
  · rintro ⟨G, hG⟩ θ j t
    have hGf : G.outcome = f := funext fun θ => (hG θ).2
    have := (mem_dseSet_iff_update _ _ _).1 (hG θ).1 j θ t
    rw [hGf, update_eq_self] at this
    exact this
  · intro hf
    exact ⟨⟨f⟩, fun θ => ⟨mem_dseSet_of_grovesStrategyProof hf θ, rfl⟩⟩

/-! ### The MWG encoding (MWG, §23.C) -/

/-- MWG valuations for the O&R environment: `vᵢ(1, θᵢ) = θᵢ − γ/n`, `vᵢ(0, θᵢ) = 0`. -/
noncomputable def grovesVal [Fintype ι] (γ : ℝ) (_i : ι) (k : Bool) (θi : ℝ) : ℝ :=
  if k then θi - γ / Fintype.card ι else 0

/-- The O&R outcome `(x, m)` as the MWG alternative `(k, t)` with `tᵢ = x γ/n − mᵢ`. -/
noncomputable def grovesEncode [Fintype ι] (γ : ℝ) (c : GrovesOutcome ι) : Bool × (ι → ℝ) :=
  (c.1, fun i => (if c.1 then γ / Fintype.card ι else 0) - c.2 i)

/-- Under the encoding, MWG's quasilinear utility is O&R's `θᵢx − mᵢ`. -/
theorem qlU_grovesEncode [Fintype ι] (γ : ℝ) (i : ι) (c : GrovesOutcome ι) (t : ℝ) :
    MWG.MechanismDesign.qlU (Θ := fun _ => ℝ) (grovesVal γ) 0 i (grovesEncode γ c) t =
      grovesUtil i c t := by
  rcases c with ⟨x, m⟩
  cases x <;> simp [MWG.MechanismDesign.qlU, grovesVal, grovesEncode, grovesUtil]

/-- The total MWG valuation of a project decision: `x(∑ᵢ θᵢ − γ)`. -/
theorem sum_grovesVal [Fintype ι] [Nonempty ι] (γ : ℝ) (k : Bool) (θ : ι → ℝ) :
    ∑ i, grovesVal γ i k (θ i) = if k then ∑ i, θ i - γ else 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  cases k
  · simp [grovesVal]
  · simp [grovesVal, Finset.sum_sub_distrib]
    field_simp

/-- The others' MWG valuation: `x(∑_{i≠j} θᵢ − γ + γ/n)`. -/
theorem sum_erase_grovesVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) (k : Bool)
    (θ : ι → ℝ) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, grovesVal γ i k (θ i) =
      if k then othersSum θ j - γ + γ / Fintype.card ι else 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ((Finset.univ.erase j).card : ℝ) = Fintype.card ι - 1 := by
    have := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  cases k
  · simp [grovesVal]
  · simp only [grovesVal, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      othersSum, hc]
    field_simp
    ring

/-- **(23.C.7)** for the encoding: O&R's project rule `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is efficient. -/
theorem grovesVal_efficient [Fintype ι] [Nonempty ι] (γ : ℝ) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
      (grovesDecision γ) := by
  intro θ k'
  rw [sum_grovesVal, sum_grovesVal]
  simp only [grovesDecision, decide_eq_true_eq]
  split_ifs <;> linarith

/-- The Groves payments (184.1) are MWG's Groves transfers (23.C.8) with `hᵢ^{MWG} = −hᵢ`. -/
theorem grovesTransfer_eq [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (h : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) :
    MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
        (grovesDecision γ) (fun i a => -h i a) a =
      (grovesEncode γ ((grovesForm γ h).outcome a)).2 := by
  funext j
  simp only [MWG.MechanismDesign.grovesTransfer, sum_erase_grovesVal, grovesEncode, grovesForm,
    grovesPayment]
  by_cases hd : grovesDecision γ a = true
  · simp only [hd, ↓reduceIte]
    ring
  · simp only [hd, ↓reduceIte, Bool.false_eq_true]
    ring

/-- **Proposition 184.2** (O&R, p. 184), MWG form. Under the encoding, O&R's project rule is
efficient (23.C.7) and the Groves mechanism (184.1) is MWG's Groves mechanism (23.C.8) (with
`hᵢ^{MWG} = −hᵢ`), so by MWG's Proposition 23.C.4 it is strategy-proof. -/
theorem proposition_184_2_mwg [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
      (grovesDecision γ) ∧
      (∀ a, (grovesDecision γ a, MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ)
        (grovesVal (ι := ι) γ) (grovesDecision γ) (fun i a => -h i a) a) =
          grovesEncode γ ((grovesForm γ h).outcome a)) ∧
      MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ)
        (MWG.MechanismDesign.qlU (grovesVal γ) 0)
        (fun a => grovesEncode γ ((grovesForm γ h).outcome a)) := by
  have he : ∀ a, (grovesDecision γ a, MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ)
      (grovesVal (ι := ι) γ) (grovesDecision γ) (fun i a => -h i a) a) =
        grovesEncode γ ((grovesForm γ h).outcome a) :=
    fun a => Prod.ext rfl (grovesTransfer_eq γ h a)
  have hh' : MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ) fun i a => -h i a := by
    intro i θ x
    simp only [hh i θ x]
  refine ⟨grovesVal_efficient γ, he, ?_⟩
  have := MWG.MechanismDesign.proposition_23_C_4 (Θ := fun _ => ℝ) 0 (grovesVal_efficient γ) hh'
  simp only [he] at this
  exact this

/-- O&R strategy-proofness is MWG strategy-proofness (Definition 23.C.3) of the encoded rule. -/
theorem grovesStrategyProof_iff_mwg [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) :
    GrovesStrategyProof f ↔ MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ)
      (MWG.MechanismDesign.qlU (grovesVal γ) 0) (fun θ => grovesEncode γ (f θ)) := by
  simp only [GrovesStrategyProof, MWG.MechanismDesign.StrategyProof, qlU_grovesEncode]
  exact ⟨fun h i θ t => h θ i t, fun h θ i t => h i θ t⟩

/-- The project decision of `f` is `x(θ)` iff it is `1` exactly when `∑ᵢ θᵢ ≥ γ`. -/
theorem grovesDecision_eq_of_iff [Fintype ι] {γ : ℝ} {f : (ι → ℝ) → GrovesOutcome ι}
    (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) (θ : ι → ℝ) : (f θ).1 = grovesDecision γ θ := by
  rw [Bool.eq_iff_iff, grovesDecision_eq_true_iff, hx]

/-- The Groves mechanism with the rule's own `hⱼ` has outcome `f(θ)` at the action profile `θ`. -/
theorem grovesForm_outcome_eq [Fintype ι] [DecidableEq ι] {γ : ℝ}
    {f : (ι → ℝ) → GrovesOutcome ι} (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    {h : ι → (ι → ℝ) → ℝ}
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    (grovesForm γ h).outcome = f := by
  funext θ
  have h1 := grovesDecision_eq_of_iff hx θ
  refine Prod.ext h1.symm (funext fun j => ?_)
  simp only [grovesForm, grovesPayment, hm θ j, h1]

/-- **Proposition 184.2** (O&R, p. 184; Groves). In the Clarke-Groves environment, let `f` have
`x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` and payments `mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) + hⱼ(θ₋ⱼ)`. Then `f` is
truthfully DSE-implemented by the Groves mechanism (184.1) (own-type announcements `Aᵢ = ℝ`):
for every `θ`, truth-telling `a = θ` is a dominant strategy equilibrium of the game at `≿(θ)`,
and its outcome is `f(θ)`. Obtained from MWG's Proposition 23.C.4 (`proposition_184_2_mwg`). -/
theorem proposition_184_2 [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    ∀ θ, θ ∈ dseSet (grovesForm γ h) (grovesProfile θ) ∧ (grovesForm γ h).outcome θ = f θ := by
  have hsp : GrovesStrategyProof (grovesForm γ h).outcome := by
    rw [grovesStrategyProof_iff_mwg γ]
    exact (proposition_184_2_mwg γ hh).2.2
  intro θ
  exact ⟨mem_dseSet_of_grovesStrategyProof hsp θ, congrFun (grovesForm_outcome_eq hx hm) θ⟩

/-- **Proposition 184.2** (O&R, p. 184), in the notation of `OwnTypeTruthfullyDSE`. -/
theorem proposition_184_2_ownType [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (hf : IsGrovesRule γ f) : OwnTypeTruthfullyDSE f := by
  obtain ⟨h, hh, hm⟩ := hf
  exact ⟨grovesForm γ h, proposition_184_2 γ f hx h hh hm⟩

/-- **Proposition 184.2** (O&R, p. 184), non-vacuity: for every `γ`, the outcome function `f` of
the Groves mechanism with `hⱼ = 0` satisfies all the hypotheses of Proposition 184.2 (so also the
hypotheses of Exercise 185.1 and of `claim_10_3_l` with `γ = 2`), and is truthfully
DSE-implementable with own-type announcements. -/
theorem proposition_184_2_instance [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) :
    MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ) (fun (_ : ι) (_ : ι → ℝ) => (0 : ℝ)) ∧
      (∀ θ, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 = true ↔ γ ≤ ∑ i, θ i) ∧
      (∀ θ j, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).2 j =
        (if ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 then γ - othersSum θ j else 0) + 0) ∧
      IsGrovesRule γ (grovesForm (ι := ι) γ fun _ _ => 0).outcome ∧
      OwnTypeTruthfullyDSE (grovesForm (ι := ι) γ fun _ _ => 0).outcome := by
  have hh : MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ)
      (fun (_ : ι) (_ : ι → ℝ) => (0 : ℝ)) := fun _ _ _ => rfl
  have hx : ∀ θ, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 = true ↔ γ ≤ ∑ i, θ i :=
    fun θ => grovesDecision_eq_true_iff γ θ
  have hm : ∀ θ j, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).2 j =
      (if ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 then γ - othersSum θ j else 0) + 0 :=
    fun _ _ => rfl
  exact ⟨hh, hx, hm, ⟨_, hh, hm⟩, proposition_184_2_ownType γ _ hx ⟨_, hh, hm⟩⟩

/-! ### The Tirole form (Tirole, Exercise 11.3) -/

/-- Tirole's valuations for the O&R environment: `gᵢ(1, θᵢ) = θᵢ`, `gᵢ(0, θᵢ) = 0`. -/
def grovesTIOVal (_i : ι) (d : Bool) (θi : ℝ) : ℝ := if d then θi else 0

/-- Tirole's cost of the decision: `C(1) = γ`, `C(0) = 0`. -/
def grovesTIOCost (γ : ℝ) (d : Bool) : ℝ := if d then γ else 0

/-- O&R's project rule is Tirole's optimal decision rule (maximises `∑ᵢ gᵢ(a, θᵢ) − C(a)`). -/
theorem grovesTIO_optimal [Fintype ι] (γ : ℝ) :
    TIO.GameTheoryManual.IsOptimalRule (grovesTIOVal (ι := ι)) (grovesTIOCost γ)
      (grovesDecision γ) := by
  intro θ a
  have hs : ∀ d : Bool, TIO.GameTheoryManual.grovesSurplus grovesTIOVal (grovesTIOCost γ) θ d =
      if d then ∑ i, θ i - γ else 0 := by
    intro d
    cases d <;> simp [TIO.GameTheoryManual.grovesSurplus, grovesTIOVal, grovesTIOCost]
  rw [hs, hs]
  simp only [grovesDecision, decide_eq_true_eq]
  split_ifs <;> linarith

/-- In the Groves mechanism, player `j`'s utility against `b₋ⱼ` is Tirole's Groves utility
with the constant `Kⱼ = −hⱼ(b₋ⱼ)`. -/
theorem grovesUtil_eq_grovesUtility [Fintype ι] [DecidableEq ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι)
    (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t =
      TIO.GameTheoryManual.grovesUtility grovesTIOVal (grovesTIOCost γ) (grovesDecision γ)
        (fun i => -h i b) j t (update b j x) := by
  have hd : grovesDecision γ (update b j x) = decide (γ ≤ x + othersSum b j) := by
    rw [grovesDecision, sum_eq_add_othersSum _ j, update_self, othersSum_update]
  have hs : ∀ d : Bool, ∑ i ∈ Finset.univ.erase j, grovesTIOVal i d (update b j x i) =
      if d then othersSum b j else 0 := by
    intro d
    cases d
    · simp [grovesTIOVal]
    · exact othersSum_update b j x
  rw [grovesUtil_update γ hh, TIO.GameTheoryManual.grovesUtility,
    TIO.GameTheoryManual.grovesTransfer, hs, hd]
  simp only [grovesTIOVal, grovesTIOCost, decide_eq_true_eq]
  split_ifs <;> ring

/-- **Proposition 184.2** (O&R, p. 184), Tirole form: by Tirole's Exercise 11.3 (ii), whatever
the others announce, announcing his value `t` is at least as good for player `j` as any other
announcement `x` (the three-case argument of O&R's proof). -/
theorem proposition_184_2_tio [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι) (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t ≤
      grovesUtil j ((grovesForm γ h).outcome (update b j t)) t := by
  rw [grovesUtil_eq_grovesUtility γ hh, grovesUtil_eq_grovesUtility γ hh]
  exact TIO.GameTheoryManual.exercise_11_3_ii _ _ (grovesTIO_optimal γ) _ j t b x

/-! ### Proposition 184.2 in the senses of Definitions 179.1 and 179.2 -/

/-- In the Groves mechanism, truth is the only dominant action when there are at least two
players: an announcement `aⱼ ≠ θⱼ` is strictly worse than `θⱼ` when the others' announcements
sum to `γ − (aⱼ + θⱼ)/2`. -/
theorem grovesForm_dseSet_eq [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) (θ a : ι → ℝ)
    (ha : a ∈ dseSet (grovesForm γ h) (grovesProfile θ)) : a = θ := by
  funext j
  by_contra hne
  obtain ⟨k, hk⟩ := exists_ne j
  have hdom := (mem_dseSet_iff_update _ _ _).1 ha j (Pi.single k (γ - (a j + θ j) / 2)) (θ j)
  rw [grovesProfile_apply, grovesUtil_update γ hh, grovesUtil_update γ hh,
    othersSum_single hk] at hdom
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : ¬γ ≤ a j + (γ - (a j + θ j) / 2) := by linarith
    have h2 : γ ≤ θ j + (γ - (a j + θ j) / 2) := by linarith
    simp only [h1, h2, ↓reduceIte] at hdom
    linarith
  · have h1 : γ ≤ a j + (γ - (a j + θ j) / 2) := by linarith
    have h2 : ¬γ ≤ θ j + (γ - (a j + θ j) / 2) := by linarith
    simp only [h1, h2, ↓reduceIte] at hdom
    linarith

/-- **Proposition 184.2** (O&R, p. 184), in the sense of Definition 179.1: with at least two
players the Groves mechanism DSE-implements `f` on `P` (its only dominant strategy equilibrium at
`≿(θ)` is truth-telling, with outcome `f(θ)`), so `f` is DSE-implementable. -/
theorem proposition_184_2_dse_implements [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    SImplements dse (grovesProfiles ι) (grovesForm γ h) (grovesRule f) ∧
      SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) := by
  have hP := proposition_184_2 γ f hx h hh hm
  have hI : SImplements dse (grovesProfiles ι) (grovesForm γ h) (grovesRule f) := by
    rintro p ⟨θ, rfl⟩
    rw [grovesRule_apply]
    ext c
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [grovesForm_dseSet_eq γ hh θ a ha]
      exact (hP θ).2
    · intro hc
      exact ⟨θ, (hP θ).1, (hP θ).2.trans hc.symm⟩
  exact ⟨hI, _, grovesForm γ h, Set.mem_univ _, hI⟩

/-- The game form with actions `Aᵢ = P` in which the outcome is that of the own-type game form
`G` at the values the players report *about themselves*. -/
noncomputable def selfReportForm (G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)) :
    StrategicGameForm (fun _ : ι => grovesProfiles ι) (GrovesOutcome ι) :=
  ⟨fun r => G.outcome fun i => reportedType (r i) i⟩

/-- Own-type truthful implementation gives literal truthful implementation (Definition 179.2,
actions `Aᵢ = P`) through self-reports. -/
theorem truthfullySImplements_selfReportForm
    {G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)} {f : (ι → ℝ) → GrovesOutcome ι}
    (hG : ∀ θ, θ ∈ dseSet G (grovesProfile θ) ∧ G.outcome θ = f θ) :
    TruthfullySImplements dse (grovesProfiles ι) (selfReportForm G) (grovesRule f) := by
  intro p hp
  obtain ⟨θ, rfl⟩ := id hp
  have hτ : ∀ q : grovesProfiles ι, q.1 = grovesProfile θ → reportedType q = θ :=
    fun q hq => grovesProfile_injective ((grovesProfile_reportedType q).trans hq)
  refine ⟨fun i c b hcb hc => ?_, ?_⟩
  · have hci : reportedType (c i) i = θ i := by rw [hτ (c i) (by rw [hc]; rfl)]
    have hob : others (fun k => reportedType (c k) k) i =
        others (fun k => reportedType (b k) k) i := by
      funext k
      have := congrFun hcb k
      simp only [others_apply] at this ⊢
      rw [this]
    have := (hG fun k => reportedType (c k) k).1 i _ _ hob rfl
    rw [grovesProfile_apply] at this
    simp only [hci] at this
    exact this
  · rw [grovesRule_apply]
    have : (selfReportForm G).outcome (truthProfile (grovesProfiles ι) (grovesProfile θ) hp) =
        G.outcome θ := by
      simp only [selfReportForm, truthProfile]
      rw [reportedType_grovesProfile θ hp]
    rw [this, (hG θ).2]
    rfl

/-- **Proposition 184.2** (O&R, p. 184), in the literal sense of Definition 179.2 (actions
`Aᵢ = P`, players report whole profiles): the game form in which the Groves outcome is computed
from each player's report about himself truthfully DSE-implements `f`. -/
theorem proposition_184_2_literal [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    TruthfullySImplements dse (grovesProfiles ι) (selfReportForm (grovesForm γ h)) (grovesRule f) ∧
      IsTruthfullyDSEImplementable (grovesProfiles ι) (grovesRule f) := by
  have := truthfullySImplements_selfReportForm (proposition_184_2 γ f hx h hh hm)
  exact ⟨this, _, Set.mem_univ _, this⟩

/-! ### Exercise 185.1 (Green-Laffont) -/

/-- Normalised MWG valuations on the extended types `(θᵢ, cᵢ) ∈ ℝ × ℝ`: `vᵢ(k, θᵢ) + cᵢ`. Every
valuation `Bool → ℝ` arises, as MWG's Proposition 23.C.5 requires. -/
noncomputable def grovesValExt [Fintype ι] (γ : ℝ) (i : ι) (k : Bool) (s : ℝ × ℝ) : ℝ :=
  grovesVal γ i k s.1 + s.2

/-- **Exercise 185.1** (O&R, p. 185; Green and Laffont), own-type reading. In the setting of
Proposition 184.2, if `f` with `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is truthfully DSE-implementable with
own-type announcements, then there are `hⱼ` depending only on `θ₋ⱼ` with
`mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) − hⱼ(θ₋ⱼ)`. Obtained from MWG's Proposition 23.C.5 on the
normalised type space `ℝ × ℝ` (`grovesValExt`). -/
theorem exercise_185_1 [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (hf : OwnTypeTruthfullyDSE f) :
    ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
      ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - h j θ := by
  have hsp := (ownTypeTruthfullyDSE_iff f).1 hf
  have hxd := grovesDecision_eq_of_iff hx
  have hfst : ∀ (θ : ι → ℝ × ℝ) i (s : ℝ × ℝ),
      (fun j => (update θ i s j).1) = update (fun j => (θ j).1) i s.1 := by
    intro θ i s
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  have hrich : ∀ (i : ι) (w : Bool → ℝ), ∃ s : ℝ × ℝ, ∀ k, grovesValExt γ i k s = w k := by
    intro i w
    refine ⟨(w true - w false + γ / Fintype.card ι, w false), fun k => ?_⟩
    cases k <;> simp [grovesValExt, grovesVal]
  have hk : MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ × ℝ) (grovesValExt (ι := ι) γ)
      (fun θ => grovesDecision γ fun j => (θ j).1) := by
    intro θ k'
    have e : ∀ k, ∑ i, grovesValExt γ i k (θ i) =
        ∑ i, grovesVal γ i k (θ i).1 + ∑ i, (θ i).2 := fun k => Finset.sum_add_distrib
    rw [e, e]
    linarith [grovesVal_efficient γ (fun j => (θ j).1) k']
  have e : ∀ (θ' : ι → ℝ × ℝ) i (s : ℝ × ℝ),
      MWG.MechanismDesign.qlU (grovesValExt (ι := ι) γ) 0 i (grovesDecision γ (fun j => (θ' j).1),
        (grovesEncode γ (f fun j => (θ' j).1)).2) s =
        grovesUtil i (f fun j => (θ' j).1) s.1 + s.2 := by
    intro θ' i s
    simp only [MWG.MechanismDesign.qlU, grovesValExt, grovesVal, grovesEncode, grovesUtil,
      ← hxd, Pi.zero_apply]
    split_ifs <;> ring
  have hSP : MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ × ℝ)
      (MWG.MechanismDesign.qlU (grovesValExt γ) 0)
      (fun θ => (grovesDecision γ (fun j => (θ j).1),
        (grovesEncode γ (f fun j => (θ j).1)).2)) := by
    intro i θ s
    have := hsp (fun j => (θ j).1) i s.1
    rw [← hfst] at this
    dsimp only
    rw [e, e]
    linarith
  obtain ⟨H, hH, ht⟩ := MWG.MechanismDesign.proposition_23_C_5 (Θ := fun _ => ℝ × ℝ) 0 hrich hk hSP
  refine ⟨fun j θ => H j fun i => (θ i, 0), ?_, ?_⟩
  · intro j θ a
    have hemb : (fun i => (update θ j a i, (0 : ℝ))) =
        update (fun i => (θ i, (0 : ℝ))) j (a, 0) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    change H j (fun i => (update θ j a i, 0)) = H j fun i => (θ i, 0)
    rw [hemb, hH]
  · intro θ j
    have := congrFun (ht fun i => (θ i, 0)) j
    simp only [MWG.MechanismDesign.grovesTransfer, grovesEncode, grovesValExt, add_zero] at this
    rw [sum_erase_grovesVal, ← hxd θ] at this
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    change (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - H j fun i => (θ i, 0)
    by_cases hb : (f θ).1 = true
    · simp only [hb, ↓reduceIte] at this ⊢
      linarith
    · simp only [hb, ↓reduceIte, Bool.false_eq_true] at this ⊢
      linarith

/-- The Groves form with `−hⱼ` (Exercise 185.1) is the Groves form with `+hⱼ` (Proposition
184.2): replace `hⱼ` by `−hⱼ`. -/
theorem isGrovesRule_iff_neg [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) :
    IsGrovesRule γ f ↔ ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
      ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - h j θ := by
  constructor
  · rintro ⟨h, hh, hm⟩
    refine ⟨fun j θ => -h j θ, fun i θ a => by simp only [hh i θ a], fun θ j => ?_⟩
    rw [hm θ j, sub_neg_eq_add]
  · rintro ⟨h, hh, hm⟩
    refine ⟨fun j θ => -h j θ, fun i θ a => by simp only [hh i θ a], fun θ j => ?_⟩
    rw [hm θ j, sub_eq_add_neg]

/-! ### The claims of pp. 183-185 -/

/-- A game form that DSE-implements `f` on `P` (Definition 179.1) makes `f` strategy-proof:
combine a dominant action of `j` at `θ` with dominant actions of the others at `(θ₋ⱼ, t)`. -/
theorem grovesStrategyProof_of_sImplements [DecidableEq ι] {B : ι → Type w}
    {G : StrategicGameForm B (GrovesOutcome ι)} {f : (ι → ℝ) → GrovesOutcome ι}
    (hG : SImplements dse (grovesProfiles ι) G (grovesRule f)) : GrovesStrategyProof f := by
  have himg : ∀ θ, G.outcome '' dseSet G (grovesProfile θ) = {f θ} := by
    intro θ
    rw [← grovesRule_apply]
    exact hG _ ⟨θ, rfl⟩
  intro θ j t
  obtain ⟨a, ha, -⟩ : f θ ∈ G.outcome '' dseSet G (grovesProfile θ) := by
    rw [himg]
    rfl
  obtain ⟨a', ha', haf'⟩ : f (update θ j t) ∈
      G.outcome '' dseSet G (grovesProfile (update θ j t)) := by
    rw [himg]
    rfl
  have hb : update a' j (a j) ∈ dseSet G (grovesProfile θ) := by
    intro i c b hcb hc
    by_cases hij : i = j
    · subst hij
      exact ha i c b hcb (by rw [hc, update_self])
    · have := ha' i c b hcb (by rw [hc, update_of_ne hij])
      rw [grovesProfile_apply_eq, update_of_ne hij, ← grovesProfile_apply_eq] at this
      exact this
  have hbo : G.outcome (update a' j (a j)) = f θ := by
    have h2 : G.outcome (update a' j (a j)) ∈ G.outcome '' dseSet G (grovesProfile θ) :=
      ⟨_, hb, rfl⟩
    rw [himg] at h2
    exact h2
  have := ha j (update a' j (a j)) a' (others_update a' j (a j)) (update_self j (a j) a')
  rw [hbo, haf'] at this
  exact this

/-- **Claim** (O&R, §10.3, p. 183). Not every `f` with `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is
DSE-implementable; such an `f` is truthfully DSE-implementable (own-type reading) iff its
payments have the Groves form (Proposition 184.2 and Exercise 185.1). With at least two players
this is also equivalent to DSE-implementability in the sense of Definition 179.1, and the rule
with no payments, `f(θ) = (x(θ), 0)`, is not DSE-implementable. -/
theorem claim_10_3_j [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ) :
    (∀ f : (ι → ℝ) → GrovesOutcome ι, (∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) →
      (OwnTypeTruthfullyDSE f ↔ IsGrovesRule γ f) ∧
        (SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) ↔
          IsGrovesRule γ f)) ∧
      ¬SImplementable.{u, u, w} dse allGameForms (grovesProfiles ι)
        (grovesRule fun θ => (grovesDecision γ θ, 0)) := by
  have hGL : ∀ f : (ι → ℝ) → GrovesOutcome ι, (∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) →
      GrovesStrategyProof f → IsGrovesRule γ f := fun f hx hsp =>
    (isGrovesRule_iff_neg γ f).2
      (exercise_185_1 γ f hx ((ownTypeTruthfullyDSE_iff f).2 hsp))
  have hDSE : ∀ f : (ι → ℝ) → GrovesOutcome ι,
      SImplementable.{u, u, w} dse allGameForms (grovesProfiles ι) (grovesRule f) →
        GrovesStrategyProof f := by
    rintro f ⟨B, G, -, hG⟩
    exact grovesStrategyProof_of_sImplements hG
  have hDSE0 : ∀ f : (ι → ℝ) → GrovesOutcome ι,
      SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) →
        GrovesStrategyProof f := by
    rintro f ⟨B, G, -, hG⟩
    exact grovesStrategyProof_of_sImplements hG
  refine ⟨fun f hx => ⟨⟨fun hf => hGL f hx ((ownTypeTruthfullyDSE_iff f).1 hf),
    proposition_184_2_ownType γ f hx⟩, ⟨fun hf => hGL f hx (hDSE0 f hf), ?_⟩⟩, ?_⟩
  · rintro ⟨h, hh, hm⟩
    exact (proposition_184_2_dse_implements γ f hx h hh hm).2
  · intro hf
    have hx0 : ∀ θ : ι → ℝ, ((grovesDecision γ θ, (0 : ι → ℝ)) : GrovesOutcome ι).1 = true ↔
        γ ≤ ∑ i, θ i := fun θ => grovesDecision_eq_true_iff γ θ
    obtain ⟨h, hh, hm⟩ := hGL _ hx0 (hDSE _ hf)
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    obtain ⟨k, hk⟩ := exists_ne j
    have hval : ∀ t : ℝ,
        (if γ ≤ t + (γ - 1) then (1 : ℝ) else 0) + h j (Pi.single k (γ - 1)) = 0 := by
      intro t
      have := hm (update (Pi.single k (γ - 1)) j t) j
      simp only [Pi.zero_apply, othersSum_update, othersSum_single hk, hh j] at this
      rw [grovesDecision, sum_eq_add_othersSum _ j, update_self, othersSum_update,
        othersSum_single hk] at this
      by_cases ht : γ ≤ t + (γ - 1)
      · simp only [ht, decide_true, ↓reduceIte] at this ⊢
        linarith
      · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at this ⊢
        linarith
    have h1 := hval 1
    have h0 := hval 0
    simp only [show γ ≤ 1 + (γ - 1) by linarith, show ¬γ ≤ 0 + (γ - 1) by linarith,
      ↓reduceIte] at h1 h0
    linarith

/-- **Claim** (O&R, §10.3, p. 185). The Groves mechanism (184.1) does not Nash-implement a choice
function satisfying the conditions of Proposition 184.2: with `γ = 2`, two players and
`θ = (1, 1)`, both the truthful profile `(1, 1)` and the profile `(0, 0)` are Nash equilibria,
and at `(0, 0)` the project is not carried out although `f` requires it (`θ₁ + θ₂ = 2 ≥ γ`). -/
theorem claim_10_3_l (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (f : (Fin 2 → ℝ) → GrovesOutcome (Fin 2)) (hx : ∀ θ, (f θ).1 = true ↔ 2 ≤ ∑ i, θ i) :
    (fun _ => 1) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) ∧
      (fun _ => 0) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) ∧
      ((grovesForm 2 h).outcome fun _ => 0).1 = false ∧ (f fun _ => 1).1 = true ∧
      ¬SImplements nash (grovesProfiles (Fin 2)) (grovesForm 2 h) (grovesRule f) := by
  have hT : (fun _ => (1 : ℝ)) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) := by
    have hsp : GrovesStrategyProof (grovesForm (2 : ℝ) h).outcome := by
      rw [grovesStrategyProof_iff_mwg 2]
      exact (proposition_184_2_mwg 2 hh).2.2
    exact dseSet_subset_nashSet _ _ (mem_dseSet_of_grovesStrategyProof hsp _)
  have hZ : (fun _ => (0 : ℝ)) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) := by
    rw [mem_nashSet_iff_update]
    intro i x
    rw [grovesProfile_apply]
    have e0 := grovesUtil_update 2 hh (fun _ => 0) i 0 1
    rw [update_eq_self_iff.2 rfl] at e0
    rw [grovesUtil_update 2 hh, e0]
    have hs : othersSum (fun _ : Fin 2 => (0 : ℝ)) i = 0 := by simp [othersSum]
    rw [hs]
    split_ifs <;> linarith
  have hZo : ((grovesForm 2 h).outcome fun _ => 0).1 = false := by
    simp [grovesForm, grovesDecision]
  have hf1 : (f fun _ => 1).1 = true := by
    rw [hx]
    simp only [Fin.sum_univ_two]
    norm_num
  refine ⟨hT, hZ, hZo, hf1, fun hI => ?_⟩
  have := hI _ ⟨fun _ => 1, rfl⟩
  rw [grovesRule_apply] at this
  have hmem : (grovesForm 2 h).outcome (fun _ => 0) ∈
      (grovesForm (2 : ℝ) h).outcome '' nash _ (grovesForm 2 h) (grovesProfile fun _ => 1) :=
    ⟨_, hZ, rfl⟩
  rw [this, Set.mem_singleton_iff] at hmem
  rw [hmem, hf1] at hZo
  exact Bool.noConfusion hZo

/-! ### Exercise 185.1 under the literal Definition 179.2 -/

/-- Two players, `γ = 0`: the outcome when player 0 reports the value `s₀` for himself, player
1 reports `s₁` for himself and `e` for player 0. Player 0 pays the Groves amount plus `e`. -/
noncomputable def literalOutcome (s₀ s₁ e : ℝ) : GrovesOutcome (Fin 2) :=
  (decide (0 ≤ s₀ + s₁), ![(if 0 ≤ s₀ + s₁ then -s₁ else 0) + e, if 0 ≤ s₀ + s₁ then -s₀ else 0])

/-- The game form with actions `Aᵢ = P` built from `literalOutcome`: player 0's charge `e` is
computed from player 1's report about player 0. -/
noncomputable def literalForm :
    StrategicGameForm (fun _ : Fin 2 => grovesProfiles (Fin 2)) (GrovesOutcome (Fin 2)) :=
  ⟨fun r => literalOutcome (reportedType (r 0) 0) (reportedType (r 1) 1) (reportedType (r 1) 0)⟩

/-- The choice function it implements truthfully: `m₀(θ) = x(θ)(0 − θ₁) + θ₀`. -/
noncomputable def literalRule (θ : Fin 2 → ℝ) : GrovesOutcome (Fin 2) :=
  literalOutcome (θ 0) (θ 1) (θ 0)

/-- Player 0's utility in `literalOutcome`. -/
theorem grovesUtil_literalOutcome_zero (s₀ s₁ e t : ℝ) :
    grovesUtil 0 (literalOutcome s₀ s₁ e) t = (if 0 ≤ s₀ + s₁ then t + s₁ else 0) - e := by
  simp only [grovesUtil, literalOutcome, decide_eq_true_eq, Matrix.cons_val_zero]
  split_ifs <;> ring

/-- Player 1's utility in `literalOutcome`. -/
theorem grovesUtil_literalOutcome_one (s₀ s₁ e t : ℝ) :
    grovesUtil 1 (literalOutcome s₀ s₁ e) t = if 0 ≤ s₀ + s₁ then t + s₀ else 0 := by
  simp only [grovesUtil, literalOutcome, decide_eq_true_eq, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  split_ifs <;> ring

/-- `literalRule` has no Groves payments for player 0. -/
theorem literalRule_not_groves (g : (Fin 2 → ℝ) → ℝ) (hg : ∀ θ a, g (update θ 0 a) = g θ)
    (hm : ∀ θ, (literalRule θ).2 0 =
      (if (literalRule θ).1 then 0 - othersSum θ 0 else 0) + g θ) : False := by
  have hs : othersSum (fun _ : Fin 2 => (0 : ℝ)) 0 = 0 := by simp [othersSum]
  have h0 := hm fun _ => 0
  have h1 := hm (update (fun _ => 0) 0 1)
  rw [othersSum_update, hs, hg] at h1
  simp only [literalRule, literalOutcome, Matrix.cons_val_zero, hs] at h0 h1
  simp at h0 h1
  linarith

/-- **Exercise 185.1** (O&R, p. 185) under the literal Definition 179.2 (actions `Aᵢ = P`):
FALSE. With two players and `γ = 0`, `literalRule` has `x(θ) = 1` iff `θ₀ + θ₁ ≥ 0` and is
truthfully DSE-implemented by `literalForm` in the sense of Definition 179.2, but its payments
have the Groves form neither with `+hⱼ` nor with `−hⱼ`. -/
theorem exercise_185_1_printed_false :
    (∀ θ : Fin 2 → ℝ, (literalRule θ).1 = true ↔ (0 : ℝ) ≤ ∑ i, θ i) ∧
      TruthfullySImplements dse (grovesProfiles (Fin 2)) literalForm (grovesRule literalRule) ∧
      IsTruthfullyDSEImplementable (grovesProfiles (Fin 2)) (grovesRule literalRule) ∧
      ¬IsGrovesRule 0 literalRule ∧
      ¬∃ h : Fin 2 → (Fin 2 → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
        ∀ θ j, (literalRule θ).2 j = (if (literalRule θ).1 then 0 - othersSum θ j else 0) -
          h j θ := by
  have hx : ∀ θ : Fin 2 → ℝ, (literalRule θ).1 = true ↔ (0 : ℝ) ≤ ∑ i, θ i := by
    intro θ
    simp [literalRule, literalOutcome, Fin.sum_univ_two]
  have hT : TruthfullySImplements dse (grovesProfiles (Fin 2)) literalForm
      (grovesRule literalRule) := by
    intro p hp
    obtain ⟨θ, rfl⟩ := id hp
    have hτ : ∀ q : grovesProfiles (Fin 2), q.1 = grovesProfile θ → reportedType q = θ :=
      fun q hq => grovesProfile_injective ((grovesProfile_reportedType q).trans hq)
    refine ⟨fun i c b hcb hc => ?_, ?_⟩
    · have hci : reportedType (c i) = θ := hτ (c i) (by rw [hc]; rfl)
      rw [grovesProfile_apply]
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · have h1 : c 1 = b 1 := congrFun hcb ⟨1, by decide⟩
        simp only [literalForm, grovesUtil_literalOutcome_zero, hci, h1]
        split_ifs <;> linarith
      · have h0 : c 0 = b 0 := congrFun hcb ⟨0, by decide⟩
        simp only [literalForm, grovesUtil_literalOutcome_one, hci, h0]
        split_ifs <;> linarith
    · rw [grovesRule_apply]
      change literalOutcome _ _ _ = literalRule θ
      simp only [truthProfile]
      rw [reportedType_grovesProfile θ hp]
      rfl
  refine ⟨hx, hT, ⟨literalForm, Set.mem_univ _, hT⟩, ?_, ?_⟩
  · rintro ⟨h, hh, hm⟩
    exact literalRule_not_groves (h 0) (hh 0) fun θ => hm θ 0
  · rintro ⟨h, hh, hm⟩
    refine literalRule_not_groves (fun θ => -h 0 θ) (fun θ a => by simp only [hh 0 θ a])
      fun θ => ?_
    rw [hm θ 0, sub_eq_add_neg]

end OR.Implementation
