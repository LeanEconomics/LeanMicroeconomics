/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.MixedBehavioralExamples
import MWGSimultaneousMoveGames.Existence

/-!
# Nash equilibrium (O&R §11.5, pp. 216-217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.5. Throughout, the game form
is finite (`hfin`, a finite type of actions, `h0`), `T = F.toMWG hfin h0 u` is its MWG tree and
`u` are the payoffs (the expected-payoff representation of the preferences that Definition 200.1
requires): `mixedPayoff`, `behavPayoff` (MixedBehavioral.lean) are the expected payoffs of
mixed and behavioral profiles.

* **Claim 11.5.a** (definition): `IsMixedNE σ`, a profile of mixed strategies from which no
  player gains by deviating to another mixed strategy. `claim_11_5_a`: this is MWG's mixed Nash
  equilibrium (Definition 8.D.2) of the strategic form of the game (MWG's induced normal form,
  `mixedPayoff_eq_toNormalForm`), i.e. a Nash equilibrium of its mixed extension.
* **Claim 11.5.b**: for finite games, `σ` is a mixed equilibrium iff every pure strategy in the
  support of each `σᵢ` is a best response to `σ₋ᵢ` (`claim_11_5_b`, from MWG's
  `isBestResponse_iff_support`).
* **Claim 11.5.c** (definition): `IsBehavNE β`, Nash equilibrium in behavioral strategies.
* **Claim 11.5.d**: with perfect recall the two notions are equivalent: from a mixed equilibrium
  one obtains a behavioral equilibrium with outcome-equivalent strategies and the same outcome,
  and conversely (`claim_11_5_d`). The engine is `isMixedNE_iff_isBehavNE_of_weight`: profiles
  whose strategies give each player the same weights at every terminal history
  (Proposition 214.1, Claim 11.4.g) have the same outcome (`mixedOutcome_eq_behavOutcome`) and
  are equilibria together.
* Existence: every finite game has a mixed equilibrium (`exists_isMixedNE`, MWG Proposition
  8.D.2 through the bridge), and with perfect recall a behavioral one
  (`exists_isBehavNE_of_perfectRecall`).
* **Claims 11.5.e, 11.5.f** (Figure 214.1, imperfect recall): every mixed profile yields `0`, so
  every mixed profile is a mixed equilibrium (`claim_11_5_e`); the behavioral strategy `p`
  yields `p(1 - p)`, at most `1/4` with equality only at `p = 1/2`, which is the unique
  behavioral equilibrium; the pure strategy `a` is a mixed but not a behavioral equilibrium, and
  no mixed equilibrium has the payoff of a behavioral one (`claim_11_5_f`). The book's formula
  for the behavioral payoff has wrong weights (B4 correction, `fig214_1_behavPayoff`).
* **Claim 11.5.g** (pp. 216-217, extending subgame perfection to imperfect information requires
  beliefs at non-singleton information sets): verbal; Chapter 12.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A) [DecidableEq A] [Fintype A]
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-! ### Definitions (Claims 11.5.a, 11.5.c) -/

/-- **Claim** (O&R, §11.5, p. 216), definition. A *Nash equilibrium in mixed strategies*: a
profile `σ*` of mixed strategies such that `O(σ*₋ᵢ, σ*ᵢ) ≿ᵢ O(σ*₋ᵢ, σᵢ)` for every mixed
strategy `σᵢ` of every player `i` (the preferences represented by the expected payoffs). -/
def IsMixedNE [DecidableEq N] [Fintype N] (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    Prop :=
  (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) ∧
    ∀ i τ, MWG.NoncooperativeGames.IsMixedStrategy τ →
      F.mixedPayoff hfin h0 u (update σ i τ) i ≤ F.mixedPayoff hfin h0 u σ i

/-- **Claim** (O&R, §11.5, p. 216), definition. A *Nash equilibrium in behavioral strategies*,
defined analogously: a profile `β*` of behavioral strategies such that no player gains by
deviating to another behavioral strategy. -/
def IsBehavNE [DecidableEq N] (β : (j : N) → F.InfoSet j → A → ℝ) : Prop :=
  (∀ j, F.IsBehavioral j (β j)) ∧
    ∀ i β', F.IsBehavioral i β' →
      F.behavPayoff hfin h0 u (update β i β') i ≤ F.behavPayoff hfin h0 u β i

/-- **Claim** (O&R, §11.5, p. 216). A Nash equilibrium in mixed strategies of the extensive game
is (as before) a mixed Nash equilibrium of its strategic form: MWG's Definition 8.D.2 for the
induced normal form, equivalently a Nash equilibrium (Definition 8.D.1) of the mixed extension
`[N, {Δ(Sᵢ)}, {uᵢ}]`. -/
theorem claim_11_5_a [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    (F.IsMixedNE hfin h0 u σ ↔
      MWG.SimultaneousMoveGames.IsMixedNash (F.toMWG hfin h0 u).toNormalForm σ) ∧
    ∀ hσ : MWG.SimultaneousMoveGames.IsMixedProfile σ,
      (F.IsMixedNE hfin h0 u σ ↔ MWG.SimultaneousMoveGames.IsNashEquilibrium
        (F.toMWG hfin h0 u).toNormalForm.mixedExtensionGame fun i => ⟨σ i, hσ i⟩) := by
  have e : F.IsMixedNE hfin h0 u σ ↔
      MWG.SimultaneousMoveGames.IsMixedNash (F.toMWG hfin h0 u).toNormalForm σ := by
    simp only [IsMixedNE, MWG.SimultaneousMoveGames.IsMixedNash,
      MWG.SimultaneousMoveGames.IsMixedProfile, mixedPayoff_eq_toNormalForm]
  exact ⟨e, fun hσ => e.trans
    (MWG.SimultaneousMoveGames.isMixedNash_iff_mixedExtensionGame _ σ hσ)⟩

/-- **Claim** (O&R, §11.5, p. 216; cf. Definition 44.1). For finite games, a profile of mixed
strategies is a Nash equilibrium iff every pure strategy in the support of each player's mixed
strategy is a best response to the strategies of the other players (no mixed strategy does
better against `σ₋ᵢ`). -/
theorem claim_11_5_b [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    F.IsMixedNE hfin h0 u σ ↔ (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) ∧
      ∀ i t, 0 < σ i t → ∀ τ, MWG.NoncooperativeGames.IsMixedStrategy τ →
        F.mixedPayoff hfin h0 u (update σ i τ) i ≤
          F.mixedPayoff hfin h0 u (update σ i (MWG.NoncooperativeGames.pureMixed t)) i := by
  rw [(F.claim_11_5_a hfin h0 u σ).1, MWG.SimultaneousMoveGames.isMixedNash_iff_bestResponse]
  simp only [mixedPayoff_eq_toNormalForm]
  refine and_congr_right fun hσ => ⟨fun h i t ht τ hτ => ?_, fun h i => ?_⟩
  · have hb := (MWG.SimultaneousMoveGames.isBestResponse_iff_support _ i (hσ i) σ).mp (h i)
    exact MWG.SimultaneousMoveGames.mixedPayoff_le_of_pure_le _ σ i hτ i (hb t ht)
  · refine (MWG.SimultaneousMoveGames.isBestResponse_iff_support _ i (hσ i) σ).mpr
      fun t ht b => h i t ht _ (MWG.NoncooperativeGames.isMixedStrategy_pureMixed b)

/-! ### Outcomes from weights -/

/-- `O(β)(z) = π_c(z) · ∏ⱼ (j's own factor of β at z)`. -/
theorem behavOutcome_eq_prod [DecidableEq N] [Fintype N] (β : (j : N) → F.InfoSet j → A → ℝ)
    (z : List A) :
    F.behavOutcome hfin h0 u β z =
      F.chanceWeight hfin h0 u z * ∏ j, F.behavWeight hfin h0 u j (β j) z :=
  (F.toMWG hfin h0 u).reach_assemble_factor _ _

/-- A mixed and a behavioral profile whose strategies give every player the same weight at
every terminal history induce the same outcome. -/
theorem mixedOutcome_eq_behavOutcome [DecidableEq N] [Fintype N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z)
    {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z := by
  rw [(F.claim_11_4_c hfin h0 u σ).2.1, behavOutcome_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => h j z hz

/-- The same weights give the same expected payoffs. -/
theorem mixedPayoff_eq_behavPayoff [DecidableEq N] [Fintype N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) (i : N) :
    F.mixedPayoff hfin h0 u σ i = F.behavPayoff hfin h0 u β i := by
  unfold mixedPayoff behavPayoff
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [F.mixedOutcome_eq_behavOutcome hfin h0 u h ((F.mem_termSet hfin).mp hz)]

/-- Without absent-mindedness every behavioral strategy has a mixed strategy with the same
weights at the terminal histories (MWG `mixedOfBehavior`). -/
theorem exists_mixed_weight_eq [DecidableEq N] (hNA : F.NoAbsentMindedness) {i : N}
    {β : F.InfoSet i → A → ℝ} (hβ : F.IsBehavioral i β) :
    ∃ τ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy τ ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedWeight hfin h0 u τ z = F.behavWeight hfin h0 u i β z := by
  have hβ' := (F.isBehavioral_iff_toMWGBeh hfin h0 u β).mp hβ
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  refine ⟨(F.toMWG hfin h0 u).mixedOfBehavior (F.toMWGBeh hfin h0 u β),
    (F.toMWG hfin h0 u).isMixedStrategy_mixedOfBehavior hβ', fun z hz => ?_⟩
  exact (F.toMWG hfin h0 u).mixedWeight_mixedOfBehavior hNA' hβ' z.reverse
    ((F.toMWG hfin h0 u).mem_terminals.1 (F.reverse_mem_terminals hfin h0 u hz)).1

/-- With perfect recall every mixed strategy has a behavioral strategy with the same weights at
the histories (`behavOfMixed`, Proposition 214.1). -/
theorem exists_behav_weight_eq [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u σ z = F.behavWeight hfin h0 u i β z :=
  ⟨F.behavOfMixed hfin h0 u σ, (F.claim_11_4_j hfin h0 u hPR hσ).1,
    fun z hz => ((F.claim_11_4_k hfin h0 u hPR hσ).1 z hz.1).symm⟩

/-- The weight hypothesis survives replacing player `i`'s strategies by another pair with the
same weights. -/
theorem weight_update [DecidableEq N]
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) {i : N}
    {τ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β' : F.InfoSet i → A → ℝ}
    (hi : ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u τ z = F.behavWeight hfin h0 u i β' z) :
    ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (update σ i τ j) z =
        F.behavWeight hfin h0 u j (update β i β' j) z := by
  intro j z hz
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact hi z hz
  · simp only [update_of_ne hj]
    exact h j z hz

/-- With perfect recall, a mixed profile and a behavioral profile whose strategies give every
player the same weights at the terminal histories are Nash equilibria together. -/
theorem isMixedNE_iff_isBehavNE_of_weight [DecidableEq N] [Fintype N]
    (hPR : F.HasPerfectRecall)
    {σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ} {β : (j : N) → F.InfoSet j → A → ℝ}
    (hσ : ∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) (hβ : ∀ j, F.IsBehavioral j (β j))
    (h : ∀ j z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u (σ j) z = F.behavWeight hfin h0 u j (β j) z) :
    F.IsMixedNE hfin h0 u σ ↔ F.IsBehavNE hfin h0 u β := by
  refine ⟨fun hne => ⟨hβ, fun i β' hβ' => ?_⟩, fun hne => ⟨hσ, fun i τ hτ => ?_⟩⟩
  · obtain ⟨τ, hτ, hw⟩ := F.exists_mixed_weight_eq hfin h0 u
      (HasPerfectRecall.noAbsentMindedness F hPR) hβ'
    rw [← F.mixedPayoff_eq_behavPayoff hfin h0 u (F.weight_update hfin h0 u h hw),
      ← F.mixedPayoff_eq_behavPayoff hfin h0 u h]
    exact hne.2 i τ hτ
  · obtain ⟨β', hβ', hw⟩ := F.exists_behav_weight_eq hfin h0 u hPR hτ
    rw [F.mixedPayoff_eq_behavPayoff hfin h0 u (F.weight_update hfin h0 u h hw),
      F.mixedPayoff_eq_behavPayoff hfin h0 u h]
    exact hne.2 i β' hβ'

/-! ### Claim 11.5.d: the two notions agree under perfect recall -/

/-- **Claim** (O&R, §11.5, p. 216). Given Proposition 214.1 (and Claim 11.4.g), in a finite game
with perfect recall the two definitions of Nash equilibrium are equivalent: for every Nash
equilibrium in mixed strategies there is a Nash equilibrium in behavioral strategies whose
strategies are outcome-equivalent to it and which has the same outcome, and conversely. -/
theorem claim_11_5_d [DecidableEq N] [Fintype N] (hPR : F.HasPerfectRecall) :
    (∀ σ, F.IsMixedNE hfin h0 u σ → ∃ β, F.IsBehavNE hfin h0 u β ∧
      (∀ j, F.OutcomeEquivalent hfin h0 u j (σ j) (β j)) ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z) ∧
    (∀ β, F.IsBehavNE hfin h0 u β → ∃ σ, F.IsMixedNE hfin h0 u σ ∧
      (∀ j, F.OutcomeEquivalent hfin h0 u j (σ j) (β j)) ∧
      ∀ z, F.base.form.IsFiniteTerminal z →
        F.mixedOutcome hfin h0 u σ z = F.behavOutcome hfin h0 u β z) := by
  refine ⟨fun σ hne => ?_, fun β hne => ?_⟩
  · choose β hβ hw using fun j => F.exists_behav_weight_eq hfin h0 u hPR (hne.1 j)
    exact ⟨β, (F.isMixedNE_iff_isBehavNE_of_weight hfin h0 u hPR hne.1 hβ hw).mp hne,
      fun j => F.outcomeEquivalent_of_weight hfin h0 u (hw j),
      fun z hz => F.mixedOutcome_eq_behavOutcome hfin h0 u hw hz⟩
  · choose σ hσ hw using fun j => F.exists_mixed_weight_eq hfin h0 u
      (HasPerfectRecall.noAbsentMindedness F hPR) (hne.1 j)
    exact ⟨σ, (F.isMixedNE_iff_isBehavNE_of_weight hfin h0 u hPR hσ hne.1 hw).mpr hne,
      fun j => F.outcomeEquivalent_of_weight hfin h0 u (hw j),
      fun z hz => F.mixedOutcome_eq_behavOutcome hfin h0 u hw hz⟩

/-! ### Existence -/

/-- Every finite extensive game has a Nash equilibrium in mixed strategies (MWG Proposition
8.D.2 for its strategic form, through `claim_11_5_a`). -/
theorem exists_isMixedNE [DecidableEq N] [Fintype N] : ∃ σ, F.IsMixedNE hfin h0 u σ := by
  have : ∀ j, Nonempty ((F.toMWG hfin h0 u).PureStrategy j) :=
    fun j => ⟨F.toMWGStrategy hfin h0 u j (F.somePure j)⟩
  obtain ⟨σ, hσ⟩ := MWG.SimultaneousMoveGames.proposition_8_D_2 (F.toMWG hfin h0 u).toNormalForm
  exact ⟨σ, (F.claim_11_5_a hfin h0 u σ).1.mpr hσ⟩

/-- Every finite extensive game with perfect recall has a Nash equilibrium in behavioral
strategies (`exists_isMixedNE` and `claim_11_5_d`). -/
theorem exists_isBehavNE_of_perfectRecall [DecidableEq N] [Finite N]
    (hPR : F.HasPerfectRecall) : ∃ β, F.IsBehavNE hfin h0 u β := by
  have := Fintype.ofFinite N
  obtain ⟨σ, hσ⟩ := F.exists_isMixedNE hfin h0 u
  obtain ⟨β, hβ, -⟩ := (F.claim_11_5_d hfin h0 u hPR).1 σ hσ
  exact ⟨β, hβ⟩

end ImperfectGameForm

/-! ### Claims 11.5.e, 11.5.f: Figure 214.1 -/

/-- In Figure 214.1 every behavioral strategy is `fig214_1Beh p` for `p = β(a)`. -/
theorem fig214_1_beh_eq {β : fig214_1Form.InfoSet () → Fin 2 → ℝ}
    (hβ : fig214_1Form.IsBehavioral () β) :
    β = fig214_1Beh (β (fig214_1Form.infoOf fig214_1_hm0) 0) := by
  have hS : ∀ S : fig214_1Form.InfoSet (), S = fig214_1Form.infoOf fig214_1_hm0 := by
    rintro ⟨_, h, hm, rfl⟩
    rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
    · rfl
    · exact fig214_1_infoOf
  funext S a
  rw [hS S]
  have hsum := (hβ (fig214_1Form.infoOf fig214_1_hm0)).2.2
  rw [Fin.sum_univ_two] at hsum
  unfold fig214_1Beh
  fin_cases a
  · rfl
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    linarith

/-- The behavioral payoff in Figure 214.1 of any behavioral strategy: `p(1 - p)` for
`p = β(a)`. -/
theorem fig214_1_behavPayoff_of {β : fig214_1Form.InfoSet () → Fin 2 → ℝ}
    (hβ : fig214_1Form.IsBehavioral () β) :
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay (fun _ => β) () =
      β (fig214_1Form.infoOf fig214_1_hm0) 0 * (1 - β (fig214_1Form.infoOf fig214_1_hm0) 0) := by
  have e := fig214_1_beh_eq hβ
  rw [e]
  exact (fig214_1_behavPayoff _).2

/-- The profile updated at the single player is the new strategy. -/
theorem fig214_1_update {X : Unit → Type*} (x : (j : Unit) → X j) (y : X ()) :
    update x () y = fun _ => y :=
  funext fun j => by cases j; exact update_self _ _ _

/-- **Claim** (O&R, §11.5, p. 216). In the game of Figure 214.1 the player is indifferent among
all her mixed strategies, which yield her a payoff of `0`: every mixed profile yields `0` and
every profile of mixed strategies is a Nash equilibrium in mixed strategies. -/
theorem claim_11_5_e :
    (∀ σ, fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () = 0) ∧
    ∀ σ, (∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) →
      fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay σ :=
  ⟨fig214_1_mixedPayoff, fun σ hσ => ⟨hσ, fun i τ _ => by
    rw [fig214_1_mixedPayoff, fig214_1_mixedPayoff]⟩⟩

/-- **Claim** (O&R, §11.5, p. 216). In the game of Figure 214.1 (imperfect recall) the two
notions of equilibrium differ: the behavioral strategy assigning probability `p` to `a` yields
`p(1 - p)` (the book's displayed weights are corrected in `fig214_1_behavPayoff`), so the best
behavioral strategy has `p = 1/2` and yields `1/4`; the behavioral Nash equilibria are exactly
the behavioral strategies with `p = 1/2`; the pure strategy `a` (always `a`) is a Nash
equilibrium in mixed strategies but not in behavioral strategies; and no mixed equilibrium has
the payoff of a behavioral one. -/
theorem claim_11_5_f :
    (∀ p, fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Beh p) () = p * (1 - p)) ∧
    (∀ p : ℝ, p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2)) ∧
    (∀ β, fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay (fun _ => β) ↔
      fig214_1Form.IsBehavioral () β ∧ β (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 / 2) ∧
    fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => MWG.NoncooperativeGames.pureMixed
        (fig214_1Form.toMWGStrategy fig214_1_H_finite fig214_1_h0 fig214_1Pay () fig214_1PureA)) ∧
    ¬ fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Form.pureBehav fig214_1PureA) ∧
    ∀ σ β, fig214_1Form.IsMixedNE fig214_1_H_finite fig214_1_h0 fig214_1Pay σ →
      fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay β →
      fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () ≠
        fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay β () := by
  have hq : ∀ p : ℝ, p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2) := fun p =>
    ⟨by nlinarith [sq_nonneg (p - 1 / 2)], ⟨fun h => by nlinarith [sq_nonneg (p - 1 / 2)],
      fun h => by subst h; norm_num⟩⟩
  have half : fig214_1Form.IsBehavioral () (fig214_1Beh (1 / 2)) :=
    fig214_1Beh_isBehavioral (by norm_num) (by norm_num)
  have hNE : ∀ β, fig214_1Form.IsBehavNE fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => β) ↔
      fig214_1Form.IsBehavioral () β ∧ β (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 / 2 := by
    intro β
    constructor
    · rintro ⟨hβ, hdev⟩
      have hβ' := hβ ()
      refine ⟨hβ', ?_⟩
      have := hdev () _ half
      rw [fig214_1_update, fig214_1_behavPayoff_of half, fig214_1_behavPayoff_of hβ'] at this
      simp only [fig214_1Beh, ↓reduceIte] at this
      exact ((hq _).2).mp (le_antisymm ((hq _).1) (by linarith))
    · rintro ⟨hβ, hp⟩
      refine ⟨fun _ => hβ, fun i β' hβ' => ?_⟩
      cases i
      rw [fig214_1_update, fig214_1_behavPayoff_of hβ', fig214_1_behavPayoff_of hβ, hp]
      linarith [(hq (β' (fig214_1Form.infoOf fig214_1_hm0) 0)).1]
  refine ⟨fun p => (fig214_1_behavPayoff p).2, hq, hNE,
    (claim_11_5_e).2 _ fun _ => MWG.NoncooperativeGames.isMixedStrategy_pureMixed _,
    fun h => ?_, fun σ β _ hβ e => ?_⟩
  · have hβ := (hNE (fig214_1Form.pureBehav fig214_1PureA)).mp h
    have : (fig214_1Form.pureBehav fig214_1PureA) (fig214_1Form.infoOf fig214_1_hm0) 0 = 1 := by
      simp [ImperfectGameForm.pureBehav, fig214_1PureA]
    rw [this] at hβ
    norm_num at hβ
  · have hb : β = fun _ => β () := funext fun j => by cases j; rfl
    rw [hb] at hβ e
    obtain ⟨hβ', hp⟩ := (hNE _).mp hβ
    rw [(claim_11_5_e).1, fig214_1_behavPayoff_of hβ', hp] at e
    norm_num at e

end OR.ImperfectInformation
