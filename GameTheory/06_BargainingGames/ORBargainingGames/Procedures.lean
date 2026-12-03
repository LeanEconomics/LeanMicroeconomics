/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.Properties
import ORPerfectInformation.Extensions

/-!
# The importance of the procedure (O&R §7.4.1-7.4.2, pp. 127-128)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.1 "The Importance of the
Procedure" and §7.4.2 "Variants that Eliminate a Key Feature of the Model".

* **Exercise 127.1** (one proposer): `oneProposerForm`, `oneProposerGame` (player 1 makes every
  offer); `exercise_127_1_exists` (player 1 proposing `b¹`, player 2 accepting everything, is an
  SPE), `exercise_127_1_unique`, `exercise_127_1` (every SPE: immediate agreement on `b¹`;
  unique up to player 2's responses to proposals he finds indifferent to `D`). Proved under the
  standing hypotheses `RubinsteinHyp` of Proposition 122.1 (a continuous `δᵗ uᵢ` representation).
* **Simultaneous proposals** (claim, p. 127): `simProposalForm`, `simProposalGame` in project 05's
  `SimultaneousGameForm`, "compatible" read as "equal" (the book does not define it);
  `claim_7_4_d` (every agreement, in particular every efficient one, is an SPE outcome),
  `claim_7_4_d_efficient`.
* **Exercise 128.1** (pie divisible in units `ε = 1/m`, `Γ(ε)` = `gridGame`):
  `exercise_128_1_a` and `exercise_128_1_b` with the explicit threshold `δ ≥ 1 − ε` (every
  `(x, 0)`, resp. every outcome in `(X × T) ∪ {D}`, is an SPE outcome; [b] via first-deviator
  punishments `gridDevProfile`); `exercise_128_1_c_bounds` (if `ε < (1 − δ)²` every SPE agrees at
  once, each share within `ε/(1 − δ²)` of `Γ(0)`'s) and `exercise_128_1_c` (the `ε̄`-`η` form,
  `Γ(0)` = `linPieGame`, Example 125.1).

The verbal claims of §7.4.1-7.4.2 (the procedure matters; almost symmetric treatment; the key
feature; the dependence on the richness of `X`) are listed in the source map.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### §7.4.1: only player 1 makes offers (Exercise 127.1) -/

/-- The game form of the variant of O&R Exercise 127.1 (p. 127) in which player 1 makes all the
offers: the histories are those of the bargaining game of alternating offers (types I-IV,
`altOffersForm`), but player 1 (`0`) moves after every history of type I and player 2 (`1`)
after every history of type II. -/
def oneProposerForm (X : Type*) : ExtensiveGameForm (Fin 2) (X ⊕ Bool) where
  H := (altOffersForm X).H
  nil_mem := (altOffersForm X).nil_mem
  mem_of_append_mem := (altOffersForm X).mem_of_append_mem
  player h := if Even h.length then 0 else 1

theorem oneProposerForm_player_rounds (xs : List X) :
    (oneProposerForm X).player (rounds xs) = 0 := by
  simp [oneProposerForm]

theorem oneProposerForm_player_propose (xs : List X) (y : X) :
    (oneProposerForm X).player (rounds xs ++ [Sum.inl y]) = 1 := by
  simp [oneProposerForm]

/-- The extensive game of Exercise 127.1: the preferences `≿ᵢ` over `(X × T) ∪ {D}` of a
bargaining game of alternating offers `G`, with player 1 making every proposal. -/
def oneProposerGame [TopologicalSpace X] (G : AlternatingOffersGame X) :
    ExtensiveGame (Fin 2) (X ⊕ Bool) where
  form := oneProposerForm X
  pref i := consequencePref (fun z : (oneProposerForm X).Terminal => agreementOf z.1) (G.pref i)
  isPreference i := (claim_2_1_b _ (G.isBargainingPref i).isPreference).1

/-- A profile of the one-proposer game read as a profile of the game form of alternating offers
with the same actions after every history (the two forms have the same histories). Every
outcome computation for `altOffersForm` applies to it (`outcomeFrom_toAltProfile`). -/
def toAltProfile (s : Profile (oneProposerForm X).Strategy) :
    Profile (altOffersForm X).Strategy :=
  fun _ g => ⟨(oneProposerForm X).act s g.1 g.2.1, (oneProposerForm X).act_mem s g.1 g.2.1⟩

theorem act_toAltProfile (s : Profile (oneProposerForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : (altOffersForm X).IsNonterminal h) :
    (altOffersForm X).act (toAltProfile s) h hh = (oneProposerForm X).act s h hh :=
  rfl

/-- The two forms have the same histories, so a profile reaches the same terminal history from
every history in both. -/
theorem outcomeFrom_toAltProfile (s : Profile (oneProposerForm X).Strategy) (h : List (X ⊕ Bool))
    (hh : h ∈ (oneProposerForm X).H) :
    ((oneProposerForm X).outcomeFrom s h hh).1 =
      ((altOffersForm X).outcomeFrom (toAltProfile s) h hh).1 :=
  rfl

/-- Condition C1 makes every infinite history weakly worst in the one-proposer game, so the one
deviation property holds (as in Exercise 123.1). -/
theorem oneProposerGame_infiniteHistoriesWorst [TopologicalSpace X]
    (G : AlternatingOffersGame X) : InfiniteHistoriesWorst (oneProposerGame G) := by
  intro i z w x hx
  change G.pref i (agreementOf w.1) (agreementOf z.1)
  rw [hx, agreementOf_inr]
  rcases agreementOf w.1 with _ | ⟨y, k⟩
  · exact (G.isBargainingPref i).isPreference.refl _
  · exact (G.isBargainingPref i).agree_pref_disagree y k

/-- In a subgame perfect equilibrium of the one-proposer game, player 1 cannot gain by proposing
`y` after a history of type I. -/
theorem oneProposer_spe_propose_pref [TopologicalSpace X] {G : AlternatingOffersGame X}
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    G.pref 0 (cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  have h := hs.noProfitableOneDeviation (rounds xs) (isNonterminal_rounds_of xs y) (Sum.inl y)
    (rounds_propose_mem xs y)
  have hp : (oneProposerGame G).form.player (rounds xs) = 0 := oneProposerForm_player_rounds xs
  rw [hp] at h
  exact h

/-- In a subgame perfect equilibrium of the one-proposer game, player 2 cannot gain by changing
his response to a proposal. -/
theorem oneProposer_spe_respond_pref [TopologicalSpace X] {G : AlternatingOffersGame X}
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) (b : Bool) :
    G.pref 1 (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y, Sum.inr b])
        (rounds_respond_mem xs y b)) := by
  have hm : rounds xs ++ [Sum.inl y] ++ [Sum.inr b] ∈ (altOffersForm X).H := by
    simpa using rounds_respond_mem xs y b
  have h := hs.noProfitableOneDeviation (rounds xs ++ [Sum.inl y])
    (isNonterminal_rounds_propose xs y) (Sum.inr b) hm
  have hp : (oneProposerGame G).form.player (rounds xs ++ [Sum.inl y]) = 1 :=
    oneProposerForm_player_propose xs y
  rw [hp] at h
  have e : cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) hm =
      cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y, Sum.inr b])
        (rounds_respond_mem xs y b) :=
    cellFrom_congr _ (by simp) _ _
  rw [← e]
  exact h

open Classical in
/-- A sufficient condition for subgame perfection in the one-proposer game: player 2's rule is
`R`, the member of `(X × T) ∪ {D}` reached from every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property). -/
theorem oneProposer_isSubgamePerfect_of_cells [TopologicalSpace X] [Nonempty X]
    (G : AlternatingOffersGame X) (s : Profile (oneProposerForm X).Strategy)
    (R : List X → X → Prop) (V : List X → Option (X × ℕ))
    (hR : ∀ xs y, (oneProposerForm X).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs) = V xs)
    (hP : ∀ xs y, G.pref 0 (V xs) (if R xs y then some (y, xs.length) else V (xs ++ [y])))
    (hA : ∀ xs y, R xs y → G.pref 1 (some (y, xs.length)) (V (xs ++ [y])))
    (hB : ∀ xs y, ¬R xs y → G.pref 1 (V (xs ++ [y])) (some (y, xs.length))) :
    (oneProposerGame G).IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y])
      (rounds_propose_mem xs y) = if R xs y then some (y, xs.length) else V (xs ++ [y]) := by
    intro xs y
    rcases cellFrom_propose_cases (toAltProfile s) xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [act_toAltProfile, hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [act_toAltProfile, hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst _
    (oneProposerGame_infiniteHistoriesWorst G) s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref ((oneProposerForm X).player (rounds xs))
      (cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) ha)
    rw [oneProposerForm_player_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm X).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref ((oneProposerForm X).player (rounds xs ++ [Sum.inl y]))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [oneProposerForm_player_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref 1).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

/-- The profile of the one-proposer game given by "propose `p h` after a history `h` of type I,
respond `r h` after a history `h` of type II". -/
def oneProposerProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool) :
    Profile (oneProposerForm X).Strategy :=
  (oneProposerForm X).ofChoiceProfile (altChoice p r) fun _ hh => altChoice_mem p r hh

theorem act_oneProposerProfile (p : List (X ⊕ Bool) → X) (r : List (X ⊕ Bool) → Bool)
    {h : List (X ⊕ Bool)} (hh : (oneProposerForm X).IsNonterminal h) :
    (oneProposerForm X).act (oneProposerProfile p r) h hh = altChoice p r h := rfl

/-! ### §7.4.2: simultaneous proposals (p. 127) -/

/-- The histories of the game with simultaneous proposals (O&R, §7.4.2, p. 127): sequences of
pairs `(x¹, x²)` of proposals (player 1's first), every pair but possibly the last incompatible.
"Compatible" is not defined in the book; here two proposals are compatible iff they are equal
(see `simAgreement`). -/
def simH (X : Type*) : Set (List (X × X)) :=
  {h | ∀ k (hk : k + 1 < h.length), h[k].1 ≠ h[k].2}

theorem mem_simH_append {h : List (X × X)} {a : X × X} :
    h ++ [a] ∈ simH X ↔ ∀ k (hk : k < h.length), h[k].1 ≠ h[k].2 := by
  constructor
  · intro H k hk
    have := H k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · intro H k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem_append_left (by omega)]
    exact H k (by omega)

/-- The game form with simultaneous proposals (O&R, §7.4.2, p. 127), as a project 05 extensive
game form with simultaneous moves: after every nonterminal history both players move; player
`i`'s component of the vector `(x¹, x²)` is his proposal. -/
def simProposalForm (X : Type*) : SimultaneousGameForm (Fin 2) (X × X) (fun _ => X) where
  form :=
    { H := simH X
      nil_mem := fun k hk => absurd hk (by simp)
      mem_of_append_mem := fun h h' hm k hk => by
        have hk' : k < h.length := by omega
        have := hm k (by simp only [List.length_append]; omega)
        rwa [List.getElem_append_left hk'] at this
      player := fun _ => () }
  players _ := Set.univ
  comp i a := if i = 0 then a.1 else a.2
  comp_inj h a b _ _ hc := Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial)
  comp_prod h hh x _ := by
    obtain ⟨a, ha⟩ := hh.2
    refine ⟨(x 0 trivial, x 1 trivial), mem_simH_append.mpr (mem_simH_append.mp ha), ?_⟩
    intro i hi
    fin_cases i <;> rfl

theorem simProposalForm_comp (i : Fin 2) (a : X × X) :
    (simProposalForm X).comp i a = if i = 0 then a.1 else a.2 := rfl

open Classical in
/-- The outcome of a terminal history of the game with simultaneous proposals: agreement
`(x, t)` if the proposals of period `t` (the last pair) are both `x`, and `D` otherwise
(including every infinite history). -/
noncomputable def simAgreement : ActionSeq (X × X) → Option (X × ℕ)
  | Sum.inl l =>
    match l.getLast? with
    | some a => if a.1 = a.2 then some (a.1, l.length - 1) else none
    | none => none
  | Sum.inr _ => none

open Classical in
theorem simAgreement_append (l : List (X × X)) (a : X × X) :
    simAgreement (Sum.inl (l ++ [a])) = if a.1 = a.2 then some (a.1, l.length) else none := by
  simp [simAgreement]

/-- The game with simultaneous proposals (O&R, §7.4.2, p. 127): the preferences `≿ᵢ` over
`(X × T) ∪ {D}` of a bargaining game of alternating offers, induced on terminal histories by
`simAgreement`. -/
def simProposalGame [TopologicalSpace X] (G : AlternatingOffersGame X) :
    SimultaneousGame (Fin 2) (X × X) (fun _ => X) where
  form := simProposalForm X
  pref i := consequencePref (fun z : (simProposalForm X).form.Terminal => simAgreement z.1)
    (G.pref i)
  isPreference i := (claim_2_1_b _ (G.isBargainingPref i).isPreference).1

/-- The stationary profile in which both players always propose `x`. -/
def simConstProfile (x : X) : Profile (simProposalForm X).Strategy :=
  fun i g => ⟨x, (x, x), by
    obtain ⟨a, ha⟩ := g.2.1.2
    exact mem_simH_append.mpr (mem_simH_append.mp ha), by
    simp [simProposalForm_comp]⟩

theorem jointAct_simConstProfile (x : X) {h : List (X × X)}
    (hh : (simProposalForm X).form.IsNonterminal h) :
    (simProposalForm X).jointAct (simConstProfile x) h hh = (x, x) := by
  obtain ⟨a, ha⟩ := hh.2
  refine ((simProposalForm X).eq_jointAct _ hh (mem_simH_append.mpr (mem_simH_append.mp ha))
    fun i _ => ?_).symm
  simp [simProposalForm_comp, simConstProfile]

theorem simConstProfile_outcomeFrom (x : X) {h : List (X × X)}
    (hh : (simProposalForm X).form.IsNonterminal h) :
    simAgreement ((simProposalForm X).outcomeFrom (simConstProfile x) h hh.1).1 =
      some (x, h.length) := by
  obtain ⟨a, ha⟩ := hh.2
  have hm : h ++ [(x, x)] ∈ (simProposalForm X).form.H :=
    mem_simH_append.mpr (mem_simH_append.mp ha)
  have ht : (simProposalForm X).form.IsFiniteTerminal (h ++ [(x, x)]) := by
    refine ⟨hm, fun b hb => ?_⟩
    have := mem_simH_append.mp hb h.length (by simp)
    simp at this
  rw [(simProposalForm X).outcomeFrom_eq_append' _ hh hm (jointAct_simConstProfile x hh),
    (simProposalForm X).outcomeFrom_of_isFiniteTerminal _ ht, simAgreement_append]
  simp

/-- **Claim** (O&R, §7.4.2, p. 127). In the game in which the players make proposals
simultaneously in each period, agreement being reached only if the proposals are compatible
(read: equal), neither player can force the other to choose between an agreement now and a
better one later: for every agreement `x` (in particular every efficient one) the profile in
which both players always propose `x` is a subgame perfect equilibrium with outcome `(x, 0)`.
Only C1 and C2 are used: a unilateral deviation leads at best to agreement on `x` later. -/
theorem claim_7_4_d [TopologicalSpace X] (G : AlternatingOffersGame X) (x : X) :
    (simProposalGame G).IsSubgamePerfect (simConstProfile x) ∧
      simAgreement ((simProposalForm X).outcome (simConstProfile x)).1 = some (x, 0) := by
  have hnil : (simProposalForm X).form.IsNonterminal [] :=
    ⟨fun k hk => absurd hk (by simp), (x, x), fun k hk => absurd hk (by simp)⟩
  refine ⟨fun h hh i _ t ht => ?_, simConstProfile_outcomeFrom x hnil⟩
  let F := (simProposalForm X).form
  let tj := (simProposalForm X).jointProfile t
  change G.pref i (simAgreement ((simProposalForm X).outcomeFrom (simConstProfile x) h hh.1).1)
    (simAgreement ((simProposalForm X).outcomeFrom t h hh.1).1)
  rw [simConstProfile_outcomeFrom x hh]
  have hr := (G.isBargainingPref i).isPreference
  -- the opponent's proposals along the play of `t` are all `x`
  obtain ⟨j, hji, hj⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ a : X × X,
      (simProposalForm X).comp j a = x → a.1 = a.2 → a.1 = x := by
    refine ⟨if i = 0 then 1 else 0, ?_, fun a ha he => ?_⟩
    · split_ifs with h0
      · simp [h0]
      · exact fun e => h0 e.symm
    rw [simProposalForm_comp] at ha
    split_ifs at ha <;> simp_all
  have hinv : ∀ n, F.playFrom tj h n = h ∨ ∃ q a, F.playFrom tj h n = q ++ [a] ∧
      (simProposalForm X).comp j a = x ∧ h.length ≤ q.length := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [F.playFrom_succ]
      by_cases hn : F.IsNonterminal (F.playFrom tj h n)
      · rw [F.step_of_isNonterminal tj hn]
        refine Or.inr ⟨_, _, rfl, ?_, (F.playFrom_prefix tj h (Nat.zero_le n)).length_le⟩
        change (simProposalForm X).comp j ((simProposalForm X).jointAct t _ hn) = x
        rw [(simProposalForm X).comp_jointAct t hn trivial]
        have := congrFun ht ⟨j, hji⟩
        simp only [others_apply] at this
        rw [this]
        rfl
      · rw [F.step_of_not_isNonterminal tj hn]
        exact ih
  have hreach := F.reaches_outcomeFrom tj h hh.1
  change G.pref i (some (x, h.length)) (simAgreement (F.outcomeFrom tj h hh.1).1)
  generalize F.outcomeFrom tj h hh.1 = z at hreach ⊢
  obtain ⟨z | z, hz⟩ := z
  · obtain ⟨n, hn⟩ : ∃ n, ¬F.IsNonterminal (F.playFrom tj h n) := by
      by_contra hall
      push Not at hall
      have hlen := F.length_playFrom tj h (n := z.length + 1) fun k _ => hall k
      have hpre : F.playFrom tj h (z.length + 1) <+: z := hreach (z.length + 1)
      have := hpre.length_le
      omega
    have hze := F.eq_inl_of_reaches tj hz hreach hn
    simp only [Sum.inl.injEq] at hze
    change G.pref i (some (x, h.length)) (simAgreement (Sum.inl z))
    rcases hinv n with he | ⟨q, a, he2, hja, hq⟩
    · rw [he] at hze
      subst hze
      exact absurd hh.2 (by
        rintro ⟨a, ha⟩
        exact hz.2 a ha)
    · rw [hze, he2, simAgreement_append]
      split_ifs with hae
      · rw [hj a hja hae]
        exact (G.isBargainingPref i).pref_of_le_period x hq
      · exact (G.isBargainingPref i).agree_pref_disagree x h.length
  · exact (G.isBargainingPref i).agree_pref_disagree x h.length

/-- **Claim** (O&R, §7.4.2, p. 127), as printed: with simultaneous proposals every efficient
agreement is a subgame perfect equilibrium outcome. -/
theorem claim_7_4_d_efficient [TopologicalSpace X] (G : AlternatingOffersGame X) (x : X)
    (_hx : IsEfficient G x) :
    ∃ s : Profile (simProposalForm X).Strategy, (simProposalGame G).IsSubgamePerfect s ∧
      simAgreement ((simProposalForm X).outcome s).1 = some (x, 0) :=
  ⟨simConstProfile x, claim_7_4_d G x⟩

/-! ### Exercise 127.1: the equilibrium -/

variable [TopologicalSpace X] {G : AlternatingOffersGame X} {δ : ℝ} {u : Fin 2 → X → ℝ}
  {b : Fin 2 → X}

/-- In a subgame perfect equilibrium of the one-proposer game, player 1's payoff from a history
of type I is at least what she gets by proposing `y`. -/
theorem oneProposer_spe_propPay_le (hδ0 : 0 < δ) (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i))
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s)
    (xs : List X) (y : X) :
    propPay δ (u 0) (toAltProfile s) xs y ≤ contPay δ (u 0) (toAltProfile s) xs := by
  have h := (hrep _ _ _).mp (oneProposer_spe_propose_pref hs xs y)
  exact div_le_div_of_nonneg_right h (pow_pos hδ0 _).le

/-- In a subgame perfect equilibrium of the one-proposer game, player 2 accepts every proposal
that he strictly prefers to his continuation payoff. -/
theorem oneProposer_spe_accept_of_lt (hδ0 : 0 < δ)
    (hrep : ∀ i, IsDiscountedRepD δ (u i) (G.pref i)) {s : Profile (oneProposerForm X).Strategy}
    (hs : (oneProposerGame G).IsSubgamePerfect s) (xs : List X) (y : X)
    (h : δ * contPay δ (u 1) (toAltProfile s) (xs ++ [y]) < u 1 y) :
    (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v (toAltProfile s) xs y = v y := by
  rcases propPay_cases hδ0 (toAltProfile s) xs y with hacc | ⟨_, hrej⟩
  · exact hacc
  · exfalso
    have hpos := pow_pos hδ0 xs.length
    have hr := (hrep _ _ _).mp (oneProposer_spe_respond_pref hs xs y true)
    rw [cellFrom_accept, discVal_some] at hr
    have e1 : propPay δ (u 1) (toAltProfile s) xs y * δ ^ xs.length =
        discVal δ (u 1) (cellFrom (toAltProfile s) (rounds xs ++ [Sum.inl y])
          (rounds_propose_mem xs y)) := by
      rw [propPay]
      field_simp
    rw [hrej] at e1
    have : δ * contPay δ (u 1) (toAltProfile s) (xs ++ [y]) * δ ^ xs.length ≥
        δ ^ xs.length * u 1 y := by
      rw [e1]
      exact hr
    nlinarith

/-- The profile of Exercise 127.1: player 1 always proposes `x` and player 2 accepts every
proposal. -/
def oneProposerAcceptAll (x : X) : Profile (oneProposerForm X).Strategy :=
  oneProposerProfile (fun _ => x) fun _ => true

omit [TopologicalSpace X] in
theorem oneProposerAcceptAll_cell (x : X) (xs : List X) :
    cellFrom (toAltProfile (oneProposerAcceptAll x)) (rounds xs) (rounds_mem xs) =
      some (x, xs.length) :=
  cell_rounds_of_acts _ xs x (by
    change altChoice (fun _ => x) (fun _ => true) (rounds xs) = _
    rw [altChoice_rounds]) (by
    change altChoice (fun _ => x) (fun _ => true) (rounds xs ++ [Sum.inl x]) = _
    rw [altChoice_propose])

/-- **Exercise 127.1** (O&R, p. 127), existence: if player 1 makes all the offers, the profile in
which she always proposes her best agreement `b¹` and player 2 accepts every proposal is a
subgame perfect equilibrium, with outcome `(b¹, 0)`. -/
theorem exercise_127_1_exists (H : RubinsteinHyp G δ u b) :
    (oneProposerGame G).IsSubgamePerfect (oneProposerAcceptAll (b 0)) ∧
      agreementOf ((oneProposerForm X).outcome (oneProposerAcceptAll (b 0))).1 =
        some (b 0, 0) := by
  have : Nonempty X := ⟨b 0⟩
  refine ⟨oneProposer_isSubgamePerfect_of_cells G _ (fun _ _ => True)
    (fun xs => some (b 0, xs.length)) (fun xs y => ?_) (oneProposerAcceptAll_cell (b 0))
    (fun xs y => ?_) (fun xs y _ => ?_) (fun _ _ h => absurd trivial h),
    oneProposerAcceptAll_cell (b 0) []⟩
  · change altChoice (fun _ => b 0) (fun _ => true) (rounds xs ++ [Sum.inl y]) = _
    rw [altChoice_propose]
    simp
  · simp only [↓reduceIte]
    rw [H.rep 0, discVal_some, discVal_some]
    exact mul_le_mul_of_nonneg_left ((H.best 0).le H.rep y) (pow_nonneg H.delta_pos.le _)
  · rw [H.rep 1, discVal_some, discVal_some, H.best0, mul_zero]
    exact mul_nonneg (pow_nonneg H.delta_pos.le _) (u_nonneg H.delta_lt_one H.rep 1 y)

/-- **Exercise 127.1** (O&R, p. 127), uniqueness: in every subgame perfect equilibrium of the
one-proposer game, player 2's payoff from every history of type I is `0`; from every history of
type I agreement is reached at once on `b¹` (player 1 proposes `b¹` and player 2 accepts it);
and player 2 accepts every proposal `y` with `u₂(y) > 0`. The equilibrium is thus unique up to
player 2's responses to proposals `y` with `(y, 0) ∼₂ D`, to which he is indifferent. -/
theorem exercise_127_1_unique [Nontrivial X] (H : RubinsteinHyp G δ u b)
    {s : Profile (oneProposerForm X).Strategy} (hs : (oneProposerGame G).IsSubgamePerfect s) :
    (∀ xs : List X, contPay δ (u 1) (toAltProfile s) xs = 0) ∧
    (∀ xs : List X, cellFrom (toAltProfile s) (rounds xs) (rounds_mem xs) =
      some (b 0, xs.length)) ∧
    (∀ xs : List X, (oneProposerForm X).act s (rounds xs) (isNonterminal_rounds_of xs (b 0)) =
        Sum.inl (b 0) ∧
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl (b 0)])
        (isNonterminal_rounds_propose xs (b 0)) = Sum.inr true) ∧
    ∀ (xs : List X) (y : X), 0 < u 1 y →
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true := by
  have hδ0 := H.delta_pos
  have hδ1 := H.delta_lt_one
  obtain ⟨hex, hanti, -, -, hcontφ, hφB, -, hle⟩ := H.frontier_props
  have hB0 := H.best_pos 0
  set s' := toAltProfile s with hs'
  have hcI : ∀ xs, contPay δ (u 1) s' xs ∈ Set.Icc 0 (u 1 (b 1)) :=
    fun xs => contPay_mem_Icc H 1 s' xs
  have hbdd : BddAbove (Set.range fun xs => contPay δ (u 1) s' xs) :=
    ⟨u 1 (b 1), by rintro _ ⟨xs, rfl⟩; exact (hcI xs).2⟩
  set V := sSup (Set.range fun xs => contPay δ (u 1) s' xs) with hVdef
  have hcV : ∀ xs, contPay δ (u 1) s' xs ≤ V := fun xs => le_csSup hbdd ⟨xs, rfl⟩
  have hV0 : 0 ≤ V := (hcI []).1.trans (hcV [])
  have hacc : ∀ xs y, δ * V < u 1 y → ∀ v, propPay δ v s' xs y = v y := fun xs y h =>
    (oneProposer_spe_accept_of_lt hδ0 H.rep hs xs y
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcV _) hδ0.le) h)).2
  -- Step A: player 2's continuation payoff is at most `δ V` everywhere.
  have hA : ∀ xs, contPay δ (u 1) s' xs ≤ δ * V := by
    intro xs
    obtain ⟨x, -, hx⟩ := contPay_eq_propPay (δ := δ) s' xs (isNonterminal_rounds_of xs (b 0))
    rcases propPay_cases hδ0 s' xs x with ⟨-, hacc'⟩ | ⟨-, hrej⟩
    · rw [hx, hacc']
      by_contra hlt
      rw [not_le] at hlt
      have hp0 : contPay δ (u 0) s' xs = u 0 x := by rw [hx, hacc']
      have hx0 : 0 ≤ u 0 x := u_nonneg hδ1 H.rep 0 x
      have hxb : u 0 x ≤ u 0 (b 0) := (H.best 0).le H.rep x
      have hδV : 0 ≤ δ * V := mul_nonneg hδ0.le hV0
      have hφx : u 1 x ≤ frontierFn G u (u 0 x) := hle x
      have hxlt : u 0 x < u 0 (b 0) := by
        rcases hxb.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [h, hφB] at hφx
          linarith
      have hcont' : ContinuousOn (frontierFn G u) (Set.Icc (u 0 x) (u 0 (b 0))) :=
        hcontφ.mono (Set.Icc_subset_Icc hx0 le_rfl)
      have hmem : (frontierFn G u (u 0 x) + δ * V) / 2 ∈
          Set.Icc (frontierFn G u (u 0 (b 0))) (frontierFn G u (u 0 x)) := by
        rw [hφB]
        constructor <;> linarith
      obtain ⟨a, ha, hφa⟩ := intermediate_value_Icc' hxb hcont' hmem
      have hagt : u 0 x < a := by
        rcases ha.1.lt_or_eq with h | h
        · exact h
        · rw [← h] at hφa
          linarith
      obtain ⟨y, -, hy0, hy1⟩ := hex a ⟨hx0.trans ha.1, ha.2⟩
      have hy : δ * V < u 1 y := by
        rw [← hy1, hφa]
        linarith
      have := oneProposer_spe_propPay_le hδ0 H.rep hs xs y
      rw [hacc xs y hy, hp0, hy0] at this
      linarith
    · rw [hx, hrej]
      exact mul_le_mul_of_nonneg_left (hcV _) hδ0.le
  have hVle : V ≤ δ * V := csSup_le ⟨_, [], rfl⟩ (by rintro _ ⟨xs, rfl⟩; exact hA xs)
  have hV : V = 0 := by nlinarith
  have hc0 : ∀ xs, contPay δ (u 1) s' xs = 0 := fun xs =>
    le_antisymm (by have := hA xs; rw [hV, mul_zero] at this; exact this) (hcI xs).1
  have hpos : ∀ xs y, 0 < u 1 y →
      (oneProposerForm X).act s (rounds xs ++ [Sum.inl y]) (isNonterminal_rounds_propose xs y) =
        Sum.inr true ∧ ∀ v : X → ℝ, propPay δ v s' xs y = v y := fun xs y hy =>
    oneProposer_spe_accept_of_lt hδ0 H.rep hs xs y (by rw [hc0, mul_zero]; exact hy)
  -- Step B: player 1's continuation payoff is `u₁(b¹)` everywhere.
  have hp : ∀ xs, contPay δ (u 0) s' xs = u 0 (b 0) := by
    intro xs
    have hI := contPay_mem_Icc H 0 s' xs
    refine le_antisymm hI.2 ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, -, hy0, hy1⟩ := hex ((contPay δ (u 0) s' xs + u 0 (b 0)) / 2)
      ⟨by linarith [hI.1], by linarith⟩
    have hφpos : 0 < frontierFn G u ((contPay δ (u 0) s' xs + u 0 (b 0)) / 2) := by
      rw [← hφB]
      exact hanti ⟨by linarith [hI.1], by linarith⟩ ⟨hB0.le, le_rfl⟩ (by linarith)
    have := oneProposer_spe_propPay_le hδ0 H.rep hs xs y
    rw [(hpos xs y (by rw [← hy1]; exact hφpos)).2, hy0] at this
    linarith
  have hcell : ∀ xs, cellFrom s' (rounds xs) (rounds_mem xs) = some (b 0, xs.length) := by
    intro xs
    rcases cellFrom_rounds_cases s' xs with hn | ⟨x, j, hxj⟩
    · have := hp xs
      rw [contPay_of_none _ hn] at this
      linarith
    · have hpx := hp xs
      rw [contPay_of_some hδ0 _ hxj] at hpx
      have hcx := hc0 xs
      rw [contPay_of_some hδ0 _ hxj] at hcx
      have hx0 := u_nonneg hδ1 H.rep 0 x
      have hxb := (H.best 0).le H.rep x
      have hj : j = 0 := by
        by_contra hj
        have h1 : δ ^ j < 1 := pow_lt_one₀ hδ0.le hδ1 hj
        have h2 : δ ^ j * u 0 x ≤ δ ^ j * u 0 (b 0) :=
          mul_le_mul_of_nonneg_left hxb (pow_nonneg hδ0.le j)
        nlinarith
      subst hj
      simp only [pow_zero, one_mul] at hpx hcx
      have hxe : IsEfficient G x := by
        rw [isEfficient_iff H.rep]
        rintro ⟨y, hy⟩
        have := hy 0
        linarith [(H.best 0).le H.rep y]
      have := eq_of_isEfficient_of_eq H.a3 H.rep hxe ((H.best 0).isEfficient H.rep) 0 hpx
      rw [hxj, this, add_zero]
  refine ⟨hc0, hcell, fun xs => ?_, fun xs y hy => (hpos xs y hy).1⟩
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s' xs (isNonterminal_rounds_of xs (b 0))
  rcases cellFrom_propose_cases s' xs x with ⟨ha, h⟩ | ⟨-, h⟩
  · rw [hcell xs, h] at hc
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hc
    subst hc
    exact ⟨hx, ha⟩
  · rw [hcell xs, h, hcell (xs ++ [x])] at hc
    simp at hc

/-- **Exercise 127.1** (O&R, p. 127). If player 1 makes all the offers then, under the
standing hypotheses of Proposition 122.1 (which follow from A2, A3 and a continuous
representation, `rubinsteinHyp_of_assumptions`; A1 is not needed), the game has an essentially
unique subgame perfect equilibrium, in which the agreement reached is `b¹`, the best agreement
for player 1, regardless of the players' preferences: a subgame perfect equilibrium exists
(`exercise_127_1_exists`), and in every subgame perfect equilibrium the outcome is `(b¹, 0)`,
player 1 proposes `b¹` after every history of type I, player 2 accepts it, and he accepts every
proposal he strictly prefers to `D`. -/
theorem exercise_127_1 [Nontrivial X] (H : RubinsteinHyp G δ u b) :
    (oneProposerGame G).IsSubgamePerfect (oneProposerAcceptAll (b 0)) ∧
    ∀ s : Profile (oneProposerForm X).Strategy, (oneProposerGame G).IsSubgamePerfect s →
      agreementOf ((oneProposerForm X).outcome s).1 = some (b 0, 0) ∧
      (∀ xs : List X, (oneProposerForm X).act s (rounds xs) (isNonterminal_rounds_of xs (b 0)) =
          Sum.inl (b 0) ∧
        (oneProposerForm X).act s (rounds xs ++ [Sum.inl (b 0)])
          (isNonterminal_rounds_propose xs (b 0)) = Sum.inr true) ∧
      ∀ (xs : List X) (y : X), Strict (G.pref 1) (some (y, 0)) none →
        (oneProposerForm X).act s (rounds xs ++ [Sum.inl y])
          (isNonterminal_rounds_propose xs y) = Sum.inr true := by
  refine ⟨(exercise_127_1_exists H).1, fun s hs => ?_⟩
  obtain ⟨-, hcell, hacts, hpos⟩ := exercise_127_1_unique H hs
  refine ⟨hcell [], hacts, fun xs y hy => hpos xs y ?_⟩
  have h := hy.2
  rw [H.rep 1, discVal_none, discVal_some, pow_zero, one_mul] at h
  exact lt_of_not_ge h


end OR.BargainingGames

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### §7.4.2: a pie divisible only in units `ε` (Exercise 128.1) -/

/-- Player `i`'s share of the agreement `k` of the game `Γ(ε)`, `ε = 1/m` (O&R Exercise 128.1,
p. 128): the agreements are the divisions `(k/m, 1 − k/m)`, `k = 0, …, m`. -/
noncomputable def gridShare (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : ℝ :=
  if i = 0 then ((k : ℕ) : ℝ) / m else 1 - ((k : ℕ) : ℝ) / m

theorem gridShare_zero (m : ℕ) (k : Fin (m + 1)) : gridShare m 0 k = ((k : ℕ) : ℝ) / m := rfl

theorem gridShare_one (m : ℕ) (k : Fin (m + 1)) : gridShare m 1 k = 1 - ((k : ℕ) : ℝ) / m := rfl

theorem gridFrac_mem (m : ℕ) (k : Fin (m + 1)) :
    0 ≤ ((k : ℕ) : ℝ) / m ∧ ((k : ℕ) : ℝ) / m ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (by positivity)

theorem gridShare_nonneg (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : 0 ≤ gridShare m i k := by
  have := gridFrac_mem m k
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero]; exact this.1
  · rw [gridShare_one]; linarith [this.2]

theorem gridShare_le_one (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) : gridShare m i k ≤ 1 := by
  have := gridFrac_mem m k
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero]; exact this.2
  · rw [gridShare_one]; linarith [this.1]

/-- The proposer's and the responder's shares add up to the whole pie. -/
theorem gridShare_add (m : ℕ) (n : ℕ) (k : Fin (m + 1)) :
    gridShare m (proposerAt n) k + gridShare m (responderAt n) k = 1 := by
  by_cases he : Even n
  · obtain ⟨hp, hr, -, -⟩ := even_facts k k he
    rw [hp, hr, gridShare_zero, gridShare_one]
    ring
  · obtain ⟨hp, hr, -, -⟩ := odd_facts k k he
    rw [hp, hr, gridShare_zero, gridShare_one]
    ring

/-- Shares are multiples of `1/m`: a smaller share is smaller by at least `1/m`. -/
theorem gridShare_gap {m : ℕ} (hm : 0 < m) (i : Fin 2) {x y : Fin (m + 1)}
    (h : gridShare m i y < gridShare m i x) : gridShare m i y ≤ gridShare m i x - 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases fin_two_cases i with rfl | rfl
  · rw [gridShare_zero, gridShare_zero] at h ⊢
    have hlt : (y : ℕ) < (x : ℕ) := by
      have := (div_lt_div_iff_of_pos_right hm').mp h
      exact_mod_cast this
    have hle : ((y : ℕ) : ℝ) + 1 ≤ (x : ℕ) := by exact_mod_cast hlt
    rw [div_sub_div_same, div_le_div_iff_of_pos_right hm']
    linarith
  · rw [gridShare_one, gridShare_one] at h ⊢
    have hlt : (x : ℕ) < (y : ℕ) := by
      have : ((x : ℕ) : ℝ) / m < ((y : ℕ) : ℝ) / m := by linarith
      have := (div_lt_div_iff_of_pos_right hm').mp this
      exact_mod_cast this
    have hle : ((x : ℕ) : ℝ) + 1 ≤ (y : ℕ) := by exact_mod_cast hlt
    have : ((x : ℕ) : ℝ) / m + 1 / m ≤ ((y : ℕ) : ℝ) / m := by
      rw [← add_div, div_le_div_iff_of_pos_right hm']
      exact hle
    linarith

/-- Player `i`'s best agreement in `Γ(1/m)`: the whole pie to `i`. -/
def gridB (m : ℕ) (i : Fin 2) : Fin (m + 1) := if i = 0 then Fin.last m else 0

theorem gridShare_gridB_self {m : ℕ} (hm : 0 < m) (i : Fin 2) : gridShare m i (gridB m i) = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases fin_two_cases i with rfl | rfl
  · simp [gridShare, gridB, hm']
  · simp [gridShare, gridB]

theorem gridShare_gridB_other {m : ℕ} (hm : 0 < m) {i j : Fin 2} (h : j ≠ i) :
    gridShare m j (gridB m i) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl h
  · simp [gridShare, gridB, hm']
  · simp [gridShare, gridB]
  · exact absurd rfl h

/-- The agreement `k` of `Γ(1/m)` as a division of the pie of Example 120.1: `Γ(ε)` is the
split-the-pie game restricted to the divisions into multiples of `ε`. -/
noncomputable def gridPie (m : ℕ) (k : Fin (m + 1)) : Pie := pieOf 0 (((k : ℕ) : ℝ) / m)

theorem gridPie_apply (m : ℕ) (i : Fin 2) (k : Fin (m + 1)) :
    (gridPie m k).1 i = gridShare m i k := by
  obtain ⟨h0, h1⟩ := gridFrac_mem m k
  obtain ⟨e0, e1⟩ := pieOf_zero_apply h0 h1
  rcases fin_two_cases i with rfl | rfl
  · exact e0
  · exact e1

/-- **Exercise 128.1** (O&R, p. 128): the game `Γ(ε)` with `ε = 1/m`. A split-the-pie game in
which the pie can be divided only into integral multiples of `ε` (agreements `Fin (m + 1)`,
`k` giving player 1 the share `k/m`, `gridPie`), each player `i`'s preferences represented by
`δᵗ xᵢ` (and `D` valued `0`). C1-C4 hold by `claim_7_2_f` (the topology is discrete). -/
noncomputable def gridGame (m : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    AlternatingOffersGame (Fin (m + 1)) where
  pref i := UtilityPref (discVal δ (gridShare m i))
  isBargainingPref i := claim_7_2_f hδ0 hδ1 continuous_of_discreteTopology
    (gridShare_nonneg m i) fun _ _ => Iff.rfl

theorem gridGame_rep (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    IsDiscountedRepD δ (gridShare m i) ((gridGame m δ hδ0 hδ1).pref i) :=
  fun _ _ => Iff.rfl

open Classical in
/-- A sufficient condition for subgame perfection in a bargaining game of alternating offers
(the version of `isSubgamePerfect_of_cells` allowing disagreement): the responder's rule is
`R`, the member of `(X × T) ∪ {D}` reached from every history of type I is `V`, and no one-shot
deviation pays in terms of `V` (by the one deviation property, Exercise 123.1). -/
theorem isSubgamePerfect_of_cellsD {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (G : AlternatingOffersGame Y) (s : Profile (altOffersForm Y).Strategy)
    (R : List Y → Y → Prop) (V : List Y → Option (Y × ℕ))
    (hR : ∀ xs y, (altOffersForm Y).act s (rounds xs ++ [Sum.inl y])
      (isNonterminal_rounds_propose xs y) = Sum.inr (decide (R xs y)))
    (hV : ∀ xs, cellFrom s (rounds xs) (rounds_mem xs) = V xs)
    (hP : ∀ xs y, G.pref (proposerAt xs.length) (V xs)
      (if R xs y then some (y, xs.length) else V (xs ++ [y])))
    (hA : ∀ xs y, R xs y → G.pref (responderAt xs.length) (some (y, xs.length)) (V (xs ++ [y])))
    (hB : ∀ xs y, ¬R xs y →
      G.pref (responderAt xs.length) (V (xs ++ [y])) (some (y, xs.length))) :
    G.toExtensiveGame.IsSubgamePerfect s := by
  have hcell : ∀ xs y, cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
      if R xs y then some (y, xs.length) else V (xs ++ [y]) := by
    intro xs y
    rcases cellFrom_propose_cases s xs y with ⟨hacc, h⟩ | ⟨hrej, h⟩
    · rw [hR, Sum.inr.injEq, decide_eq_true_iff] at hacc
      rw [h]
      simp only [hacc, ↓reduceIte]
    · rw [hR, Sum.inr.injEq, decide_eq_false_iff_not] at hrej
      rw [h, hV]
      simp only [hrej, ↓reduceIte]
  refine (exercise_123_1 G s).mpr ?_
  intro h hh a ha
  rcases (isNonterminal_iff h).mp hh with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = Sum.inl y := by
      have : a ∈ (altOffersForm Y).actionSet (rounds xs) := ha
      rw [actionSet_rounds] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    change G.pref (altPlayer (rounds xs)) (cellFrom s (rounds xs) (rounds_mem xs))
      (cellFrom s (rounds xs ++ [Sum.inl y]) ha)
    rw [altPlayer_rounds, hV, hcell]
    exact hP xs y
  · obtain ⟨b, rfl⟩ : ∃ b, a = Sum.inr b := by
      have : a ∈ (altOffersForm Y).actionSet (rounds xs ++ [Sum.inl y]) := ha
      rw [actionSet_rounds_propose] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    change G.pref (altPlayer (rounds xs ++ [Sum.inl y]))
      (cellFrom s (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
      (cellFrom s (rounds xs ++ [Sum.inl y] ++ [Sum.inr b]) ha)
    rw [altPlayer_rounds_propose, hcell,
      cellFrom_congr _ (by simp) ha (rounds_respond_mem xs y b)]
    have hr := (G.isBargainingPref (responderAt xs.length)).isPreference
    by_cases hRxy : R xs y
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hA xs y hRxy
      · rw [cellFrom_accept]
        exact hr.refl _
    · simp only [hRxy, ↓reduceIte]
      cases b
      · rw [cellFrom_reject, hV]
        exact hr.refl _
      · rw [cellFrom_accept]
        exact hB xs y hRxy

/-! #### One-shot checks for stationary profiles of `Γ(ε)` -/

theorem grid_P_acc (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : Fin (m + 1)} {n : ℕ}
    (hR : gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (proposerAt n) (some (x, n)) (some (y, n)) := by
  rw [gridGame_rep, discVal_some, discVal_some]
  have hx := gridShare_add m n x
  have hy := gridShare_add m n y
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hδ0.le n)

theorem grid_A (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : Fin (m + 1)} {n : ℕ}
    (hR : gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (responderAt n) (some (y, n)) (some (x, n + 1)) := by
  rw [gridGame_rep, discVal_some, discVal_some, pow_succ]
  have hx := gridShare_nonneg m (responderAt n) x
  have hp := pow_nonneg hδ0.le n
  have : δ * gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y := by nlinarith
  nlinarith

theorem grid_B {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : 1 - 1 / m ≤ δ)
    {x y : Fin (m + 1)} {n : ℕ}
    (hR : ¬gridShare m (responderAt n) x ≤ gridShare m (responderAt n) y) :
    (gridGame m δ hδ0 hδ1).pref (responderAt n) (some (x, n + 1)) (some (y, n)) := by
  rw [gridGame_rep, discVal_some, discVal_some, pow_succ]
  have hgap := gridShare_gap hm (responderAt n) (not_le.mp hR)
  have hx1 := gridShare_le_one m (responderAt n) x
  have hp := pow_nonneg hδ0.le n
  have : gridShare m (responderAt n) y ≤ δ * gridShare m (responderAt n) x := by nlinarith
  nlinarith

/-- Any outcome is at least as good for `j` as an agreement on `i`'s best agreement, `j ≠ i`. -/
theorem grid_zero {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {i j : Fin 2}
    (h : j ≠ i) (a : Option (Fin (m + 1) × ℕ)) (k : ℕ) :
    (gridGame m δ hδ0 hδ1).pref j a (some (gridB m i, k)) := by
  rw [gridGame_rep, discVal_some, gridShare_gridB_other hm h, mul_zero]
  rcases a with _ | ⟨x, t⟩
  · simp
  · exact mul_nonneg (pow_nonneg hδ0.le t) (gridShare_nonneg m j x)

/-- Any outcome is at least as good for `j` as an agreement giving him nothing. -/
theorem grid_zero' (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {j : Fin 2} {y : Fin (m + 1)}
    (hy : gridShare m j y = 0) (a : Option (Fin (m + 1) × ℕ)) (k : ℕ) :
    (gridGame m δ hδ0 hδ1).pref j a (some (y, k)) := by
  rw [gridGame_rep, discVal_some, hy, mul_zero]
  rcases a with _ | ⟨x, t⟩
  · simp
  · exact mul_nonneg (pow_nonneg hδ0.le t) (gridShare_nonneg m j x)

/-! #### Exercise 128.1 [a] -/

/-- **Exercise 128.1 [a]** (O&R, p. 128), with the explicit threshold `δ ≥ 1 − ε`: for every
agreement `x` of `Γ(ε)` the stationary profile in which both players always propose `x` and the
responder accepts `y` iff his share of `y` is at least his share of `x` is a subgame perfect
equilibrium with outcome `(x, 0)`. (A responder offered less than his share of `x` loses at
least `ε`, more than the cost `(1 − δ) xᵢ ≤ ε` of waiting one period.) -/
theorem exercise_128_1_a_profile {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : 1 - 1 / m ≤ δ) (x : Fin (m + 1)) :
    (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect
        (rubinsteinProfile (gridGame m δ hδ0 hδ1) x x) ∧
      agreementOf ((altOffersForm (Fin (m + 1))).outcome
        (rubinsteinProfile (gridGame m δ hδ0 hδ1) x x)).1 = some (x, 0) := by
  have heq : ∀ n, eqProposal x x n = x := fun n => by simp [eqProposal]
  refine ⟨?_, by rw [agreementOf_outcome_eq_cellFrom, rubinsteinProfile_cell_rounds, heq]; rfl⟩
  refine isSubgamePerfect_of_cells _ _
    (fun xs y => gridShare m (responderAt xs.length) x ≤ gridShare m (responderAt xs.length) y)
    (fun xs => (x, xs.length)) (fun xs y => ?_) (fun xs => ?_) (fun xs y => ?_)
    (fun xs y hR => ?_) (fun xs y hR => ?_)
  · rw [rubinsteinProfile_act_propose, heq, gridGame_rep]
    simp
  · rw [rubinsteinProfile_cell_rounds, heq]
  · simp only [List.length_append, List.length_singleton]
    split_ifs with hR
    · exact grid_P_acc m hδ0 hδ1 hR
    · exact ((gridGame m δ hδ0 hδ1).isBargainingPref _).time_valuable x xs.length
  · simp only [List.length_append, List.length_singleton]
    exact grid_A m hδ0 hδ1 hR
  · simp only [List.length_append, List.length_singleton]
    exact grid_B hm hδ0 hδ1 hδ hR

/-- **Exercise 128.1 [a]** (O&R, p. 128). If `δ` is close enough to `1` (here: `δ ≥ 1 − ε`),
then for every agreement `x` of `Γ(ε)` there is a subgame perfect equilibrium with outcome
`(x, 0)`. -/
theorem exercise_128_1_a {m : ℕ} (hm : 0 < m) :
    ∃ δbar < 1, ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δbar ≤ δ → ∀ x : Fin (m + 1),
      ∃ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ∧
          agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 - 1 / m, by linarith [one_div_pos.mpr hm'], fun δ hδ0 hδ1 hδ x => ?_⟩
  exact ⟨_, exercise_128_1_a_profile hm hδ0 hδ1 hδ x⟩

/-! #### Exercise 128.1 [b]: every outcome, with punishments -/

/-- The proposals in a history (in order). -/
def proposalsIn (h : List (X ⊕ Bool)) : List X := h.filterMap Sum.getLeft?

theorem proposalsIn_rounds (xs : List X) : proposalsIn (rounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold proposalsIn at ih ⊢
    simp only [rounds_cons, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr, ih]

theorem proposalsIn_rounds_propose (xs : List X) (y : X) :
    proposalsIn (rounds xs ++ [Sum.inl y]) = xs ++ [y] := by
  rw [proposalsIn, List.filterMap_append, ← proposalsIn, proposalsIn_rounds]
  rfl

/-- If the proposer proposes `z` after `rounds xs` and `z` is rejected, the play continues in the
next period. -/
theorem cell_rounds_of_reject (s : Profile (altOffersForm X).Strategy) (xs : List X) (z : X)
    (hprop : (altOffersForm X).act s (rounds xs) (isNonterminal_rounds_of xs z) = Sum.inl z)
    (hrej : (altOffersForm X).act s (rounds xs ++ [Sum.inl z])
      (isNonterminal_rounds_propose xs z) = Sum.inr false) :
    cellFrom s (rounds xs) (rounds_mem xs) = cellFrom s (rounds (xs ++ [z])) (rounds_mem _) := by
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s xs (isNonterminal_rounds_of xs z)
  rw [hprop, Sum.inl.injEq] at hx
  subst hx
  rw [hc]
  rcases cellFrom_propose_cases s xs z with ⟨hacc, _⟩ | ⟨_, h⟩
  · rw [hrej] at hacc
    exact absurd hacc (by simp)
  · exact h

/-- The other player. -/
def otherPlayer (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem otherPlayer_ne (i : Fin 2) : otherPlayer i ≠ i := by
  rcases fin_two_cases i with rfl | rfl <;> decide

theorem otherPlayer_proposerAt (n : ℕ) : otherPlayer (proposerAt n) = responderAt n := by
  by_cases h : Even n <;> simp [otherPlayer, proposerAt, responderAt, h]

theorem otherPlayer_responderAt (n : ℕ) : otherPlayer (responderAt n) = proposerAt n := by
  by_cases h : Even n <;> simp [otherPlayer, proposerAt, responderAt, h]

/-- The first deviation from a path of play: along the path the proposal of period `t` is
`path t`, and it is accepted iff `agree t`. Scanning the rejected proposals `ys` from period `t`
on, the first proposal off the path makes its proposer the deviator, and the rejection of a
proposal that should have been accepted makes the responder the deviator. -/
def firstDevFrom [DecidableEq X] (path : ℕ → X) (agree : ℕ → Bool) : ℕ → List X → Option (Fin 2)
  | _, [] => none
  | t, y :: ys => if y ≠ path t then some (proposerAt t) else if agree t then some (responderAt t)
      else firstDevFrom path agree (t + 1) ys

variable [DecidableEq X]

theorem firstDevFrom_append_of_some (path : ℕ → X) (agree : ℕ → Bool) {i : Fin 2} :
    ∀ (t : ℕ) (xs ys : List X), firstDevFrom path agree t xs = some i →
      firstDevFrom path agree t (xs ++ ys) = some i
  | _, [], _, h => by simp [firstDevFrom] at h
  | t, x :: xs, ys, h => by
    simp only [firstDevFrom, List.cons_append] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact h
    · exact h
    · exact firstDevFrom_append_of_some path agree (t + 1) xs ys h

theorem firstDevFrom_append_of_none (path : ℕ → X) (agree : ℕ → Bool) :
    ∀ (t : ℕ) (xs ys : List X), firstDevFrom path agree t xs = none →
      firstDevFrom path agree t (xs ++ ys) = firstDevFrom path agree (t + xs.length) ys
  | _, [], _, _ => by simp
  | t, x :: xs, ys, h => by
    simp only [firstDevFrom, List.cons_append] at h ⊢
    split_ifs at h ⊢ with h1 h2
    rw [firstDevFrom_append_of_none path agree (t + 1) xs ys h, List.length_cons]
    congr 1
    ring

theorem firstDevFrom_singleton (path : ℕ → X) (agree : ℕ → Bool) (t : ℕ) (y : X) :
    firstDevFrom path agree t [y] = if y ≠ path t then some (proposerAt t)
      else if agree t then some (responderAt t) else none := by
  simp only [firstDevFrom]

theorem firstDevFrom_none_agree (path : ℕ → X) (agree : ℕ → Bool) :
    ∀ (t : ℕ) (xs : List X), firstDevFrom path agree t xs = none →
      ∀ k < xs.length, agree (t + k) = false
  | _, [], _, k, hk => absurd hk (by simp)
  | t, x :: xs, h, k, hk => by
    simp only [firstDevFrom] at h
    split_ifs at h with h1 h2
    rcases k with _ | k
    · simpa using h2
    · have := firstDevFrom_none_agree path agree (t + 1) xs h k (by simpa using hk)
      rwa [show t + 1 + k = t + (k + 1) by ring] at this

/-- The path of play leading to the outcome `z` in Exercise 128.1 [b]: before the period of
agreement each proposer demands the whole pie (and is rejected); in the period of agreement the
agreement is proposed (and accepted). For `z = D` the whole-pie demands go on forever. -/
def gridPath (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (t : ℕ) : Fin (m + 1) :=
  match z with
  | some (x, T) => if t = T then x else gridB m (proposerAt t)
  | none => gridB m (proposerAt t)

/-- Whether the path of play to `z` reaches agreement in period `t`. -/
def gridAgree (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (t : ℕ) : Bool :=
  match z with
  | some (_, T) => decide (t = T)
  | none => false

/-- The first deviation from the path to `z` in the rejected proposals `xs`. -/
def gridDev (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) : Option (Fin 2) :=
  firstDevFrom (gridPath m z) (gridAgree m z) 0 xs

/-- The proposal after the rejected proposals `xs`: on the path, the path's proposal; after a
deviation by `i`, the whole pie to the other player (the stationary equilibrium of [a] for
`x = bʲ`, `j ≠ i`, which gives the deviator nothing). -/
def gridProp (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) : Fin (m + 1) :=
  match gridDev m z xs with
  | some i => gridB m (otherPlayer i)
  | none => gridPath m z xs.length

/-- The acceptance rule after the rejected proposals `xs` and the proposal `y`: after a deviation
by `i`, accept iff the share is at least that of `bʲ`, `j ≠ i`; on the path, accept the path's
proposal iff the path agrees now, and answer any other proposal (a deviation of the proposer) as
in the equilibrium punishing the proposer (accept only the whole pie). -/
def gridAccept (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) : Prop :=
  match gridDev m z xs with
  | some i => gridShare m (responderAt xs.length) (gridB m (otherPlayer i)) ≤
      gridShare m (responderAt xs.length) y
  | none => if y = gridPath m z xs.length then gridAgree m z xs.length = true
      else gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
        gridShare m (responderAt xs.length) y

/-- The member of `(X × T) ∪ {D}` reached from `rounds xs`: after a deviation by `i`, `(bʲ, t)`;
on the path, `z`. -/
def gridV (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) :
    Option (Fin (m + 1) × ℕ) :=
  match gridDev m z xs with
  | some i => some (gridB m (otherPlayer i), xs.length)
  | none => z

open Classical in
/-- The profile of Exercise 128.1 [b] supporting the outcome `z`. -/
noncomputable def gridDevProfile (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) :
    Profile (altOffersForm (Fin (m + 1))).Strategy :=
  altProfile (fun h => gridProp m z (proposalsIn h))
    (fun h => decide (gridAccept m z (proposalsIn h).dropLast ((proposalsIn h).getLastD 0)))

theorem gridDevProfile_act_rounds (m : ℕ) (z : Option (Fin (m + 1) × ℕ))
    (xs : List (Fin (m + 1))) (hn : (altOffersForm (Fin (m + 1))).IsNonterminal (rounds xs)) :
    (altOffersForm (Fin (m + 1))).act (gridDevProfile m z) (rounds xs) hn =
      Sum.inl (gridProp m z xs) := by
  rw [gridDevProfile, act_altProfile, altChoice_rounds, proposalsIn_rounds]

open Classical in
theorem gridDevProfile_act_propose (m : ℕ) (z : Option (Fin (m + 1) × ℕ))
    (xs : List (Fin (m + 1))) (y : Fin (m + 1))
    (hn : (altOffersForm (Fin (m + 1))).IsNonterminal (rounds xs ++ [Sum.inl y])) :
    (altOffersForm (Fin (m + 1))).act (gridDevProfile m z) (rounds xs ++ [Sum.inl y]) hn =
      Sum.inr (decide (gridAccept m z xs y)) := by
  rw [gridDevProfile, act_altProfile, altChoice_propose, proposalsIn_rounds_propose,
    List.dropLast_concat, List.getLastD_concat]

theorem gridDev_append (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = match gridDev m z xs with
      | some i => some i
      | none => if y ≠ gridPath m z xs.length then some (proposerAt xs.length)
          else if gridAgree m z xs.length then some (responderAt xs.length) else none := by
  unfold gridDev
  rcases h : firstDevFrom (gridPath m z) (gridAgree m z) 0 xs with _ | i
  · rw [firstDevFrom_append_of_none _ _ 0 xs [y] h, zero_add, firstDevFrom_singleton]
  · rw [firstDevFrom_append_of_some _ _ 0 xs [y] h]

/-- On the path to `z = (x, T)` the period is at most `T`. -/
theorem gridDev_none_le (m : ℕ) {x : Fin (m + 1)} {T : ℕ} {xs : List (Fin (m + 1))}
    (h : gridDev m (some (x, T)) xs = none) : xs.length ≤ T := by
  by_contra hlt
  have := firstDevFrom_none_agree _ _ 0 xs h T (by omega)
  simp [gridAgree] at this

theorem gridV_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) :
    gridV m z xs = some (gridB m (otherPlayer i), xs.length) := by
  simp [gridV, h]

theorem gridV_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) : gridV m z xs = z := by
  simp [gridV, h]

theorem gridProp_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) : gridProp m z xs = gridB m (otherPlayer i) := by
  simp [gridProp, h]

theorem gridProp_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) : gridProp m z xs = gridPath m z xs.length := by
  simp [gridProp, h]

theorem gridAccept_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) (y : Fin (m + 1)) :
    gridAccept m z xs y ↔ gridShare m (responderAt xs.length) (gridB m (otherPlayer i)) ≤
      gridShare m (responderAt xs.length) y := by
  simp [gridAccept, h]

theorem gridAccept_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (y : Fin (m + 1)) :
    gridAccept m z xs y ↔ if y = gridPath m z xs.length then gridAgree m z xs.length = true
      else gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
        gridShare m (responderAt xs.length) y := by
  simp only [gridAccept, h]

theorem gridDev_append_of_some {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    {i : Fin 2} (h : gridDev m z xs = some i) (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = some i := by
  rw [gridDev_append, h]

theorem gridDev_append_of_none {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (y : Fin (m + 1)) :
    gridDev m z (xs ++ [y]) = if y ≠ gridPath m z xs.length then some (proposerAt xs.length)
      else if gridAgree m z xs.length then some (responderAt xs.length) else none := by
  rw [gridDev_append, h]

theorem gridPath_of_not_agree {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {n : ℕ}
    (h : gridAgree m z n = false) : gridPath m z n = gridB m (proposerAt n) := by
  rcases z with _ | ⟨x, T⟩
  · rfl
  · simp only [gridAgree, decide_eq_false_iff_not] at h
    simp [gridPath, h]

theorem eq_of_gridAgree {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {n : ℕ}
    (h : gridAgree m z n = true) : z = some (gridPath m z n, n) := by
  rcases z with _ | ⟨x, T⟩
  · simp [gridAgree] at h
  · simp only [gridAgree, decide_eq_true_eq] at h
    subst h
    simp [gridPath]

/-- One period along the path without agreement: the path's proposal is made and rejected, and
the play is still on the path. -/
theorem gridDevProfile_step {m : ℕ} {z : Option (Fin (m + 1) × ℕ)} {xs : List (Fin (m + 1))}
    (h : gridDev m z xs = none) (ha : gridAgree m z xs.length = false) :
    cellFrom (gridDevProfile m z) (rounds xs) (rounds_mem xs) =
        cellFrom (gridDevProfile m z) (rounds (xs ++ [gridPath m z xs.length])) (rounds_mem _) ∧
      gridDev m z (xs ++ [gridPath m z xs.length]) = none := by
  refine ⟨cell_rounds_of_reject _ xs _ ?_ ?_, ?_⟩
  · rw [gridDevProfile_act_rounds, gridProp_of_none h]
  · rw [gridDevProfile_act_propose]
    simp [gridAccept_of_none h, ha]
  · rw [gridDev_append_of_none h]
    simp [ha]

/-- The member of `(X × T) ∪ {D}` reached from every history of type I is `gridV`. -/
theorem gridDevProfile_cell {m : ℕ} (z : Option (Fin (m + 1) × ℕ)) (xs : List (Fin (m + 1))) :
    cellFrom (gridDevProfile m z) (rounds xs) (rounds_mem xs) = gridV m z xs := by
  rcases hd : gridDev m z xs with _ | i
  · rw [gridV_of_none hd]
    rcases z with _ | ⟨x, T⟩
    · -- perpetual disagreement
      have key : ∀ (d : ℕ) (ys : List (Fin (m + 1))) (w : Fin (m + 1)),
          gridDev m none ys = none →
          cellFrom (gridDevProfile m none) (rounds ys) (rounds_mem ys) =
            some (w, ys.length + d) → False := by
        intro d
        induction d with
        | zero =>
          intro ys w h hc
          obtain ⟨e, -⟩ := gridDevProfile_step h rfl
          rw [e] at hc
          have := le_of_cellFrom_rounds _ _ hc
          simp at this
        | succ d ih =>
          intro ys w h hc
          obtain ⟨e, h'⟩ := gridDevProfile_step h rfl
          rw [e] at hc
          exact ih _ w h' (by rw [hc]; simp; ring)
      rcases cellFrom_rounds_cases (gridDevProfile m none) xs with hn | ⟨w, j, hw⟩
      · exact hn
      · exact (key j xs w hd hw).elim
    · have hle := gridDev_none_le m hd
      have key : ∀ (d : ℕ) (ys : List (Fin (m + 1))), gridDev m (some (x, T)) ys = none →
          ys.length + d = T →
          cellFrom (gridDevProfile m (some (x, T))) (rounds ys) (rounds_mem ys) =
            some (x, T) := by
        intro d
        induction d with
        | zero =>
          intro ys h hl
          simp only [add_zero] at hl
          have hpath : gridPath m (some (x, T)) ys.length = x := by simp [gridPath, hl]
          have hc : cellFrom (gridDevProfile m (some (x, T))) (rounds ys) (rounds_mem ys) =
              some (x, ys.length) := cell_rounds_of_acts _ ys x
            (by rw [gridDevProfile_act_rounds, gridProp_of_none h, hpath])
            (by
              rw [gridDevProfile_act_propose]
              simp [gridAccept_of_none h, gridPath, gridAgree, hl])
          rw [hc, hl]
        | succ d ih =>
          intro ys h hl
          have ha : gridAgree m (some (x, T)) ys.length = false := by
            simp [gridAgree]
            omega
          obtain ⟨e, h'⟩ := gridDevProfile_step h ha
          rw [e]
          exact ih _ h' (by simp; omega)
      obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
      exact key d xs hd hd'.symm
  · rw [gridV_of_some hd]
    refine cell_rounds_of_acts _ xs _ ?_ ?_
    · rw [gridDevProfile_act_rounds, gridProp_of_some hd]
    · rw [gridDevProfile_act_propose]
      simp [gridAccept_of_some hd]

/-- The profile supporting `z` is a subgame perfect equilibrium of `Γ(ε)` when `δ ≥ 1 − ε`. -/
theorem gridDevProfile_isSubgamePerfect {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hδ : 1 - 1 / m ≤ δ) (z : Option (Fin (m + 1) × ℕ)) :
    (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect (gridDevProfile m z) := by
  have hrefl := fun i => ((gridGame m δ hδ0 hδ1).isBargainingPref i).isPreference.refl
  have hpr : ∀ n : ℕ, proposerAt n ≠ responderAt n := fun n => (responderAt_ne_proposerAt n).symm
  refine isSubgamePerfect_of_cellsD _ _ (gridAccept m z) (gridV m z)
    (fun xs y => gridDevProfile_act_propose m z xs y _) (gridDevProfile_cell z)
    (fun xs y => ?_) (fun xs y hR => ?_) (fun xs y hR => ?_)
  · rcases hd : gridDev m z xs with _ | i
    · rw [gridV_of_none hd]
      by_cases hy : y = gridPath m z xs.length
      · cases ha : gridAgree m z xs.length
        · have hR : ¬gridAccept m z xs y := by simp [gridAccept_of_none hd, hy, ha]
          have hV' : gridV m z (xs ++ [y]) = z :=
            gridV_of_none (by rw [gridDev_append_of_none hd]; simp [hy, ha])
          simp only [hR, ↓reduceIte, hV']
          exact hrefl _ _
        · have hR : gridAccept m z xs y := by simp [gridAccept_of_none hd, hy, ha]
          simp only [hR, ↓reduceIte]
          rw [eq_of_gridAgree ha, ← hy]
          exact hrefl _ _
      · have hV' : gridV m z (xs ++ [y]) =
            some (gridB m (responderAt xs.length), xs.length + 1) := by
          rw [gridV_of_some (i := proposerAt xs.length)
            (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
          simp
        split_ifs with hR
        · rw [gridAccept_of_none hd] at hR
          simp only [hy, ↓reduceIte] at hR
          rw [gridShare_gridB_self hm] at hR
          refine grid_zero' m hδ0 hδ1 ?_ z xs.length
          have h1 := gridShare_add m xs.length y
          have h2 := gridShare_le_one m (responderAt xs.length) y
          have h3 := gridShare_nonneg m (proposerAt xs.length) y
          linarith
        · rw [hV']
          exact grid_zero hm hδ0 hδ1 (hpr _) z _
    · rw [gridV_of_some hd, gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      split_ifs with hR
      · exact grid_P_acc m hδ0 hδ1 ((gridAccept_of_some hd y).mp hR)
      · exact ((gridGame m δ hδ0 hδ1).isBargainingPref _).time_valuable _ _
  · rcases hd : gridDev m z xs with _ | i
    · by_cases hy : y = gridPath m z xs.length
      · have ha : gridAgree m z xs.length = true := by
          have := (gridAccept_of_none hd y).mp hR
          simpa [hy] using this
        rw [gridV_of_some (i := responderAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy, ha]), otherPlayer_responderAt]
        exact grid_zero hm hδ0 hδ1 (hpr _).symm _ _
      · have hR' := (gridAccept_of_none hd y).mp hR
        simp only [hy, ↓reduceIte] at hR'
        rw [gridV_of_some (i := proposerAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
        simp only [List.length_append, List.length_singleton]
        exact grid_A m hδ0 hδ1 hR'
    · rw [gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      exact grid_A m hδ0 hδ1 ((gridAccept_of_some hd y).mp hR)
  · rcases hd : gridDev m z xs with _ | i
    · by_cases hy : y = gridPath m z xs.length
      · have ha : gridAgree m z xs.length = false := by
          by_contra ha
          simp only [Bool.not_eq_false] at ha
          exact hR ((gridAccept_of_none hd y).mpr (by simp [hy, ha]))
        rw [gridV_of_none (by rw [gridDev_append_of_none hd]; simp [hy, ha]), hy,
          gridPath_of_not_agree ha]
        exact grid_zero hm hδ0 hδ1 (hpr _).symm _ _
      · have hR' : ¬gridShare m (responderAt xs.length) (gridB m (responderAt xs.length)) ≤
            gridShare m (responderAt xs.length) y := fun h =>
          hR ((gridAccept_of_none hd y).mpr (by simp only [hy, ↓reduceIte]; exact h))
        rw [gridV_of_some (i := proposerAt xs.length)
          (by rw [gridDev_append_of_none hd]; simp [hy]), otherPlayer_proposerAt]
        simp only [List.length_append, List.length_singleton]
        exact grid_B hm hδ0 hδ1 hδ hR'
    · rw [gridV_of_some (gridDev_append_of_some hd y)]
      simp only [List.length_append, List.length_singleton]
      exact grid_B hm hδ0 hδ1 hδ fun h => hR ((gridAccept_of_some hd y).mpr h)

theorem gridDevProfile_outcome (m : ℕ) (z : Option (Fin (m + 1) × ℕ)) :
    agreementOf ((altOffersForm (Fin (m + 1))).outcome (gridDevProfile m z)).1 = z := by
  rw [agreementOf_outcome_eq_cellFrom, gridDevProfile_cell, gridV_of_none rfl]

/-- **Exercise 128.1 [b]** (O&R, p. 128). If `δ` is close enough to `1` (here: `δ ≥ 1 − ε`),
then for every outcome `z ∈ (X × T) ∪ {D}` there is a subgame perfect equilibrium of `Γ(ε)` with
outcome `z`. Along the path each proposer demands the whole pie (and is rejected) until the
period of agreement, in which the agreement is proposed and accepted (for `z = D` forever); the
first deviator `i` is punished by the equilibrium of [a] for `x = bʲ`, `j ≠ i`, which gives him
nothing. -/
theorem exercise_128_1_b {m : ℕ} (hm : 0 < m) :
    ∃ δbar < 1, ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δbar ≤ δ →
      ∀ z : Option (Fin (m + 1) × ℕ), ∃ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s ∧
          agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = z := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 - 1 / m, by linarith [one_div_pos.mpr hm'], fun δ hδ0 hδ1 hδ z => ?_⟩
  exact ⟨_, gridDevProfile_isSubgamePerfect hm hδ0 hδ1 hδ z, gridDevProfile_outcome m z⟩

/-! #### Exercise 128.1 [c]: as `ε → 0` the SPE payoffs converge to those of `Γ(0)` -/

/-- For every level `c ∈ [0, 1)` there is an agreement giving player `i` a share in
`(c, c + ε]`. -/
theorem grid_exists_share {m : ℕ} (hm : 0 < m) (i : Fin 2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ y : Fin (m + 1), c < gridShare m i y ∧ gridShare m i y ≤ c + 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcm : 0 ≤ c * m := mul_nonneg hc0 hm'.le
  have hfl := Nat.floor_le hcm
  have hlt := Nat.lt_floor_add_one (c * m)
  have hkm : ⌊c * m⌋₊ < m := (Nat.floor_lt hcm).mpr (by nlinarith)
  set k := ⌊c * m⌋₊ + 1 with hk
  have hkle : k ≤ m := by omega
  have hkR : ((k : ℕ) : ℝ) = (⌊c * m⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have key : c < (k : ℝ) / m ∧ (k : ℝ) / m ≤ c + 1 / m := by
    rw [lt_div_iff₀ hm', div_le_iff₀ hm', add_mul, one_div_mul_cancel hm'.ne', hkR]
    constructor <;> linarith
  rcases fin_two_cases i with rfl | rfl
  · exact ⟨⟨k, by omega⟩, by rw [gridShare_zero]; exact key.1, by rw [gridShare_zero]; exact key.2⟩
  · have e : gridShare m 1 ⟨m - k, by omega⟩ = (k : ℝ) / m := by
      rw [gridShare_one]
      simp only
      rw [Nat.cast_sub hkle]
      field_simp
      ring
    exact ⟨⟨m - k, by omega⟩, by rw [e]; exact key.1, by rw [e]; exact key.2⟩

theorem grid_contPay_mem (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : Profile (altOffersForm (Fin (m + 1))).Strategy) (xs : List (Fin (m + 1))) (i : Fin 2) :
    contPay δ (gridShare m i) s xs ∈ Set.Icc 0 1 := by
  rcases contPay_cases hδ0 s xs with h | ⟨x, j, h⟩
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h]
    have hj : δ ^ j ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have h0 := gridShare_nonneg m i x
    have h1 := gridShare_le_one m i x
    exact ⟨mul_nonneg (pow_nonneg hδ0.le j) h0, by nlinarith [pow_nonneg hδ0.le j]⟩

/-- The two players' continuation payoffs share at most one pie. -/
theorem grid_contPay_add (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : Profile (altOffersForm (Fin (m + 1))).Strategy) (xs : List (Fin (m + 1))) (n : ℕ) :
    contPay δ (gridShare m (proposerAt n)) s xs + contPay δ (gridShare m (responderAt n)) s xs ≤
      1 := by
  rcases contPay_cases hδ0 s xs with h | ⟨x, j, h⟩
  · rw [h, h]
    norm_num
  · rw [h, h, ← mul_add, gridShare_add]
    simpa using pow_le_one₀ (n := j) hδ0.le hδ1.le

theorem grid_contPay_mem_speValues {m : ℕ} {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ < 1}
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1)))
    (y : Fin (m + 1)) :
    contPay δ (gridShare m (responderAt xs.length)) s (xs ++ [y]) ∈
      speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) := by
  have := contPay_mem_speValues (δ := δ) (u := gridShare m) hs (xs ++ [y])
  simpa [proposerAt_succ] using this

theorem grid_speValues_subset (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) i ⊆ Set.Icc 0 1 := by
  rintro v ⟨s, -, xs, -, rfl⟩
  exact grid_contPay_mem m hδ0 hδ1 s xs i

/-- The step behind (123.2) in `Γ(ε)`: the proposer can offer the responder `r` a share in
`(δ Mᵣ, δ Mᵣ + ε]`, which `r` must accept, so the proposer gets at least `1 − δ Mᵣ − ε`. -/
theorem grid_lower {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1))) :
    1 - δ * speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) - 1 / m ≤
      contPay δ (gridShare m (proposerAt xs.length)) s xs := by
  set r := responderAt xs.length with hr
  have hsub := grid_speValues_subset m hδ0 hδ1 r
  have hbdd : BddAbove (speValues (gridGame m δ hδ0 hδ1) δ (gridShare m) r) :=
    ⟨1, fun _ hv => (hsub hv).2⟩
  have hmem := grid_contPay_mem_speValues hs xs
  have hS0 : 0 ≤ speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) r :=
    (hsub (hmem 0)).1.trans (le_csSup hbdd (hmem 0))
  have hS1 : speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) r ≤ 1 :=
    csSup_le ⟨_, hmem 0⟩ fun _ hv => (hsub hv).2
  obtain ⟨y, hy1, hy2⟩ := grid_exists_share hm r (mul_nonneg hδ0.le hS0)
    (by nlinarith)
  have hlt : δ * contPay δ (gridShare m r) s (xs ++ [y]) < gridShare m r y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_csSup hbdd (hmem y)) hδ0.le) hy1
  obtain ⟨-, hacc⟩ := spe_accept_of_lt hδ0 (gridGame_rep m hδ0 hδ1) hs xs y hlt
  have := spe_propPay_le hδ0 (gridGame_rep m hδ0 hδ1) hs xs y
  rw [hacc] at this
  have hsum := gridShare_add m xs.length y
  linarith

/-- The step behind (124.1) in `Γ(ε)`: the responder `r` can reject, which gives him at least
`δ mᵣ`, so the proposer gets at most `1 − δ mᵣ`. -/
theorem grid_upper (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (xs : List (Fin (m + 1))) :
    contPay δ (gridShare m (proposerAt xs.length)) s xs ≤
      1 - δ * speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) := by
  have hsub := grid_speValues_subset m hδ0 hδ1 (responderAt xs.length)
  have hbdd : BddBelow (speValues (gridGame m δ hδ0 hδ1) δ (gridShare m)
      (responderAt xs.length)) := ⟨0, fun _ hv => (hsub hv).1⟩
  obtain ⟨x, -, hx⟩ := contPay_eq_propPay (δ := δ) s xs (isNonterminal_rounds_of xs 0)
  have h1 := (spe_le_propPay hδ0 (gridGame_rep m hδ0 hδ1) hs xs x).2
  rw [← hx] at h1
  have hinf : speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) (responderAt xs.length) ≤
      contPay δ (gridShare m (responderAt xs.length)) s (xs ++ [x]) :=
    csInf_le hbdd (grid_contPay_mem_speValues hs xs x)
  have hsum := grid_contPay_add m hδ0 hδ1 s xs xs.length
  have := mul_le_mul_of_nonneg_left hinf hδ0.le
  linarith

/-- The bounds of the Shaked-Sutton argument in `Γ(ε)`: with `Mᵢ`, `mᵢ` the supremum and
infimum of `i`'s SPE payoffs as proposer, `(1 − δ²) mᵢ ≥ 1 − δ − ε` and
`(1 − δ²) Mᵢ ≤ 1 − δ + δ ε` (the bounds of `Γ(0)`, `mᵢ = Mᵢ = 1/(1 + δ)`, up to `ε/(1 − δ²)`). -/
theorem grid_spe_bounds {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) (i : Fin 2) :
    1 - δ - 1 / m ≤ (1 - δ ^ 2) * speInf (gridGame m δ hδ0 hδ1) δ (gridShare m) i ∧
      (1 - δ ^ 2) * speSup (gridGame m δ hδ0 hδ1) δ (gridShare m) i ≤ 1 - δ + δ * (1 / m) := by
  set G := gridGame m δ hδ0 hδ1
  have hne : ∀ j : Fin 2, (speValues G δ (gridShare m) j).Nonempty := by
    intro j
    obtain ⟨xs, hxs⟩ := exists_proposerAt j (0 : Fin (m + 1))
    exact ⟨_, s, hs, xs, hxs, rfl⟩
  have hbA : ∀ j, BddAbove (speValues G δ (gridShare m) j) := fun j =>
    ⟨1, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).2⟩
  have hbB : ∀ j, BddBelow (speValues G δ (gridShare m) j) := fun j =>
    ⟨0, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).1⟩
  -- the four inequalities
  have hL : ∀ j k : Fin 2, (∀ n, proposerAt n = j → responderAt n = k) →
      1 - δ * speSup G δ (gridShare m) k - 1 / m ≤ speInf G δ (gridShare m) j := by
    intro j k hjk
    refine le_csInf (hne j) ?_
    rintro v ⟨s', hs', xs, hp, rfl⟩
    have := grid_lower hm hδ0 hδ1 hs' xs
    rwa [hp, hjk _ hp] at this
  have hU : ∀ j k : Fin 2, (∀ n, proposerAt n = j → responderAt n = k) →
      speSup G δ (gridShare m) j ≤ 1 - δ * speInf G δ (gridShare m) k := by
    intro j k hjk
    refine csSup_le (hne j) ?_
    rintro v ⟨s', hs', xs, hp, rfl⟩
    have := grid_upper m hδ0 hδ1 hs' xs
    rwa [hp, hjk _ hp] at this
  have h01 : ∀ n, proposerAt n = 0 → responderAt n = 1 := fun n h =>
    (proposerAt_eq_zero_iff n).mp h
  have h10 : ∀ n, proposerAt n = 1 → responderAt n = 0 := fun n h =>
    (proposerAt_eq_one_iff n).mp h
  have L0 := hL 0 1 h01
  have L1 := hL 1 0 h10
  have U0 := hU 0 1 h01
  have U1 := hU 1 0 h10
  have hδ := hδ0.le
  rcases fin_two_cases i with rfl | rfl
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left U1 hδ]
    · nlinarith [mul_le_mul_of_nonneg_left L1 hδ]
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left U0 hδ]
    · nlinarith [mul_le_mul_of_nonneg_left L0 hδ]

/-- **Exercise 128.1 [c]** (O&R, p. 128), with explicit bounds: if `ε = 1/m < (1 − δ)²` then in
every subgame perfect equilibrium of `Γ(ε)` agreement is reached immediately, on an agreement `x`
whose shares are within `ε/(1 − δ²)` of `1/(1 + δ)` and `δ/(1 + δ)`. -/
theorem exercise_128_1_c_bounds {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 1 / (m : ℝ) < (1 - δ) ^ 2) {s : Profile (altOffersForm (Fin (m + 1))).Strategy}
    (hs : (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s) :
    ∃ x : Fin (m + 1), agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0) ∧
      |gridShare m 0 x - 1 / (1 + δ)| ≤ (1 / m) / (1 - δ ^ 2) ∧
      |gridShare m 1 x - δ / (1 + δ)| ≤ (1 / m) / (1 - δ ^ 2) := by
  set G := gridGame m δ hδ0 hδ1
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  obtain ⟨hl0, hu0⟩ := grid_spe_bounds hm hδ0 hδ1 hs 0
  obtain ⟨hl1, -⟩ := grid_spe_bounds hm hδ0 hδ1 hs 1
  have hbB : ∀ j, BddBelow (speValues G δ (gridShare m) j) := fun j =>
    ⟨0, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).1⟩
  have hbA : ∀ j, BddAbove (speValues G δ (gridShare m) j) := fun j =>
    ⟨1, fun _ hv => (grid_speValues_subset m hδ0 hδ1 j hv).2⟩
  have hmem0 : contPay δ (gridShare m 0) s [] ∈ speValues G δ (gridShare m) 0 :=
    contPay_mem_speValues (δ := δ) (u := gridShare m) hs []
  have hv0l : speInf G δ (gridShare m) 0 ≤ contPay δ (gridShare m 0) s [] :=
    csInf_le (hbB 0) hmem0
  have hv0u : contPay δ (gridShare m 0) s [] ≤ speSup G δ (gridShare m) 0 :=
    le_csSup (hbA 0) hmem0
  obtain ⟨x, hx, hc⟩ := cellFrom_rounds_eq s [] (isNonterminal_rounds_of [] (0 : Fin (m + 1)))
  rcases cellFrom_propose_cases s [] x with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h] at hc
    have hv : contPay δ (gridShare m 0) s [] = gridShare m 0 x := by
      rw [contPay_of_some hδ0 _ (j := 0) (by rw [hc]; rfl)]
      simp
    rw [hv] at hv0l hv0u
    have hsum := gridShare_add m 0 x
    simp only [proposerAt, responderAt, Even.zero, ↓reduceIte] at hsum
    have e1 : 1 / (1 + δ) = (1 - δ) / (1 - δ ^ 2) := by
      field_simp
      ring
    have e2 : δ / (1 + δ) = 1 - (1 - δ) / (1 - δ ^ 2) := by
      field_simp
      ring
    have hlo : (1 - δ - 1 / m) / (1 - δ ^ 2) ≤ gridShare m 0 x := by
      rw [div_le_iff₀ hd2]
      nlinarith
    have hhi : gridShare m 0 x ≤ (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) := by
      rw [le_div_iff₀ hd2]
      nlinarith
    have hm1 : (0 : ℝ) ≤ 1 / m := by positivity
    have hδm : δ * (1 / m) ≤ 1 / m := by nlinarith
    refine ⟨x, by rw [agreementOf_outcome_eq_cellFrom, hc]; rfl, ?_, ?_⟩
    · rw [e1, abs_le]
      constructor
      · rw [sub_div] at hlo
        linarith
      · have : (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) ≤
            (1 - δ) / (1 - δ ^ 2) + 1 / m / (1 - δ ^ 2) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hd2.le
        linarith
    · rw [e2, abs_le]
      constructor
      · have : (1 - δ + δ * (1 / m)) / (1 - δ ^ 2) ≤
            (1 - δ) / (1 - δ ^ 2) + 1 / m / (1 - δ ^ 2) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hd2.le
        linarith
      · rw [sub_div] at hlo
        linarith
  · exfalso
    rw [h] at hc
    -- player 1's payoff is at most `δ (1 − m₂)`
    have hpay : contPay δ (gridShare m 0) s [] = δ * contPay δ (gridShare m 0) s [x] := by
      simp only [contPay, hc, List.length_nil, pow_zero, div_one, List.nil_append,
        List.length_singleton, pow_one]
      rcases hcx : cellFrom s (rounds [x]) (rounds_mem _) with _ | ⟨y, k⟩
      · simp
      · simp only [discVal_some]
        field_simp
    have hmem1 : contPay δ (gridShare m 1) s [x] ∈ speValues G δ (gridShare m) 1 := by
      have := contPay_mem_speValues (δ := δ) (u := gridShare m) hs [x]
      simpa [proposerAt] using this
    have hm1 : speInf G δ (gridShare m) 1 ≤ contPay δ (gridShare m 1) s [x] :=
      csInf_le (hbB 1) hmem1
    have hsum := grid_contPay_add m hδ0 hδ1 s [x] 1
    simp only [proposerAt, responderAt, Nat.not_even_one, ↓reduceIte] at hsum
    rw [hpay] at hv0l
    have h3 : (1 - δ ^ 2) * contPay δ (gridShare m 0) s [x] ≤
        (1 - δ ^ 2) * (1 - speInf G δ (gridShare m) 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd2.le
    nlinarith

/-- **Exercise 128.1 [c]** (O&R, p. 128). For every `δ ∈ (0, 1)` and `η > 0` there is `ε̄ > 0`
such that if `ε = 1/m < ε̄` then, for each player `i`, the difference between `i`'s payoff in
every subgame perfect equilibrium of `Γ(ε)` and his payoff in the unique subgame perfect
equilibrium of `Γ(0)` (the split-the-pie game `linPieGame` with `δ₁ = δ₂ = δ`, Example 125.1)
is less than `η`, and agreement is reached immediately. (`ε̄ = min ((1 − δ)², η (1 − δ²))`.) -/
theorem exercise_128_1_c {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ εbar > 0, ∀ m : ℕ, 0 < m → 1 / (m : ℝ) < εbar →
      ∀ s : Profile (altOffersForm (Fin (m + 1))).Strategy,
        (gridGame m δ hδ0 hδ1).toExtensiveGame.IsSubgamePerfect s →
        (∃ x, agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1 = some (x, 0)) ∧
        ∀ s0 : Profile (altOffersForm Pie).Strategy,
          (linPieGame (fun _ => δ) (fun _ => hδ0) (fun _ => hδ1)).toExtensiveGame.IsSubgamePerfect
            s0 → ∀ i : Fin 2,
            |discVal δ (gridShare m i) (agreementOf ((altOffersForm (Fin (m + 1))).outcome s).1) -
              discVal δ (fun y : Pie => y.1 i) (agreementOf ((altOffersForm Pie).outcome s0).1)| <
              η := by
  have hd2 : 0 < 1 - δ ^ 2 := by nlinarith
  refine ⟨min ((1 - δ) ^ 2) (η * (1 - δ ^ 2)), lt_min (by nlinarith) (mul_pos hη hd2),
    fun m hm hε s hs => ?_⟩
  obtain ⟨x, hx, h0, h1⟩ := exercise_128_1_c_bounds hm hδ0 hδ1
    (lt_of_lt_of_le hε (min_le_left _ _)) hs
  have hεη : 1 / (m : ℝ) / (1 - δ ^ 2) < η := by
    rw [div_lt_iff₀ hd2]
    exact lt_of_lt_of_le hε (min_le_right _ _)
  refine ⟨⟨x, hx⟩, fun s0 hs0 i => ?_⟩
  obtain ⟨hout, ha⟩ := claim_7_3_w_outcome (fun _ => hδ0) (fun _ => hδ1) hs0
  have hw := (claim_7_3_w hδ0 hδ1).1
  rw [hx, hout, discVal_some, discVal_some, pow_zero, one_mul, one_mul]
  have hsum := (ex125x fun _ => δ).add_eq_one
  rcases fin_two_cases i with rfl | rfl
  · rw [ha, hw]
    exact lt_of_le_of_lt h0 hεη
  · have e : (ex125x fun _ => δ).1 1 = δ / (1 + δ) := by
      have h0' : (ex125x fun _ => δ).1 0 = 1 / (1 + δ) := by rw [ha, hw]
      have h1d : (1 : ℝ) + δ ≠ 0 := by linarith
      rw [show (ex125x fun _ => δ).1 1 = 1 - (ex125x fun _ => δ).1 0 by linarith, h0',
        eq_div_iff h1d, sub_mul, one_div_mul_cancel h1d]
      ring
    rw [e]
    exact lt_of_le_of_lt h1 hεη

end OR.BargainingGames
