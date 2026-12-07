/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Recall
import ORImperfectInformation.Equivalence

/-!
# Mixed and behavioral strategies (O&R §11.4, pp. 212-216)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.4. Throughout, the game form
is finite (`hfin : H` finite, a finite type of actions, the empty history nonterminal) and
`T = F.toMWG hfin h0 u` is its MWG tree (Recall.lean; `u` are the payoffs, used only by
expected payoffs).

## Definitions

* **Definition 212.1.** A *mixed strategy* of player `i` is, following the project's decision to
  use MWG's representation for finite games, a probability vector `σ` on the pure strategies of
  the MWG tree (`MWG.NoncooperativeGames.IsMixedStrategy`), which correspond to O&R's pure
  strategies (`toMWGStrategy`); `definition_212_1_mixed` restates it as a probability on O&R's
  pure strategies. A *behavioral strategy* is a family `β : F.InfoSet i → A → ℝ` of
  probability vectors on `A(Iᵢ)`, one for each information set (`IsBehavioral`;
  "independent" is built into the product formula for outcomes), with `βᵢ(h)(a)` = `behavAt`.
  `toMWGBeh`/`fromMWGBeh` translate them to and from MWG behaviour strategies
  (`isBehavioral_iff_toMWGBeh`, `isBehavioral_fromMWGBeh`).
* **Outcomes.** `outcomeProb s z` is `O(s)(z)` for a pure profile (the O&R outcome lottery,
  Basic.lean). The link to MWG: `outcomeProb_eq_reach`, the probability of a terminal history
  under a pure profile is MWG's reach probability of the reversed history
  (`reach_mul_expectFrom` is the induction). `mixedOutcome σ z` (MWG's `mixedOutcome`) is
  `O(σ)(z)` for a mixed profile, `behavOutcome β z` for a behavioral profile; `mixedWeight σ h`
  is `πᵢ(h)` and `behavWeight i β h` is player `i`'s own factor `∏ βᵢ(h')(a)` along `h`.
  Expected payoffs: `mixedPayoff`, `behavPayoff` (sums over the terminal histories `termSet`).
* **Claim 11.4.e.** `OutcomeEquivalent i σ β` (mixed and behavioral; also
  `MixedOutcomeEquivalent` and `BehavOutcomeEquivalent`): the same outcome against every
  collection of pure strategies of the other players (`mixedAgainst` is `O(σᵢ, s₋ᵢ)`).
  `outcomeEquivalent_of_realizationEquivalent` and `outcomeEquivalent_of_weight` obtain it from
  MWG; conversely `OutcomeEquivalent.weight_mul` (through the factorisation
  `O = (i's own factor) · othersWeight`, `behavOutcome_update_eq`, `mixedAgainst_eq`) recovers
  equal weights where the others reach the history.

## Results

* `claim_11_4_b` (`πᵢ(h)` is the total probability of the pure strategies consistent with `h`,
  and `1` if `i` never moves in `h`), `claim_11_4_c` (`O(σ)(z) = ∏_{i ∈ N ∪ {c}} πᵢ(z)`, the
  definition through pure profiles, and a probability distribution on `Z`), `claim_11_4_d`
  (the product formula for `O(β)`, and a probability distribution on `Z`).
* `claim_11_4_g`: without absent-mindedness every behavioral strategy has the outcome-equivalent
  mixed strategy `σᵢ(sᵢ) = ∏_{Iᵢ} βᵢ(Iᵢ)(sᵢ(Iᵢ))` (MWG `kuhn_behavior_to_mixed` through the
  bridge).
* **Proposition 214.1** (`proposition_214_1`): with perfect recall every mixed strategy has an
  outcome-equivalent behavioral strategy (MWG `kuhn_mixed_to_behavior` through the bridge; not
  re-proved). The steps of the printed proof: `claim_11_4_i` (`πᵢ(h) = πᵢ(h')` and
  `πᵢ(h, a) = πᵢ(h', a)` within an information set), `claim_11_4_j` (`βᵢ(Iᵢ)(a) =
  πᵢ(h, a)/πᵢ(h)` is well defined, sums to one, and its value when `πᵢ(h) = 0` is immaterial),
  `claim_11_4_k` (the product telescopes to `πᵢ(z)`).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-- Along a path, a zero reach probability stays zero. -/
theorem reach_eq_zero_of_suffix {I H : Type*} (G : MWG.NoncooperativeGames.ExtensiveForm I A H)
    {f : H → A → ℝ} {x y : List A} (hxy : x <:+ y) (h : G.reach f x = 0) : G.reach f y = 0 := by
  obtain ⟨t, rfl⟩ := hxy
  induction t with
  | nil => simpa using h
  | cons a t ih => rw [List.cons_append, MWG.NoncooperativeGames.ExtensiveForm.reach_cons, ih,
      zero_mul]

/-- Two one-step extensions of `h` that are both initial segments of `k` coincide. -/
theorem eq_of_append_singleton_prefix {h k : List A} {a b : A} (ha : h ++ [a] <+: k)
    (hb : h ++ [b] <+: k) : a = b := by
  have e : h ++ [a] = h ++ [b] := by
    refine (List.prefix_of_prefix_length_le ha hb (by simp)).eq_of_length (by simp)
  simpa using e

theorem reverse_append_singleton (h : List A) (a : A) : (h ++ [a]).reverse = a :: h.reverse := by
  simp

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

/-! ### Definition 212.1: behavioral strategies -/

/-- **Definition 212.1** (O&R, p. 212), behavioral strategies. A *behavioral strategy* of player
`i` is a collection `(βᵢ(Iᵢ))_{Iᵢ ∈ 𝓘ᵢ}` of probability measures, `βᵢ(Iᵢ)` on `A(Iᵢ)`: here
`β S a ≥ 0` is the probability of `a` at the information set `S`, zero off `A(S)`, summing to
one (the measures are independent: outcomes multiply them, `claim_11_4_d`). -/
def IsBehavioral [Fintype A] (i : N) (β : F.InfoSet i → A → ℝ) : Prop :=
  ∀ S : F.InfoSet i, (∀ a, 0 ≤ β S a) ∧ (∀ a, a ∉ F.actionsAt S.1 → β S a = 0) ∧
    ∑ a, β S a = 1

/-- **Definition 212.1** (O&R, p. 212), notation: `βᵢ(h)(a)` is the probability `βᵢ(Iᵢ)(a)`
for the information set `Iᵢ` containing the history `h`. -/
def behavAt {i : N} (β : F.InfoSet i → A → ℝ) {h : List A} (hm : MovesAt F.base i h) (a : A) :
    ℝ :=
  β (F.infoOf hm) a

/-- `βᵢ(h)(a) = βᵢ(h')(a)` for `h, h'` in one information set. -/
theorem behavAt_info {i : N} (β : F.InfoSet i → A → ℝ) {h h' : List A}
    (hm : MovesAt F.base i h) (hh' : h' ∈ F.info h) (a : A) :
    F.behavAt β (F.info_movesAt i h hm h' hh') a = F.behavAt β hm a := by
  unfold behavAt
  rw [show F.infoOf (F.info_movesAt i h hm h' hh') = F.infoOf hm from
    Subtype.ext (F.info_eq i h hm h' hh')]

/-- A pure strategy `s` is consistent with the history `h` (O&R, p. 213; `ConsistentWith`,
Equivalence.lean): at every initial segment `(a¹, …, aˡ)` of `h` after which `i` moves, `s`
prescribes `aˡ⁺¹`. -/
theorem consistentWith_iff {i : N} (s : F.PureStrategy i) (h : List A) :
    F.ConsistentWith s h ↔
      ∀ p a, p ++ [a] <+: h → ∀ hm : MovesAt F.base i p, (s (F.infoOf hm)).1 = a := by
  refine ⟨fun hc p a hpa hm => ?_, fun hc p a hpa hm => ?_⟩
  · have := hc p a hpa hm
    rw [F.pick_info s hm] at this
    exact Option.some_injective _ this
  · rw [F.pick_info s hm, hc p a hpa hm]

/-- Every information set has an available action. -/
theorem exists_mem_actionsAt {j : N} (S : F.InfoSet j) : ∃ a, a ∈ F.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  obtain ⟨a, ha⟩ := hm.1.2
  exact ⟨a, by rw [F.actionsAt_info hm]; exact ha⟩

/-- Some pure strategy of player `j` (an available action at each information set). -/
noncomputable def somePure (j : N) : F.PureStrategy j :=
  fun S => ⟨_, (F.exists_mem_actionsAt S).choose_spec⟩

variable [DecidableEq A] [Fintype A]

/-- A pure strategy as the degenerate behavioral strategy. -/
def pureBehav {i : N} (s : F.PureStrategy i) : F.InfoSet i → A → ℝ :=
  fun S a => if (s S).1 = a then 1 else 0

/-- A pure strategy is a behavioral strategy. -/
theorem isBehavioral_pureBehav {i : N} (s : F.PureStrategy i) :
    F.IsBehavioral i (F.pureBehav s) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold pureBehav
    split_ifs <;> norm_num
  · have hne : (s S).1 ≠ a := fun e => ha (e ▸ (s S).2)
    simp [pureBehav, hne]
  · simp [pureBehav]

/-! ### The bridge: behavioral strategies and pure strategies of the MWG tree -/

variable (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The MWG pure strategy corresponding to `s` takes at the MWG information set `k` the action
`s` prescribes at the corresponding O&R information set. -/
theorem toMWGStrategy_apply {i : N} (s : F.PureStrategy i)
    (k : (F.toMWG hfin h0 u).InfoSetOf i) :
    (F.toMWGStrategy hfin h0 u i s k).1 = (s ((F.toMWGInfoSet hfin h0 u i).symm k)).1 := by
  obtain ⟨S, rfl⟩ := (F.toMWGInfoSet hfin h0 u i).surjective k
  simp only [toMWGStrategy, Equiv.piCongr_apply_apply, Equiv.subtypeEquivRight_apply_coe]
  rw [Equiv.symm_apply_apply]

open Classical in
/-- A behavioral strategy of `i` as MWG move probabilities at the MWG information sets (`0` at
the information sets of other players). -/
noncomputable def toMWGBeh {i : N} (β : F.InfoSet i → A → ℝ) : F.BridgeLabel hfin → A → ℝ :=
  fun k a => if hk : (F.toMWG hfin h0 u).player k = some i then
    β ((F.toMWGInfoSet hfin h0 u i).symm ⟨k, hk⟩) a else 0

theorem toMWGBeh_of {i : N} (β : F.InfoSet i → A → ℝ) {k : F.BridgeLabel hfin}
    (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u β k a = β ((F.toMWGInfoSet hfin h0 u i).symm ⟨k, hk⟩) a := by
  simp only [toMWGBeh, hk, ↓reduceDIte]

theorem toMWGBeh_toMWGInfoSet {i : N} (β : F.InfoSet i → A → ℝ) (S : F.InfoSet i) (a : A) :
    F.toMWGBeh hfin h0 u β (F.toMWGInfoSet hfin h0 u i S).1 a = β S a := by
  rw [F.toMWGBeh_of hfin h0 u β (F.toMWGInfoSet hfin h0 u i S).2]
  simp

/-- A MWG behaviour strategy of `i` read on O&R's information sets. -/
noncomputable def fromMWGBeh {i : N} (β : F.BridgeLabel hfin → A → ℝ) : F.InfoSet i → A → ℝ :=
  fun S a => β (F.toMWGInfoSet hfin h0 u i S).1 a

theorem toMWGBeh_fromMWGBeh {i : N} (β : F.BridgeLabel hfin → A → ℝ) {k : F.BridgeLabel hfin}
    (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u (F.fromMWGBeh hfin h0 u (i := i) β) k a = β k a := by
  rw [F.toMWGBeh_of hfin h0 u _ hk]
  simp [fromMWGBeh]

/-- **Definition 212.1** (O&R, p. 212) and MWG's Definition 7.E.2 agree: `β` is a behavioral
strategy iff its translation is a MWG behaviour strategy. -/
theorem isBehavioral_iff_toMWGBeh {i : N} (β : F.InfoSet i → A → ℝ) :
    F.IsBehavioral i β ↔ (F.toMWG hfin h0 u).IsBehaviorStrategy i (F.toMWGBeh hfin h0 u β) := by
  constructor
  · intro hβ k hk
    obtain ⟨S, hS⟩ := (F.toMWGInfoSet hfin h0 u i).surjective ⟨k, hk⟩
    have hk' : k = (F.toMWGInfoSet hfin h0 u i S).1 := by rw [hS]
    subst hk'
    simp only [F.toMWGBeh_toMWGInfoSet]
    obtain ⟨hnn, hz, hs⟩ := hβ S
    refine ⟨hnn, fun a ha => hz a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mp ha'),
      ?_⟩
    rw [← hs]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz a fun ha' => ha ?_
    exact (F.actionsAt_iff_avail hfin h0 u S a).mp ha'
  · intro hβ S
    obtain ⟨hnn, hz, hs⟩ := hβ _ (F.toMWGInfoSet hfin h0 u i S).2
    simp only [F.toMWGBeh_toMWGInfoSet] at hnn hz hs
    refine ⟨hnn, fun a ha => hz a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mpr ha'),
      ?_⟩
    rw [← hs]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz a ha).symm

/-- A MWG behaviour strategy read on O&R's information sets is a behavioral strategy. -/
theorem isBehavioral_fromMWGBeh {i : N} {β : F.BridgeLabel hfin → A → ℝ}
    (hβ : (F.toMWG hfin h0 u).IsBehaviorStrategy i β) :
    F.IsBehavioral i (F.fromMWGBeh hfin h0 u β) := by
  rw [F.isBehavioral_iff_toMWGBeh hfin h0 u]
  intro k hk
  simp only [F.toMWGBeh_fromMWGBeh hfin h0 u β hk]
  exact hβ k hk

/-- The MWG tree's move probabilities `assemble` depend on each player's plan only at that
player's information sets. -/
theorem assemble_congr {G₁ G₂ : N → F.BridgeLabel hfin → A → ℝ}
    (h : ∀ k j, (F.toMWG hfin h0 u).player k = some j → G₁ j k = G₂ j k) :
    (F.toMWG hfin h0 u).assemble G₁ = (F.toMWG hfin h0 u).assemble G₂ := by
  funext k
  cases hk : (F.toMWG hfin h0 u).player k with
  | none => rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk,
      MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
  | some j => rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk,
      MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk, h k j hk]

/-- A pure strategy and its degenerate behavioral strategy give the same MWG move
probabilities at the player's information sets. -/
theorem toMWGBeh_pureBehav [DecidableEq N] {i : N} (s : F.PureStrategy i)
    {k : F.BridgeLabel hfin} (hk : (F.toMWG hfin h0 u).player k = some i) (a : A) :
    F.toMWGBeh hfin h0 u (F.pureBehav s) k a =
      (F.toMWG hfin h0 u).pureBeh (F.toMWGStrategy hfin h0 u i s) k a := by
  rw [F.toMWGBeh_of hfin h0 u _ hk, MWG.NoncooperativeGames.ExtensiveForm.pureBeh_of_mem _ _ hk,
    F.toMWGStrategy_apply hfin h0 u]
  rfl

/-! ### The outcome of a pure profile as a reach probability -/

/-- The MWG pure profile of a profile of O&R pure strategies. -/
noncomputable def toMWGProfile (s : Profile F.PureStrategy) :
    (i : N) → (F.toMWG hfin h0 u).PureStrategy i :=
  fun i => F.toMWGStrategy hfin h0 u i (s i)

open Classical in
/-- `O(s)(z)`: the probability that the outcome of the pure profile `s` (a lottery over the
terminal histories when there are chance moves, Basic.lean) is the finite terminal history `z`
(`0` at any other list). -/
noncomputable def outcomeProb (s : Profile F.PureStrategy) (z : List A) : ℝ :=
  if hz : F.base.form.IsFiniteTerminal z then (F.outcome s ⟨Sum.inl z, hz⟩).toReal else 0

omit [Fintype A] in
/-- The expected value of the indicator of `k` from a history `g` that is not an initial segment
of `k` is zero. -/
theorem expectFrom_indicator_eq_zero (s : Profile F.base.Strategy) {k g : List A}
    (hg : ¬ g <+: k) : F.base.expectFrom s (fun l => if l = k then 1 else 0) g = 0 := by
  by_cases hgH : g ∈ F.base.form.H
  · unfold ChanceGameForm.expectFrom
    rw [lotteryExpect_congr (w' := fun _ => (0 : ℝ)) fun l hl => ?_]
    · simp [lotteryExpect]
    · have hl' := (F.base.mem_support_histLottery s hgH hl).2
      have hne : l ≠ k := fun e => hg (e ▸ hl')
      simp [hne]
  · rw [F.base.expectFrom_of_not_isNonterminal s _ fun hn => hgH hn.1]
    have hne : g ≠ k := fun e => hg (e ▸ List.prefix_refl g)
    simp [hne]

/-- The induction behind `outcomeProb_eq_reach`: along the terminal history `k = h ++ t`, the
reach probability of `h` times the probability of reaching `k` from `h` is the reach
probability of `k`. -/
theorem reach_mul_expectFrom [DecidableEq N] (s : Profile F.PureStrategy) {k : List A}
    (hk : F.base.form.IsFiniteTerminal k) :
    ∀ t h, h ++ t = k →
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
          h.reverse *
        F.base.expectFrom (F.toHistProfile s) (fun l => if l = k then 1 else 0) h =
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        k.reverse := by
  have hF := F.base.form.hasFiniteHorizon_of_isFinite (F.base.form.isFinite_iff.mpr hfin)
  intro t
  induction t with
  | nil =>
    intro h e
    rw [List.append_nil] at e
    subst e
    rw [F.base.expectFrom_of_not_isNonterminal _ _ fun hn => ?_]
    · simp
    · obtain ⟨a, ha⟩ := hn.2
      exact hk.2 a ha
  | cons b t ih =>
    intro h e
    have hb : h ++ [b] <+: k := ⟨t, by rw [← e]; simp⟩
    have hbH : h ++ [b] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hb hk.1
    have hn : F.base.form.IsNonterminal h := ⟨F.base.form.mem_of_append_mem _ _ hbH, b, hbH⟩
    have ih' := ih (h ++ [b]) (by rw [← e]; simp)
    set P := (F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s) with hPdef
    have hr : ∀ a, (F.toMWG hfin h0 u).reach P (h ++ [a]).reverse =
        (F.toMWG hfin h0 u).reach P h.reverse * P ((F.toMWG hfin h0 u).info h.reverse) a := by
      intro a
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        MWG.NoncooperativeGames.ExtensiveForm.reach_cons]
    have hpl := F.toMWG_player_info hfin h0 u hn
    rcases F.nonterminal_cases hn with ⟨j, hm⟩ | hc
    · have hp : F.base.form.player h ≠ none := by rw [hm.2]; simp
      rw [F.base.expectFrom_player hF _ _ hn hp]
      have hact : F.base.form.act (F.base.fillChance (F.toHistProfile s)) h hn =
          (F.toHistStrategy (s j) ⟨h, hm⟩).1 := F.base.act_fillChance _ hn hm.2
      have hk' : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j := by
        rw [hpl, hm.2]
      have hP : ∀ a, P ((F.toMWG hfin h0 u).info h.reverse) a =
          if (F.toHistStrategy (s j) ⟨h, hm⟩).1 = a then 1 else 0 := by
        intro a
        rw [hPdef, MWG.NoncooperativeGames.ExtensiveForm.pureProfile_apply _ _ hk']
        rw [show (F.toMWGProfile hfin h0 u s j ⟨_, hk'⟩).1 = (F.toHistStrategy (s j) ⟨h, hm⟩).1
          from F.toMWGStrategy_info hfin h0 u (s j) hm _ rfl]
      rw [hact]
      by_cases hcb : (F.toHistStrategy (s j) ⟨h, hm⟩).1 = b
      · rw [hcb, ← ih', hr b, hP b, hcb]
        simp
      · have hz : ¬ h ++ [(F.toHistStrategy (s j) ⟨h, hm⟩).1] <+: k :=
          fun hck => hcb (eq_of_append_singleton_prefix hck hb)
        rw [F.expectFrom_indicator_eq_zero _ hz, mul_zero]
        refine (reach_eq_zero_of_suffix _ (List.reverse_suffix.mpr hb) ?_).symm
        rw [hr b, hP b]
        simp [hcb]
    · have hk' : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = none := by
        rw [hpl, hc.2]
      have hP : ∀ a, P ((F.toMWG hfin h0 u).info h.reverse) a =
          (F.base.chance h hc a).toReal := by
        intro a
        rw [hPdef, MWG.NoncooperativeGames.ExtensiveForm.pureProfile,
          MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk',
          F.toMWG_natureProb hfin h0 u hc]
      rw [F.base.expectFrom_chance hfin _ _ hc (S := Finset.univ) fun a _ => Finset.mem_univ a,
        Finset.mul_sum, Finset.sum_eq_single b]
      · rw [← ih', hr b, hP b]
        ring
      · intro a _ hab
        rw [F.expectFrom_indicator_eq_zero _ fun hak => hab (eq_of_append_singleton_prefix hak hb)]
        ring
      · simp

/-- **The outcome of a pure profile as a reach probability.** In a finite game the probability
`O(s)(z)` that the outcome of the pure profile `s` is the terminal history `z` (the O&R outcome
lottery, through project 05's `outcomeLottery`) is the MWG reach probability of the node
`z.reverse` under the induced pure profile. -/
theorem outcomeProb_eq_reach [DecidableEq N] (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.outcomeProb s z =
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        z.reverse := by
  have key := F.reach_mul_expectFrom hfin h0 u s hz z [] (List.nil_append z)
  rw [List.reverse_nil, MWG.NoncooperativeGames.ExtensiveForm.reach_nil, one_mul] at key
  rw [← key]
  simp only [outcomeProb, hz, ↓reduceDIte, ImperfectGameForm.outcome]
  exact F.base.toReal_outcomeLottery_apply hfin _ _ hz

/-! ### Terminal histories -/

open Classical in
/-- The (finite) set `Z` of terminal histories of a finite game form. -/
noncomputable def termSet : Finset (List A) := hfin.toFinset.filter F.base.form.IsFiniteTerminal

omit [DecidableEq A] [Fintype A] in
theorem mem_termSet {z : List A} : z ∈ F.termSet hfin ↔ F.base.form.IsFiniteTerminal z := by
  classical
  simp only [termSet, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  exact fun hz => hz.1

/-- Sums over the terminal histories are sums over the terminal nodes of the MWG tree. -/
theorem sum_termSet_reverse (g : List A → ℝ) :
    ∑ z ∈ F.termSet hfin, g z.reverse = ∑ x ∈ (F.toMWG hfin h0 u).terminals, g x := by
  refine Finset.sum_nbij' List.reverse List.reverse (fun z hz => ?_) (fun x hx => ?_)
    (fun z _ => List.reverse_reverse z) (fun x _ => List.reverse_reverse x) fun _ _ => rfl
  · rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u,
      List.reverse_reverse]
    exact (F.mem_termSet hfin).mp hz
  · rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u]
      at hx
    exact (F.mem_termSet hfin).mpr hx

theorem reverse_mem_terminals {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    z.reverse ∈ (F.toMWG hfin h0 u).terminals := by
  rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u,
    List.reverse_reverse]
  exact hz

/-! ### Information sets through the bridge -/

/-- The O&R information set of the MWG information set of a history `h` of `j` is `Iⱼ(h)`. -/
theorem toMWGInfoSet_symm_info {j : N} {h : List A} (hm : MovesAt F.base j h)
    (hk : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j) :
    (F.toMWGInfoSet hfin h0 u j).symm ⟨(F.toMWG hfin h0 u).info h.reverse, hk⟩ = F.infoOf hm := by
  apply Subtype.ext
  change F.cell ((F.toMWG hfin h0 u).info h.reverse).1 = F.info h
  rw [F.toMWG_info_reverse hfin h0 u hm.1]
  change F.cell (rep (F.cell h)) = F.info h
  rw [(F.cell_spec hm.1 (F.rep_cell hm.1)).2.2.1, F.cell_of_movesAt hm]

/-- The MWG information set of `Iⱼ(h)` is that of the node `h.reverse`. -/
theorem toMWGInfoSet_infoOf {j : N} {h : List A} (hm : MovesAt F.base j h) :
    (F.toMWGInfoSet hfin h0 u j (F.infoOf hm)).1 = (F.toMWG hfin h0 u).info h.reverse := by
  rw [F.toMWG_info_reverse hfin h0 u hm.1]
  apply Subtype.ext
  change rep (F.info h) = rep (F.cell h)
  rw [F.cell_of_movesAt hm]

theorem toMWG_player_info_of_movesAt {j : N} {h : List A} (hm : MovesAt F.base j h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = some j := by
  rw [F.toMWG_player_info hfin h0 u hm.1, hm.2]

theorem toMWG_player_info_of_chance {h : List A} (hc : F.base.IsChanceHistory h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = none := by
  rw [F.toMWG_player_info hfin h0 u hc.1, hc.2]

/-! ### Outcomes of behavioral profiles (Claim 11.4.d) -/

/-- `O(β)(z)`: the probability of the history `z` under the profile `β` of behavioral strategies
(chance moving by `f_c`), the MWG reach probability of `z.reverse`. -/
noncomputable def behavOutcome (β : (j : N) → F.InfoSet j → A → ℝ) (z : List A) : ℝ :=
  (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j))
    z.reverse

theorem behavOutcome_nil (β : (j : N) → F.InfoSet j → A → ℝ) :
    F.behavOutcome hfin h0 u β [] = 1 :=
  rfl

/-- **Claim 11.4.d**, a move of a player: `O(β)(h, a) = O(β)(h) · β_{P(h)}(h)(a)`. -/
theorem behavOutcome_append_movesAt (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} {h : List A}
    (hm : MovesAt F.base j h) (a : A) :
    F.behavOutcome hfin h0 u β (h ++ [a]) =
      F.behavOutcome hfin h0 u β h * F.behavAt (β j) hm a := by
  have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
  rw [behavOutcome, behavOutcome, reverse_append_singleton,
    MWG.NoncooperativeGames.ExtensiveForm.reach_cons,
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk, F.toMWGBeh_of hfin h0 u _ hk,
    F.toMWGInfoSet_symm_info hfin h0 u hm]
  rfl

/-- **Claim 11.4.d**, a move of chance: `O(β)(h, a) = O(β)(h) · f_c(a | h)`. -/
theorem behavOutcome_append_chance (β : (j : N) → F.InfoSet j → A → ℝ) {h : List A}
    (hc : F.base.IsChanceHistory h) (a : A) :
    F.behavOutcome hfin h0 u β (h ++ [a]) =
      F.behavOutcome hfin h0 u β h * (F.base.chance h hc a).toReal := by
  have hk := F.toMWG_player_info_of_chance hfin h0 u hc
  rw [behavOutcome, behavOutcome, reverse_append_singleton,
    MWG.NoncooperativeGames.ExtensiveForm.reach_cons,
    MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk,
    F.toMWG_natureProb hfin h0 u hc]

/-- **Claim 11.4.d** (O&R, p. 213). For a profile `β` of behavioral strategies,
`O(β)(a¹, …, aᴷ) = ∏_{k=0}^{K-1} β_{P(a¹,…,aᵏ)}(a¹, …, aᵏ)(aᵏ⁺¹)` (chance moving by `f_c`): the
empty product at `∅` and one factor per move; and `O(β)` is a probability distribution on the
terminal histories `Z`. -/
theorem claim_11_4_d (β : (j : N) → F.InfoSet j → A → ℝ) :
    F.behavOutcome hfin h0 u β [] = 1 ∧
    (∀ j h (hm : MovesAt F.base j h) a,
      F.behavOutcome hfin h0 u β (h ++ [a]) =
        F.behavOutcome hfin h0 u β h * F.behavAt (β j) hm a) ∧
    (∀ h (hc : F.base.IsChanceHistory h) a,
      F.behavOutcome hfin h0 u β (h ++ [a]) =
        F.behavOutcome hfin h0 u β h * (F.base.chance h hc a).toReal) ∧
    ((∀ j, F.IsBehavioral j (β j)) →
      (∀ z, 0 ≤ F.behavOutcome hfin h0 u β z) ∧
        ∑ z ∈ F.termSet hfin, F.behavOutcome hfin h0 u β z = 1) := by
  refine ⟨rfl, fun j h hm a => F.behavOutcome_append_movesAt hfin h0 u β hm a,
    fun h hc a => F.behavOutcome_append_chance hfin h0 u β hc a, fun hβ => ⟨fun z => ?_, ?_⟩⟩
  · refine (F.toMWG hfin h0 u).reach_nonneg (fun k a => ?_) _
    cases hk : (F.toMWG hfin h0 u).player k with
    | none =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
      exact (F.toMWG hfin h0 u).nature_nonneg k hk a
    | some j =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk,
        F.toMWGBeh_of hfin h0 u _ hk]
      exact (hβ j _).1 a
  · unfold behavOutcome
    rw [F.sum_termSet_reverse hfin h0 u (fun x => (F.toMWG hfin h0 u).reach
      ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) x)]
    refine (F.toMWG hfin h0 u).sum_reach_terminals fun k => ?_
    cases hk : (F.toMWG hfin h0 u).player k with
    | none =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_none _ _ hk]
      exact (F.toMWG hfin h0 u).nature_sum k hk
    | some j =>
      rw [MWG.NoncooperativeGames.ExtensiveForm.assemble_of_some _ _ hk]
      exact (((F.isBehavioral_iff_toMWGBeh hfin h0 u (β j)).mp (hβ j)) k hk).2.2

/-- For a profile of pure strategies the behavioral outcome (degenerate behavioral strategies)
is the O&R outcome `O(s)`. -/
theorem behavOutcome_pureBehav (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.behavOutcome hfin h0 u (fun j => F.pureBehav (s j)) z = F.outcomeProb s z := by
  classical
  rw [F.outcomeProb_eq_reach hfin h0 u s hz, behavOutcome,
    MWG.NoncooperativeGames.ExtensiveForm.pureProfile]
  congr 1
  refine F.assemble_congr hfin h0 u fun k j hk => ?_
  funext a
  exact F.toMWGBeh_pureBehav hfin h0 u (s j) hk a

/-! ### Player `i`'s own factor and the weights of mixed strategies -/

/-- Player `i`'s own factor of `O(β)(h)`: the product of `βᵢ(h')(a)` over the moves `(h', a)` of
`i` along `h`. -/
noncomputable def behavWeight [DecidableEq N] (i : N) (β : F.InfoSet i → A → ℝ) (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).weight (some i) (F.toMWGBeh hfin h0 u β) h.reverse

theorem behavWeight_nil [DecidableEq N] (i : N) (β : F.InfoSet i → A → ℝ) :
    F.behavWeight hfin h0 u i β [] = 1 :=
  rfl

theorem behavWeight_append_movesAt [DecidableEq N] {i : N} (β : F.InfoSet i → A → ℝ)
    {h : List A} (hm : MovesAt F.base i h) (a : A) :
    F.behavWeight hfin h0 u i β (h ++ [a]) = F.behavWeight hfin h0 u i β h * F.behavAt β hm a := by
  have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
  rw [behavWeight, behavWeight, reverse_append_singleton,
    (F.toMWG hfin h0 u).weight_cons_of_eq _ _ hk, F.toMWGBeh_of hfin h0 u _ hk,
    F.toMWGInfoSet_symm_info hfin h0 u hm]
  rfl

theorem behavWeight_append_of_not [DecidableEq N] {i : N} (β : F.InfoSet i → A → ℝ)
    {h : List A} (hn : F.base.form.IsNonterminal h) (hm : ¬ MovesAt F.base i h) (a : A) :
    F.behavWeight hfin h0 u i β (h ++ [a]) = F.behavWeight hfin h0 u i β h := by
  have hk : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) ≠ some i := by
    rw [F.toMWG_player_info hfin h0 u hn]
    exact fun e => hm ⟨hn, e⟩
  rw [behavWeight, behavWeight, reverse_append_singleton,
    (F.toMWG hfin h0 u).weight_cons_of_ne _ _ hk]

/-- `πᵢ(h)` (O&R, p. 213) for the mixed strategy `σ` of `i`: the MWG realization weight of the
node `h.reverse` (`claim_11_4_b`: the total probability of the pure strategies consistent
with `h`). -/
noncomputable def mixedWeight [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).mixedWeight σ h.reverse

/-- `π_c(h)`: the product of chance's probabilities `f_c(a | h')` along `h`. -/
noncomputable def chanceWeight [DecidableEq N] (h : List A) : ℝ :=
  (F.toMWG hfin h0 u).weight none (F.toMWG hfin h0 u).natureProb h.reverse

/-- `O(σ)(z)` for a profile `σ` of mixed strategies: MWG's `mixedOutcome` at `z.reverse` (the
probability of each pure profile times the probability that it leads to `z`,
`claim_11_4_c`). -/
noncomputable def mixedOutcome [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (z : List A) : ℝ :=
  (F.toMWG hfin h0 u).mixedOutcome σ z.reverse

/-- The MWG pure strategy `t` is consistent with the path to `h.reverse` iff the O&R pure
strategy corresponding to `t` is consistent with `h` (O&R, p. 213). -/
theorem consistent_iff_consistentWith {i : N}
    (t : (F.toMWG hfin h0 u).PureStrategy i) {h : List A} (hh : h ∈ F.base.form.H) :
    (F.toMWG hfin h0 u).Consistent t h.reverse ↔
      F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h := by
  rw [consistentWith_iff]
  have key : ∀ (p : List A) (hm : MovesAt F.base i p)
      (hy : (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info p.reverse) = some i),
      (t ⟨(F.toMWG hfin h0 u).info p.reverse, hy⟩).1 =
        ((F.toMWGStrategy hfin h0 u i).symm t (F.infoOf hm)).1 := by
    intro p hm hy
    have := F.toMWGStrategy_info hfin h0 u ((F.toMWGStrategy hfin h0 u i).symm t) hm
      ⟨(F.toMWG hfin h0 u).info p.reverse, hy⟩ rfl
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    rfl
  constructor
  · intro hc p a hpa hm
    have hy := F.toMWG_player_info_of_movesAt hfin h0 u hm
    rw [← key p hm hy]
    refine hc p.reverse a hy ?_
    rw [← reverse_append_singleton]
    exact List.reverse_suffix.mpr hpa
  · intro hc y a hy hya
    obtain ⟨p, rfl⟩ : ∃ p, y = p.reverse := ⟨y.reverse, (List.reverse_reverse y).symm⟩
    have hpa : p ++ [a] <+: h := by
      rw [← reverse_append_singleton] at hya
      exact List.reverse_suffix.mp hya
    have hpH : p ++ [a] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hpa hh
    have hpn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem _ _ hpH, a, hpH⟩
    have hm : MovesAt F.base i p := ⟨hpn, by rw [← F.toMWG_player_info hfin h0 u hpn]; exact hy⟩
    rw [key p hm hy]
    exact hc p a hpa hm

open Classical in
/-- **Claim** (O&R, §11.4, p. 213). `πᵢ(h)` is the sum of the probabilities, according to the
mixed strategy `σᵢ`, of the pure strategies of `i` consistent with `h`; if `i` never moves in
`h` then `πᵢ(h) = 1`. -/
theorem claim_11_4_b [DecidableEq N] {i : N} (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    {h : List A} (hh : h ∈ F.base.form.H) :
    F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t * (if F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h then 1 else 0) ∧
    ((∀ p, p <+: h → p ≠ h → ¬ MovesAt F.base i p) → ∑ t, σ t = 1 →
      F.mixedWeight hfin h0 u σ h = 1) := by
  have e1 : F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t * (if F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h then 1 else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    by_cases hc : (F.toMWG hfin h0 u).Consistent t h.reverse
    · have hc' := (F.consistent_iff_consistentWith hfin h0 u t hh).mp hc
      rw [(F.toMWG hfin h0 u).weight_pureBeh_of_consistent t hc]
      simp only [hc', ↓reduceIte]
    · have hc' : ¬ F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h :=
        fun h' => hc ((F.consistent_iff_consistentWith hfin h0 u t hh).mpr h')
      rw [(F.toMWG hfin h0 u).weight_pureBeh_of_not_consistent t hc]
      simp only [hc', ↓reduceIte]
  refine ⟨e1, fun hno hσ => ?_⟩
  have hne : ∀ p a, p ++ [a] <+: h → p ≠ h := by
    rintro p a hpa rfl
    have := hpa.length_le
    simp at this
  have hall : ∀ t, F.ConsistentWith ((F.toMWGStrategy hfin h0 u i).symm t) h :=
    fun _ p a hpa hm => absurd hm (hno p ((List.prefix_append p [a]).trans hpa) (hne p a hpa))
  rw [e1]
  simp only [hall, ↓reduceIte, mul_one]
  exact hσ

/-- **Definition 212.1** (O&R, p. 212), mixed strategies. A mixed strategy of player `i` (MWG's
representation for finite games: a probability vector `σ` on the pure strategies of the MWG
tree) is a probability measure over player `i`'s pure strategies of Definition 203.1: its
values on them, through `toMWGStrategy`, are nonnegative and sum to one. -/
theorem definition_212_1_mixed [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) :
    MWG.NoncooperativeGames.IsMixedStrategy σ ↔
      (∀ s, 0 ≤ σ (F.toMWGStrategy hfin h0 u i s)) ∧
        HasSum (σ ∘ F.toMWGStrategy hfin h0 u i) 1 := by
  rw [(F.toMWGStrategy hfin h0 u i).hasSum_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => h1 _, h2 ▸ hasSum_fintype σ⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, (hasSum_fintype σ).unique h2⟩
    obtain ⟨s, rfl⟩ := (F.toMWGStrategy hfin h0 u i).surjective t
    exact h1 s

/-- **Claim** (O&R, §11.4, p. 213). For a profile `σ` of mixed strategies, `O(σ)` assigns to the
terminal history `z` the probability that the independently drawn pure profile leads to `z`;
this is `∏_{i ∈ N ∪ {c}} πᵢ(z)`; and `O(σ)` is a probability distribution on `Z`. -/
theorem claim_11_4_c [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) :
    (∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedOutcome hfin h0 u σ z =
        ∑ t : (j : N) → (F.toMWG hfin h0 u).PureStrategy j, (∏ j, σ j (t j)) *
          F.outcomeProb (fun j : N => (F.toMWGStrategy hfin h0 u j).symm (t j)) z) ∧
    (∀ z, F.mixedOutcome hfin h0 u σ z =
      F.chanceWeight hfin h0 u z * ∏ j, F.mixedWeight hfin h0 u (σ j) z) ∧
    ((∀ j, MWG.NoncooperativeGames.IsMixedStrategy (σ j)) →
      (∀ z, 0 ≤ F.mixedOutcome hfin h0 u σ z) ∧
        ∑ z ∈ F.termSet hfin, F.mixedOutcome hfin h0 u σ z = 1) := by
  refine ⟨fun z hz => ?_, fun z => (F.toMWG hfin h0 u).mixedOutcome_factor σ z.reverse,
    fun hσ => ?_⟩
  · refine Finset.sum_congr rfl fun t _ => ?_
    have e : F.toMWGProfile hfin h0 u (fun j : N => (F.toMWGStrategy hfin h0 u j).symm (t j)) =
        t := funext fun j => (F.toMWGStrategy hfin h0 u j).apply_symm_apply (t j)
    rw [F.outcomeProb_eq_reach hfin h0 u _ hz, e]
  · obtain ⟨h1, h2⟩ := (F.toMWG hfin h0 u).mixedOutcome_distribution hσ
    refine ⟨fun z => h1 _, ?_⟩
    unfold mixedOutcome
    rw [F.sum_termSet_reverse hfin h0 u (fun x => (F.toMWG hfin h0 u).mixedOutcome σ x)]
    exact h2

/-- `π_c` multiplies chance's probabilities: `π_c(h, a) = π_c(h) · f_c(a | h)` after a history of
chance, `π_c(h, a) = π_c(h)` after a history of a player. -/
theorem chanceWeight_append [DecidableEq N] {h : List A} (a : A) :
    (∀ hc : F.base.IsChanceHistory h,
      F.chanceWeight hfin h0 u (h ++ [a]) =
        F.chanceWeight hfin h0 u h * (F.base.chance h hc a).toReal) ∧
    (∀ j, MovesAt F.base j h →
      F.chanceWeight hfin h0 u (h ++ [a]) = F.chanceWeight hfin h0 u h) := by
  refine ⟨fun hc => ?_, fun j hm => ?_⟩
  · rw [chanceWeight, chanceWeight, reverse_append_singleton,
      (F.toMWG hfin h0 u).weight_cons_of_eq _ _ (F.toMWG_player_info_of_chance hfin h0 u hc),
      F.toMWG_natureProb hfin h0 u hc]
  · have hk := F.toMWG_player_info_of_movesAt hfin h0 u hm
    rw [chanceWeight, chanceWeight, reverse_append_singleton,
      (F.toMWG hfin h0 u).weight_cons_of_ne _ _ (by rw [hk]; simp)]

/-- The weight of a degenerate mixed strategy is that of the degenerate behavioral strategy. -/
theorem mixedWeight_pureMixed [DecidableEq N] {i : N} (s : F.PureStrategy i) (h : List A) :
    F.mixedWeight hfin h0 u (MWG.NoncooperativeGames.pureMixed (F.toMWGStrategy hfin h0 u i s)) h =
      F.behavWeight hfin h0 u i (F.pureBehav s) h := by
  unfold mixedWeight MWG.NoncooperativeGames.ExtensiveForm.mixedWeight
    MWG.NoncooperativeGames.pureMixed
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
  funext a
  exact (F.toMWGBeh_pureBehav hfin h0 u s hk a).symm

/-- `πᵢ(h) = ∑ₜ σ(t) · (weight of the pure strategy t at h)`, in O&R terms. -/
theorem mixedWeight_eq_sum [DecidableEq N] {i : N} (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    (h : List A) :
    F.mixedWeight hfin h0 u σ h =
      ∑ t, σ t *
        F.behavWeight hfin h0 u i (F.pureBehav ((F.toMWGStrategy hfin h0 u i).symm t)) h := by
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
  funext a
  rw [F.toMWGBeh_pureBehav hfin h0 u _ hk, Equiv.apply_symm_apply]

/-! ### Outcome equivalence (Claim 11.4.e) -/

/-- **Claim** (O&R, §11.4, p. 214), definition. A mixed strategy `σ` and a behavioral strategy
`β` of player `i` are *outcome-equivalent* if for every collection `s₋ᵢ` of pure strategies of
the other players they induce the same outcome: `O(σ, s₋ᵢ)(z) = ∑ₜ σ(t) O(t, s₋ᵢ)(z)` equals
`O(β, s₋ᵢ)(z)` for every terminal history `z` (the `i`-th component of `s` is ignored). -/
def OutcomeEquivalent [DecidableEq N] (i : N) (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ)
    (β : F.InfoSet i → A → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z =
      F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z

/-- `O(σ, s₋ᵢ)(z) = ∑ₜ σ(t) O(t, s₋ᵢ)(z)`: the outcome when `i` plays the mixed strategy `σ`
and the others the pure strategies `s₋ᵢ` (the `i`-th component of `s` is ignored). -/
noncomputable def mixedAgainst [DecidableEq N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (s : Profile F.PureStrategy) (z : List A) : ℝ :=
  ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z

theorem outcomeEquivalent_iff [DecidableEq N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (β : F.InfoSet i → A → ℝ) :
    F.OutcomeEquivalent hfin h0 u i σ β ↔ ∀ s z, F.base.form.IsFiniteTerminal z →
      F.mixedAgainst hfin h0 u i σ s z =
        F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z :=
  Iff.rfl

/-- **Claim** (O&R, §11.4, p. 214), definition: two mixed strategies of `i` are
outcome-equivalent if they induce the same outcome against every `s₋ᵢ`. -/
def MixedOutcomeEquivalent [DecidableEq N] (i : N)
    (σ σ' : (F.toMWG hfin h0 u).PureStrategy i → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    ∑ t, σ t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z =
      ∑ t, σ' t * F.outcomeProb (update s i ((F.toMWGStrategy hfin h0 u i).symm t)) z

/-- **Claim** (O&R, §11.4, p. 214), definition: two behavioral strategies of `i` are
outcome-equivalent if they induce the same outcome against every `s₋ᵢ`. -/
def BehavOutcomeEquivalent [DecidableEq N] (i : N) (β β' : F.InfoSet i → A → ℝ) : Prop :=
  ∀ s : Profile F.PureStrategy, ∀ z, F.base.form.IsFiniteTerminal z →
    F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z =
      F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β') z

/-- MWG's realization equivalence (against arbitrary move probabilities of the others) gives
O&R's outcome equivalence (against pure strategies of the others). -/
theorem outcomeEquivalent_of_realizationEquivalent [DecidableEq N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (hre : (F.toMWG hfin h0 u).RealizationEquivalent i σ (F.toMWGBeh hfin h0 u β)) :
    F.OutcomeEquivalent hfin h0 u i σ β := by
  intro s z hz
  have key := hre (fun j => (F.toMWG hfin h0 u).pureBeh (F.toMWGProfile hfin h0 u s j)) z.reverse
    (F.reverse_mem_terminals hfin h0 u hz)
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [F.outcomeProb_eq_reach hfin h0 u _ hz, MWG.NoncooperativeGames.ExtensiveForm.pureProfile]
    congr 3
    funext j
    by_cases hj : j = i
    · subst hj
      simp [toMWGProfile]
    · simp [toMWGProfile, update_of_ne hj]
  · rw [behavOutcome]
    congr 1
    refine F.assemble_congr hfin h0 u fun k j hk => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [update_of_ne hj]
      funext a
      exact (F.toMWGBeh_pureBehav hfin h0 u (s j) hk a).symm

/-- MWG's realization equivalence depends on the behaviour strategy only at the player's own
information sets. -/
theorem realizationEquivalent_congr [DecidableEq N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β₁ β₂ : F.BridgeLabel hfin → A → ℝ}
    (h : ∀ k, (F.toMWG hfin h0 u).player k = some i → β₁ k = β₂ k)
    (hre : (F.toMWG hfin h0 u).RealizationEquivalent i σ β₁) :
    (F.toMWG hfin h0 u).RealizationEquivalent i σ β₂ := by
  intro G z hz
  rw [hre G z hz]
  congr 1
  refine F.assemble_congr hfin h0 u fun k j hk => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact h k hk
  · simp only [update_of_ne hj]

/-- If `σ` and `β` give player `i` the same weight at every terminal history, they are
outcome-equivalent (MWG `realizationEquivalent_of_weight`). -/
theorem outcomeEquivalent_of_weight [DecidableEq N] [Finite N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (h : ∀ z, F.base.form.IsFiniteTerminal z →
      F.mixedWeight hfin h0 u σ z = F.behavWeight hfin h0 u i β z) :
    F.OutcomeEquivalent hfin h0 u i σ β := by
  refine F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
    ((F.toMWG hfin h0 u).realizationEquivalent_of_weight fun x hx => ?_)
  rw [MWG.NoncooperativeGames.ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u] at hx
  have := h x.reverse hx
  rwa [mixedWeight, behavWeight, List.reverse_reverse] at this

/-- The factor of the outcome due to chance and to the pure strategies `s₋ᵢ` of the players
other than `i`. -/
noncomputable def othersWeight [DecidableEq N] [Fintype N] (i : N) (s : Profile F.PureStrategy)
    (z : List A) : ℝ :=
  F.chanceWeight hfin h0 u z *
    ∏ j, if j = i then 1 else F.behavWeight hfin h0 u j (F.pureBehav (s j)) z

/-- `O(β, s₋ᵢ)(z) = (i's own factor) · (the others' factor)`. -/
theorem behavOutcome_update_eq [DecidableEq N] [Fintype N] (i : N) (s : Profile F.PureStrategy)
    (β : F.InfoSet i → A → ℝ) (z : List A) :
    F.behavOutcome hfin h0 u (update (fun j => F.pureBehav (s j)) i β) z =
      F.behavWeight hfin h0 u i β z * F.othersWeight hfin h0 u i s z := by
  have e : (fun j => F.toMWGBeh hfin h0 u (update (fun j => F.pureBehav (s j)) i β j)) =
      update (fun j => F.toMWGBeh hfin h0 u (F.pureBehav (s j))) i (F.toMWGBeh hfin h0 u β) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [update_of_ne hj]
  rw [behavOutcome, e, (F.toMWG hfin h0 u).reach_update_factor]
  rfl

/-- `O(σ, s₋ᵢ)(z) = πᵢ(z) · (the others' factor)`. -/
theorem mixedAgainst_eq [DecidableEq N] [Fintype N] (i : N)
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedAgainst hfin h0 u i σ s z =
      F.mixedWeight hfin h0 u σ z * F.othersWeight hfin h0 u i s z := by
  rw [F.mixedWeight_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← F.behavOutcome_pureBehav hfin h0 u _ hz, mul_assoc,
    ← F.behavOutcome_update_eq hfin h0 u i s]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

/-- Outcome-equivalent strategies give player `i` the same weight at every terminal history
that the others' pure strategies (and chance) reach with positive probability. -/
theorem OutcomeEquivalent.weight_mul [DecidableEq N] [Fintype N] {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} {β : F.InfoSet i → A → ℝ}
    (he : F.OutcomeEquivalent hfin h0 u i σ β) (s : Profile F.PureStrategy) {z : List A}
    (hz : F.base.form.IsFiniteTerminal z) :
    F.mixedWeight hfin h0 u σ z * F.othersWeight hfin h0 u i s z =
      F.behavWeight hfin h0 u i β z * F.othersWeight hfin h0 u i s z := by
  rw [← F.mixedAgainst_eq hfin h0 u i σ s hz, ← F.behavOutcome_update_eq hfin h0 u i s]
  exact he s z hz

/-! ### Behavioral to mixed (Claim 11.4.g) -/

/-- **Claim** (O&R, §11.4, p. 214). In a game in which no information set contains both a
history `h` and a history `(h, h')` with `h' ≠ ∅` (this holds with perfect recall,
`claim_11_4_f`), for every behavioral strategy `βᵢ` the mixed strategy
`σᵢ(sᵢ) = ∏_{Iᵢ ∈ 𝓘ᵢ} βᵢ(Iᵢ)(sᵢ(Iᵢ))` is outcome-equivalent to it (MWG
`kuhn_behavior_to_mixed` through the bridge; the information sets are indexed through
`toMWGInfoSet`). -/
theorem claim_11_4_g [DecidableEq N] [Finite N] (hNA : F.NoAbsentMindedness) {i : N}
    {β : F.InfoSet i → A → ℝ} (hβ : F.IsBehavioral i β) :
    ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ ∧
      (∀ s : F.PureStrategy i, σ (F.toMWGStrategy hfin h0 u i s) =
        ∏ k : (F.toMWG hfin h0 u).InfoSetOf i,
          β ((F.toMWGInfoSet hfin h0 u i).symm k) (s ((F.toMWGInfoSet hfin h0 u i).symm k)).1) ∧
      F.OutcomeEquivalent hfin h0 u i σ β := by
  have hβ' := (F.isBehavioral_iff_toMWGBeh hfin h0 u β).mp hβ
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  refine ⟨(F.toMWG hfin h0 u).mixedOfBehavior (F.toMWGBeh hfin h0 u β),
    (F.toMWG hfin h0 u).isMixedStrategy_mixedOfBehavior hβ', fun s => ?_,
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      ((F.toMWG hfin h0 u).realizationEquivalent_of_weight fun z hz =>
        (F.toMWG hfin h0 u).mixedWeight_mixedOfBehavior hNA' hβ' z
          ((F.toMWG hfin h0 u).mem_terminals.1 hz).1)⟩
  unfold MWG.NoncooperativeGames.ExtensiveForm.mixedOfBehavior
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [F.toMWGBeh_of hfin h0 u β k.2, F.toMWGStrategy_apply hfin h0 u]

/-! ### Proposition 214.1 (Kuhn) -/

/-- **Proposition 214.1** (O&R, p. 214; Kuhn), under the hypothesis its proof uses: if player `i`
remembers his information sets and actions (`RecallFor i`), every mixed strategy of `i` has an
outcome-equivalent behavioral strategy (MWG `kuhn_mixed_to_behavior` through the bridge). -/
theorem proposition_214_1_of_recallFor [DecidableEq N] [Finite N] {i : N} (hR : F.RecallFor i)
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β := by
  obtain ⟨β', hβ', hre⟩ := (F.toMWG hfin h0 u).kuhn_mixed_to_behavior
    ((F.toMWG_recallFor_iff hfin h0 u i).mpr hR) hσ
  refine ⟨F.fromMWGBeh hfin h0 u β', F.isBehavioral_fromMWGBeh hfin h0 u hβ',
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      (F.realizationEquivalent_congr hfin h0 u (fun k hk => ?_) hre)⟩
  funext a
  exact (F.toMWGBeh_fromMWGBeh hfin h0 u β' hk a).symm

/-- **Proposition 214.1** (O&R, p. 214; Kuhn's theorem). In a finite extensive game with perfect
recall, for any mixed strategy of a player there is an outcome-equivalent behavioral strategy
(MWG `kuhn_theorem` through the bridge `toMWG_kuhn`; not re-proved). -/
theorem proposition_214_1 [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N)
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β := by
  obtain ⟨β', hβ', hre⟩ := (F.toMWG_kuhn hfin h0 u hPR i).2 σ hσ
  refine ⟨F.fromMWGBeh hfin h0 u β', F.isBehavioral_fromMWGBeh hfin h0 u hβ',
    F.outcomeEquivalent_of_realizationEquivalent hfin h0 u
      (F.realizationEquivalent_congr hfin h0 u (fun k hk => ?_) hre)⟩
  funext a
  exact (F.toMWGBeh_fromMWGBeh hfin h0 u β' hk a).symm

/-- **Kuhn's theorem**, the alias of Proposition 214.1 together with Claim 11.4.g: in a finite
game with perfect recall, mixed and behavioral strategies are outcome-equivalent both ways. -/
theorem kuhn_theorem [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N) :
    (∀ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ →
      ∃ β, F.IsBehavioral i β ∧ F.OutcomeEquivalent hfin h0 u i σ β) ∧
    (∀ β, F.IsBehavioral i β → ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ,
      MWG.NoncooperativeGames.IsMixedStrategy σ ∧ F.OutcomeEquivalent hfin h0 u i σ β) :=
  ⟨fun _ hσ => F.proposition_214_1 hfin h0 u hPR i hσ, fun _ hβ =>
    let ⟨σ, hσ, _, he⟩ := F.claim_11_4_g hfin h0 u (HasPerfectRecall.noAbsentMindedness F hPR) hβ
    ⟨σ, hσ, he⟩⟩

/-! ### The steps of the printed proof of Proposition 214.1 -/

/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall, for `h, h'`
in one information set of `i` and any action `a`, `πᵢ(h) = πᵢ(h')` and `πᵢ(h, a) = πᵢ(h', a)`. -/
theorem claim_11_4_i [DecidableEq N] (hPR : F.HasPerfectRecall) {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) {h h' : List A} (hm : MovesAt F.base i h)
    (hh' : h' ∈ F.info h) (a : A) :
    F.mixedWeight hfin h0 u σ h = F.mixedWeight hfin h0 u σ h' ∧
      F.mixedWeight hfin h0 u σ (h ++ [a]) = F.mixedWeight hfin h0 u σ (h' ++ [a]) := by
  have hm' := F.info_movesAt i h hm h' hh'
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  have he : (F.toMWG hfin h0 u).info h.reverse = (F.toMWG hfin h0 u).info h'.reverse := by
    rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm, F.cell_of_movesAt hm',
      F.info_eq i h hm h' hh']
  have := (F.toMWG hfin h0 u).mixedWeight_eq_of_recall hR σ
    ((F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1)
    ((F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1)
    (F.toMWG_player_info_of_movesAt hfin h0 u hm) he a
  simpa only [mixedWeight, reverse_append_singleton] using this

/-- The behavioral strategy of the proof of Proposition 214.1: `βᵢ(Iᵢ)(a) = πᵢ(h, a)/πᵢ(h)`
(MWG's `behaviorOfMixed`, uniform on `A(Iᵢ)` where `πᵢ(h) = 0`). -/
noncomputable def behavOfMixed [DecidableEq N] {i : N}
    (σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ) : F.InfoSet i → A → ℝ :=
  F.fromMWGBeh hfin h0 u ((F.toMWG hfin h0 u).behaviorOfMixed σ)

open Classical in
/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall,
`βᵢ(Iᵢ)(a) = πᵢ(h, a)/πᵢ(h)` for any `h ∈ Iᵢ` with `πᵢ(h) > 0` is well defined (it is
`behavOfMixed`, whatever `h ∈ Iᵢ` is used), `∑_{a ∈ A(h)} πᵢ(h, a)/πᵢ(h) = 1`, and how
`βᵢ(Iᵢ)` is defined when `πᵢ(h) = 0` is immaterial: then `πᵢ(h, a) = 0` for every `a`. The
result is a behavioral strategy. -/
theorem claim_11_4_j [DecidableEq N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    F.IsBehavioral i (F.behavOfMixed hfin h0 u σ) ∧
    (∀ h (hm : MovesAt F.base i h), F.mixedWeight hfin h0 u σ h ≠ 0 → ∀ a,
      F.behavAt (F.behavOfMixed hfin h0 u σ) hm a =
        F.mixedWeight hfin h0 u σ (h ++ [a]) / F.mixedWeight hfin h0 u σ h) ∧
    (∀ h, MovesAt F.base i h → F.mixedWeight hfin h0 u σ h ≠ 0 →
      ∑ a ∈ Finset.univ.filter (fun a => h ++ [a] ∈ F.base.form.H),
        F.mixedWeight hfin h0 u σ (h ++ [a]) / F.mixedWeight hfin h0 u σ h = 1) ∧
    (∀ h, MovesAt F.base i h → F.mixedWeight hfin h0 u σ h = 0 → ∀ a,
      F.mixedWeight hfin h0 u σ (h ++ [a]) = 0) := by
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  refine ⟨F.isBehavioral_fromMWGBeh hfin h0 u
    ((F.toMWG hfin h0 u).isBehaviorStrategy_behaviorOfMixed hσ), fun h hm h0' a => ?_,
    fun h hm h0' => ?_, fun h _ h0' a => ?_⟩
  · have hown := F.toMWG_player_info_of_movesAt hfin h0 u hm
    set k := (F.toMWG hfin h0 u).info h.reverse with hk
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    obtain ⟨e1, e2⟩ := (F.toMWG hfin h0 u).mixedWeight_eq_of_recall hR σ hd
      ((F.toMWG hfin h0 u).rep_isDecision k) hown ((F.toMWG hfin h0 u).info_rep k).symm a
    have h0'' : (F.toMWG hfin h0 u).mixedWeight σ ((F.toMWG hfin h0 u).rep k) ≠ 0 := by
      rw [← e1]
      exact h0'
    unfold behavAt behavOfMixed fromMWGBeh
    rw [F.toMWGInfoSet_infoOf hfin h0 u hm, ← hk]
    unfold MWG.NoncooperativeGames.ExtensiveForm.behaviorOfMixed
    simp only [h0'', ↓reduceIte, mixedWeight, reverse_append_singleton]
    rw [e1, e2]
  · have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hs := (F.toMWG hfin h0 u).sum_mixedWeight_cons σ
      (F.toMWG_player_info_of_movesAt hfin h0 u hm)
    have hav : (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info h.reverse) =
        Finset.univ.filter (fun a => h ++ [a] ∈ F.base.form.H) := by
      ext a
      rw [Finset.mem_filter, ← (F.toMWG hfin h0 u).avail_spec _ hd.1 hd.2 a,
        F.mem_toMWG_nodes hfin h0 u]
      simp
    rw [hav] at hs
    rw [← Finset.sum_div]
    simp only [mixedWeight, reverse_append_singleton]
    rw [hs]
    exact div_self h0'
  · have := (F.toMWG hfin h0 u).mixedWeight_cons_eq_zero (a := a) hσ.1 h0'
    simpa only [mixedWeight, reverse_append_singleton] using this

/-- **Claim** (O&R, §11.4, p. 215; proof of Proposition 214.1). With perfect recall, along any
history `z` the product of the factors `πᵢ(h', a)/πᵢ(h')` over the moves `(h', a)` of `i`
(`behavWeight` of `behavOfMixed σ`, built by `behavWeight_append_movesAt`) telescopes to
`πᵢ(z)`; hence `behavOfMixed σ` is outcome-equivalent to `σ`. -/
theorem claim_11_4_k [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) {i : N}
    {σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ} (hσ : MWG.NoncooperativeGames.IsMixedStrategy σ) :
    (∀ z ∈ F.base.form.H,
      F.behavWeight hfin h0 u i (F.behavOfMixed hfin h0 u σ) z = F.mixedWeight hfin h0 u σ z) ∧
    F.OutcomeEquivalent hfin h0 u i σ (F.behavOfMixed hfin h0 u σ) := by
  have hR := (F.toMWG_recallFor_iff hfin h0 u i).mpr (HasPerfectRecall.recallFor F hPR i)
  have key : ∀ z ∈ F.base.form.H,
      F.behavWeight hfin h0 u i (F.behavOfMixed hfin h0 u σ) z = F.mixedWeight hfin h0 u σ z := by
    intro z hz
    rw [mixedWeight, (F.toMWG hfin h0 u).mixedWeight_eq_weight_behaviorOfMixed hR hσ z.reverse
      ((F.mem_toMWG_nodes hfin h0 u).mpr (by simpa using hz)), behavWeight]
    refine (F.toMWG hfin h0 u).weight_congr _ (fun k hk => ?_) _
    funext a
    exact F.toMWGBeh_fromMWGBeh hfin h0 u _ hk a
  exact ⟨key, F.outcomeEquivalent_of_weight hfin h0 u fun z hz => (key z hz.1).symm⟩

/-! ### Expected payoffs -/

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(σ)(z) uᵢ(z)` from a profile of mixed strategies. -/
noncomputable def mixedPayoff [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.mixedOutcome hfin h0 u σ z * F.base.liftPayoff (u i) z

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(β)(z) uᵢ(z)` from a profile of behavioral
strategies. -/
noncomputable def behavPayoff (β : (j : N) → F.InfoSet j → A → ℝ) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.behavOutcome hfin h0 u β z * F.base.liftPayoff (u i) z

/-- The expected payoff of a mixed profile is MWG's mixed payoff in the induced normal form. -/
theorem mixedPayoff_eq_toNormalForm [DecidableEq N] [Fintype N]
    (σ : (j : N) → (F.toMWG hfin h0 u).PureStrategy j → ℝ) (i : N) :
    F.mixedPayoff hfin h0 u σ i = (F.toMWG hfin h0 u).toNormalForm.mixedPayoff σ i := by
  rw [MWG.NoncooperativeGames.ExtensiveForm.mixedPayoff_toNormalForm,
    ← F.sum_termSet_reverse hfin h0 u
      (fun x => (F.toMWG hfin h0 u).mixedOutcome σ x * (F.toMWG hfin h0 u).payoff i x)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := (F.mem_termSet hfin).mp hz
  rw [F.toMWG_payoff_reverse hfin h0 u hz' i]
  simp [mixedOutcome, ChanceGameForm.liftPayoff, hz']

end ImperfectGameForm

end OR.ImperfectInformation
