/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Nash

/-!
# Exercise 217.2: splitting an information set (O&R, p. 217)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, Exercise 217.2: `Γ₂` has no
chance moves and `Γ₁` differs from `Γ₂` only in that one information set of player 1 in `Γ₂` is
split into two information sets in `Γ₁`; every Nash equilibrium in pure strategies of `Γ₂`
corresponds to a Nash equilibrium of `Γ₁`, and the requirement that there be no chance moves is
essential.

Finite games, payoffs `v i z` on terminal histories (lists); `purePayoff`, `IsPureNE`.

* `Follows s z`: the pure profile `s` takes, at every history along `z`, the action `z` takes.
  Without chance moves `O(s)(z)` is `1` if `s` follows `z` and `0` otherwise
  (`outcomeProb_eq_follows`), and some terminal history is followed (`exists_follows`).
* `Refines F₁ F₂` (same histories and players, every information set of `F₁` inside one of
  `F₂`) and `SplitsInfoSet F₁ F₂ i S₁ S₂` (Exercise 217.2's situation: `S₁ ∪ S₂` is an
  information set of `i` in `F₂`, `S₁` and `S₂` are information sets of `F₁`, all other
  information sets agree; `SplitsInfoSet.refines`).
* `isPureNE_of_refines`: without chance moves, if no history of a split information set is a
  proper initial segment of another one of it, every pure equilibrium `s` of `F₂` is, read in
  `F₁` (`refineStrategy`, the same action at every history), a pure equilibrium of `F₁` with the
  same outcome. A deviation of `F₁` is copied along its (deterministic) path by a strategy of
  `F₂` (`pathStrategy`).
* **Exercise 217.2 (a)** (`exercise_217_2_a`, corrected): the hypothesis that no history of the
  split information set is a proper initial segment of another one is needed and is added; it
  holds without absent-mindedness, e.g. under perfect recall (`noPrefix_of_noAbsentMindedness`).
  As printed the claim is false (`exercise_217_2_a_printed_false`): in Figure 214.1 (`Γ₂`, no
  chance moves) split into `{∅}` and `{a}` (`Γ₁`), payoff `1` after `(a, b)` and `0` otherwise,
  every pure profile of `Γ₂` is an equilibrium with payoff `0`, while every pure equilibrium of
  `Γ₁` has payoff `1`.
* **Exercise 217.2 (b)** (`exercise_217_2_b`): with a chance move the result fails even without
  absent-mindedness: chance chooses `H` or `T`, the player then guesses; in `Γ₂` she does not
  observe chance (both guesses are equilibria with payoff `1/2`), in `Γ₁` she does, and every
  pure equilibrium of `Γ₁` has payoff `1`.
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)

/-! ### Pure profiles: payoffs, equilibria and the path they follow -/

/-- Player `i`'s expected payoff `∑_{z ∈ Z} O(s)(z) vᵢ(z)` from the pure profile `s`, for
payoffs `v` on the terminal histories. -/
noncomputable def purePayoff (v : N → List A → ℝ) (s : Profile F.PureStrategy) (i : N) : ℝ :=
  ∑ z ∈ F.termSet hfin, F.outcomeProb s z * v i z

/-- A Nash equilibrium in pure strategies: no player gains by deviating to another pure
strategy. -/
def IsPureNE [DecidableEq N] (v : N → List A → ℝ) (s : Profile F.PureStrategy) : Prop :=
  ∀ i t, F.purePayoff hfin v (update s i t) i ≤ F.purePayoff hfin v s i

theorem outcomeProb_nonneg (s : Profile F.PureStrategy) (z : List A) : 0 ≤ F.outcomeProb s z := by
  unfold outcomeProb
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

variable (h0 : F.base.form.IsNonterminal [])

include h0 in
/-- The outcome of a pure profile is a probability distribution on `Z`. -/
theorem sum_outcomeProb [Finite A] (s : Profile F.PureStrategy) :
    ∑ z ∈ F.termSet hfin, F.outcomeProb s z = 1 := by
  classical
  have := Fintype.ofFinite A
  rw [← ((F.claim_11_4_d hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j))).2.2.2
    fun j => F.isBehavioral_pureBehav (s j)).2]
  exact Finset.sum_congr rfl fun z hz =>
    (F.behavOutcome_pureBehav hfin h0 _ s ((F.mem_termSet hfin).mp hz)).symm

include h0 in
/-- If the outcome of `s` is the terminal history `z₀` for sure, the payoff is `vᵢ(z₀)`. -/
theorem purePayoff_of_outcomeProb_eq_one [Finite A] {s : Profile F.PureStrategy} {z₀ : List A}
    (hz₀ : z₀ ∈ F.termSet hfin) (h1 : F.outcomeProb s z₀ = 1) (v : N → List A → ℝ) (i : N) :
    F.purePayoff hfin v s i = v i z₀ := by
  classical
  have hsum := F.sum_outcomeProb hfin h0 s
  rw [← Finset.add_sum_erase _ _ hz₀, h1] at hsum
  have hz : ∀ z ∈ (F.termSet hfin).erase z₀, F.outcomeProb s z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => F.outcomeProb_nonneg s z).mp (by linarith)
  unfold purePayoff
  rw [← Finset.add_sum_erase _ _ hz₀, h1, one_mul,
    Finset.sum_eq_zero fun z hz' => by rw [hz z hz', zero_mul], add_zero]

/-- The pure profile `s` follows the history `z`: at every history `q` along `z` after which a
player moves, that player's strategy takes the action `z` takes after `q`. -/
def Follows (s : Profile F.PureStrategy) (z : List A) : Prop :=
  ∀ q a, q ++ [a] <+: z → ∀ j (hm : MovesAt F.base j q), (s j (F.infoOf hm)).1 = a

/-- `q ++ [a] <+: z ++ [b]` iff `q ++ [a] = z ++ [b]` or `q ++ [a] <+: z`. -/
theorem append_singleton_prefix_iff {q z : List A} {a b : A} :
    q ++ [a] <+: z ++ [b] ↔ (q = z ∧ a = b) ∨ q ++ [a] <+: z := by
  rw [List.prefix_concat_iff]
  refine or_congr ⟨fun e => ?_, fun ⟨e1, e2⟩ => by rw [e1, e2]⟩ Iff.rfl
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  exact ⟨e1, by simpa using e2⟩

theorem follows_nil (s : Profile F.PureStrategy) : F.Follows s [] := fun q a h => by
  have := List.prefix_nil.mp h
  simp at this

theorem follows_append {s : Profile F.PureStrategy} {j : N} {q : List A}
    (hm : MovesAt F.base j q) (a : A) :
    F.Follows s (q ++ [a]) ↔ F.Follows s q ∧ (s j (F.infoOf hm)).1 = a := by
  refine ⟨fun H => ⟨fun q' a' hp => H q' a' (hp.trans (List.prefix_append _ _)),
    H q a (List.prefix_refl _) j hm⟩, fun ⟨H1, H2⟩ q' a' hp j' hm' => ?_⟩
  rcases append_singleton_prefix_iff.mp hp with ⟨rfl, rfl⟩ | hp'
  · obtain rfl := hm'.unique hm
    exact H2
  · exact H1 q' a' hp' j' hm'

/-- Without chance moves every nonterminal history is a history of some player. -/
theorem exists_movesAt_of_noChance (hnc : ∀ h, ¬ F.base.IsChanceHistory h) {q : List A}
    (hn : F.base.form.IsNonterminal q) : ∃ j, MovesAt F.base j q := by
  cases hp : F.base.form.player q with
  | none => exact absurd ⟨hn, hp⟩ (hnc q)
  | some j => exact ⟨j, hn, hp⟩

open Classical in
/-- Without chance moves the behavioral outcome of a pure profile at a history `z` is `1` if the
profile follows `z` and `0` otherwise. -/
theorem behavOutcome_pure_eq [DecidableEq A] [Fintype A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (u : N → F.base.form.Terminal → ℝ) (s : Profile F.PureStrategy) :
    ∀ z ∈ F.base.form.H, F.behavOutcome hfin h0 u (fun j => F.pureBehav (s j)) z =
      if F.Follows s z then 1 else 0 := by
  intro z
  induction z using List.reverseRecOn with
  | nil =>
    intro _
    simp only [F.follows_nil s, ↓reduceIte, behavOutcome_nil]
  | append_singleton q a ih =>
    intro hq
    have hn : F.base.form.IsNonterminal q := F.base.form.isNonterminal_iff.mpr ⟨a, hq⟩
    obtain ⟨j, hm⟩ := F.exists_movesAt_of_noChance hnc hn
    rw [F.behavOutcome_append_movesAt hfin h0 u _ hm a, ih hn.1, F.follows_append hm a]
    simp only [behavAt, pureBehav]
    by_cases h1 : F.Follows s q <;> by_cases h2 : (s j (F.infoOf hm)).1 = a <;> simp [h1, h2]

include hfin h0 in
open Classical in
/-- Without chance moves `O(s)(z)` is `1` if `s` follows the terminal history `z`, else `0`. -/
theorem outcomeProb_eq_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (s : Profile F.PureStrategy) {z : List A} (hz : F.base.form.IsFiniteTerminal z) :
    F.outcomeProb s z = if F.Follows s z then 1 else 0 := by
  have := Fintype.ofFinite A
  rw [← F.behavOutcome_pureBehav hfin h0 (fun _ _ => 0) s hz]
  exact F.behavOutcome_pure_eq hfin h0 hnc _ s z hz.1

include h0 in
/-- Without chance moves a pure profile follows some terminal history, its outcome. -/
theorem exists_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    (s : Profile F.PureStrategy) :
    ∃ z ∈ F.termSet hfin, F.Follows s z ∧ F.outcomeProb s z = 1 := by
  classical
  obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [F.sum_outcomeProb hfin h0 s]; exact one_ne_zero)
  rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)] at hne
  by_cases hf : F.Follows s z
  · refine ⟨z, hz, hf, ?_⟩
    rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)]
    simp [hf]
  · simp [hf] at hne

include h0 in
/-- Without chance moves the payoff of a pure profile is the payoff of the terminal history it
follows. -/
theorem purePayoff_of_follows [Finite A] (hnc : ∀ h, ¬ F.base.IsChanceHistory h)
    {s : Profile F.PureStrategy} {z : List A} (hz : z ∈ F.termSet hfin) (hf : F.Follows s z)
    (v : N → List A → ℝ) (i : N) : F.purePayoff hfin v s i = v i z := by
  classical
  refine F.purePayoff_of_outcomeProb_eq_one hfin h0 hz ?_ v i
  rw [F.outcomeProb_eq_follows hfin h0 hnc s ((F.mem_termSet hfin).mp hz)]
  simp [hf]

/-- A member of an information set of `j` is a history of `j` whose information set it is. -/
theorem infoSet_spec {j : N} (S : F.InfoSet j) {h : List A} (hh : h ∈ S.1) :
    MovesAt F.base j h ∧ F.info h = S.1 := by
  obtain ⟨g, hg, e⟩ := S.2
  rw [← e] at hh ⊢
  exact ⟨F.info_movesAt j g hg h hh, F.info_eq j g hg h hh⟩

end ImperfectGameForm

/-! ### Refinements of the information partitions -/

/-- `F₁` refines `F₂`: the same histories, player function and chance moves, and every
information set of `F₁` lies inside an information set of `F₂`. -/
def Refines (F₁ F₂ : ImperfectGameForm N A) : Prop :=
  F₁.base = F₂.base ∧ ∀ j h, MovesAt F₂.base j h → F₁.info h ⊆ F₂.info h

/-- **Exercise 217.2** (O&R, p. 217), the situation. `Γ₁` (`F₁`) differs from `Γ₂` (`F₂`) only
in that the information set `S₁ ∪ S₂` of player `i` in `Γ₂` is split into the two information
sets `S₁` and `S₂` (nonempty, disjoint) in `Γ₁`. -/
def SplitsInfoSet (F₁ F₂ : ImperfectGameForm N A) (i : N) (S₁ S₂ : Set (List A)) : Prop :=
  F₁.base = F₂.base ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ ∈ F₂.infoSets i ∧
    (∀ h ∈ S₁, F₁.info h = S₁) ∧ (∀ h ∈ S₂, F₁.info h = S₂) ∧
    ∀ j h, MovesAt F₂.base j h → h ∉ S₁ ∪ S₂ → F₁.info h = F₂.info h

/-- Splitting an information set refines the partition; only histories of the split set change
their information set, and there `F₂`'s information set is `S₁ ∪ S₂`. -/
theorem SplitsInfoSet.refines {F₁ F₂ : ImperfectGameForm N A} {i : N} {S₁ S₂ : Set (List A)}
    (hS : SplitsInfoSet F₁ F₂ i S₁ S₂) :
    Refines F₁ F₂ ∧ ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      F₂.info h = S₁ ∪ S₂ := by
  obtain ⟨hb, -, -, -, ⟨g, hg, hgS⟩, h1, h2, hrest⟩ := hS
  have hS2 : ∀ h ∈ S₁ ∪ S₂, F₂.info h = S₁ ∪ S₂ := fun h hh => by
    rw [← hgS] at hh ⊢
    exact F₂.info_eq i g hg h hh
  refine ⟨⟨hb, fun j h hm => ?_⟩, fun j h hm hne => ?_⟩
  · by_cases hh : h ∈ S₁ ∪ S₂
    · rw [hS2 h hh]
      rcases hh with hh | hh
      · rw [h1 h hh]
        exact Set.subset_union_left
      · rw [h2 h hh]
        exact Set.subset_union_right
    · rw [hrest j h hm hh]
  · by_contra hne'
    exact hne (hrest j h hm fun hh => hne' (hS2 h hh))

namespace ImperfectGameForm

/-- Without absent-mindedness no history of an information set is a proper initial segment of
another one. -/
theorem noPrefix_of_noAbsentMindedness {F : ImperfectGameForm N A} (hNA : F.NoAbsentMindedness)
    {i : N} {g : List A} (hg : MovesAt F.base i g) :
    ∀ h₁ ∈ F.info g, ∀ h₂ ∈ F.info g, h₁ <+: h₂ → h₁ = h₂ := by
  intro h₁ hh₁ h₂ hh₂ hp
  have hm₁ := F.info_movesAt i g hg h₁ hh₁
  refine hNA i h₁ hm₁ h₂ ?_ hp
  rw [F.info_eq i g hg h₁ hh₁]
  exact hh₂

open Classical in
/-- A pure strategy of `F₂` read in a refinement `F₁`: the action at an information set of `F₁`
is the one taken at the information set of `F₂` containing it. -/
noncomputable def refineStrategy {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (s : F₂.PureStrategy j) : F₁.PureStrategy j := fun S =>
  ⟨(s (F₂.infoOf (hR.1 ▸ S.2.choose_spec.1 : MovesAt F₂.base j S.2.choose))).1, by
    intro h hh
    have hg := S.2.choose_spec
    have hm₂ : MovesAt F₂.base j S.2.choose := hR.1 ▸ hg.1
    have hh₂ : h ∈ F₂.info S.2.choose := hR.2 j _ hm₂ (by rw [hg.2]; exact hh)
    have ha := (s (F₂.infoOf hm₂)).2 _ hh₂
    have hH : F₁.base.form.H = F₂.base.form.H := by rw [hR.1]
    exact (Set.ext_iff.mp hH _).mpr ha⟩

/-- `refineStrategy s` takes at every history the action `s` takes there. -/
theorem refineStrategy_apply {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (s : F₂.PureStrategy j) {h : List A} (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h) :
    (refineStrategy hR s (F₁.infoOf hm₁)).1 = (s (F₂.infoOf hm₂)).1 := by
  have hg := (F₁.infoOf hm₁).2.choose_spec
  have hm₂' : MovesAt F₂.base j (F₁.infoOf hm₁).2.choose := hR.1 ▸ hg.1
  have hhg : h ∈ F₁.info (F₁.infoOf hm₁).2.choose := by
    rw [hg.2]
    exact F₁.mem_info j h hm₁
  have e : F₂.infoOf hm₂' = F₂.infoOf hm₂ :=
    Subtype.ext (F₂.info_eq j _ hm₂' h (hR.2 j _ hm₂' hhg)).symm
  change (s (F₂.infoOf hm₂')).1 = _
  rw [e]

open Classical in
/-- A pure strategy of `F₂` copying the pure strategy `t` of the refinement `F₁` along the
history `z`: at an information set of `F₂` met along `z` it takes the action `t` takes at (a
chosen) one of its histories along `z`. -/
noncomputable def pathStrategy {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂) {j : N}
    (t : F₁.PureStrategy j) (z : List A) : F₂.PureStrategy j := fun S =>
  if hS : ∃ h' ∈ S.1, ∃ b, h' ++ [b] <+: z then
    ⟨(t (F₁.infoOf (hR.1 ▸ (F₂.infoSet_spec S hS.choose_spec.1).1 :
        MovesAt F₁.base j hS.choose))).1, by
      have hsp := F₂.infoSet_spec S hS.choose_spec.1
      have hm₁ : MovesAt F₁.base j hS.choose := hR.1 ▸ hsp.1
      have ha := (t (F₁.infoOf hm₁)).2 _ (F₁.mem_info j _ hm₁)
      rw [hR.1] at ha
      intro h hh
      rw [← hsp.2] at hh
      exact (F₂.info_actions j _ hsp.1 h hh _).mp ha⟩
  else F₂.somePure j S

/-- Along `z`, `pathStrategy t z` takes the action of `t`, provided that the information sets of
`F₂` that `F₁` splits contain no history that is a proper initial segment of another. -/
theorem pathStrategy_apply {F₁ F₂ : ImperfectGameForm N A} (hR : Refines F₁ F₂)
    (hpre : ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      ∀ h₁ ∈ F₂.info h, ∀ h₂ ∈ F₂.info h, h₁ <+: h₂ → h₁ = h₂)
    {j : N} (t : F₁.PureStrategy j) {z q : List A} {a : A} (hqa : q ++ [a] <+: z)
    (hm₁ : MovesAt F₁.base j q) (hm₂ : MovesAt F₂.base j q) :
    (pathStrategy hR t z (F₂.infoOf hm₂)).1 = (t (F₁.infoOf hm₁)).1 := by
  have hS : ∃ h' ∈ (F₂.infoOf hm₂).1, ∃ b, h' ++ [b] <+: z :=
    ⟨q, F₂.mem_info j q hm₂, a, hqa⟩
  unfold pathStrategy
  split_ifs
  have hsp := F₂.infoSet_spec (F₂.infoOf hm₂) hS.choose_spec.1
  set h' := hS.choose with hh'
  have hh'q : h' ∈ F₂.info q := hS.choose_spec.1
  have hm₁h : MovesAt F₁.base j h' := hR.1 ▸ hsp.1
  change (t (F₁.infoOf hm₁h)).1 = _
  suffices e : F₁.info h' = F₁.info q by
    rw [show F₁.infoOf hm₁h = F₁.infoOf hm₁ from Subtype.ext e]
  by_cases hq : F₁.info q = F₂.info q
  · rw [← hq] at hh'q
    exact F₁.info_eq j q hm₁ h' hh'q
  · obtain ⟨b, hb⟩ := hS.choose_spec.2
    have hp1 : h' <+: z := (List.prefix_append _ _).trans hb
    have hp2 : q <+: z := (List.prefix_append _ _).trans hqa
    have hq' := hpre j q hm₂ hq
    rcases le_total h'.length q.length with hl | hl
    · rw [hq' h' hh'q q (F₂.mem_info j q hm₂) (List.prefix_of_prefix_length_le hp1 hp2 hl)]
    · rw [hq' q (F₂.mem_info j q hm₂) h' hh'q (List.prefix_of_prefix_length_le hp2 hp1 hl)]

/-- **Exercise 217.2 (a)**, general form. Let `F₁` refine `F₂`, with no chance moves, and
suppose no information set of `F₂` that `F₁` splits contains a history that is a proper
initial segment of another one of it. Then every Nash equilibrium `s` in pure strategies of `F₂`
corresponds to a Nash equilibrium of `F₁`: the profile taking the same action at every history
(`refineStrategy`), which has the same outcome. -/
theorem isPureNE_of_refines [DecidableEq N] [Finite A] {F₁ F₂ : ImperfectGameForm N A}
    (hR : Refines F₁ F₂)
    (hfin₁ : F₁.base.form.H.Finite) (hfin₂ : F₂.base.form.H.Finite)
    (h0 : F₂.base.form.IsNonterminal []) (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h)
    (hpre : ∀ j h, MovesAt F₂.base j h → F₁.info h ≠ F₂.info h →
      ∀ h₁ ∈ F₂.info h, ∀ h₂ ∈ F₂.info h, h₁ <+: h₂ → h₁ = h₂)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ := by
  classical
  have hb := hR.1
  have h01 : F₁.base.form.IsNonterminal [] := hb ▸ h0
  have hnc1 : ∀ h, ¬ F₁.base.IsChanceHistory h := fun h hc => hnc h (hb ▸ hc)
  have hmv : ∀ j h, MovesAt F₁.base j h → MovesAt F₂.base j h := fun j h hm => hb ▸ hm
  have hterm : ∀ z, z ∈ F₁.termSet hfin₁ ↔ z ∈ F₂.termSet hfin₂ := fun z => by
    rw [F₁.mem_termSet, F₂.mem_termSet, hb]
  -- a profile of `F₁` and one of `F₂` that agree along `z` follow `z` together
  have hfol : ∀ (s₁ : Profile F₁.PureStrategy) (s₂ : Profile F₂.PureStrategy) (z : List A),
      (∀ q a, q ++ [a] <+: z → ∀ j (hm₁ : MovesAt F₁.base j q) (hm₂ : MovesAt F₂.base j q),
        (s₁ j (F₁.infoOf hm₁)).1 = (s₂ j (F₂.infoOf hm₂)).1) →
      (F₁.Follows s₁ z ↔ F₂.Follows s₂ z) := by
    intro s₁ s₂ z hag
    refine ⟨fun H q a hqa j hm₂ => ?_, fun H q a hqa j hm₁ => ?_⟩
    · have hm₁ : MovesAt F₁.base j q := hb ▸ hm₂
      rw [← hag q a hqa j hm₁ hm₂]
      exact H q a hqa j hm₁
    · rw [hag q a hqa j hm₁ (hmv j q hm₁)]
      exact H q a hqa j (hmv j q hm₁)
  let s₁ : Profile F₁.PureStrategy := fun j => refineStrategy hR (s j)
  have hag₁ : ∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
      (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1 := fun j h hm₁ hm₂ =>
    refineStrategy_apply hR (s j) hm₁ hm₂
  have hout : ∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z := by
    intro z hz
    have hz₂ : F₂.base.form.IsFiniteTerminal z := hb ▸ hz
    rw [F₁.outcomeProb_eq_follows hfin₁ h01 hnc1 s₁ hz,
      F₂.outcomeProb_eq_follows hfin₂ h0 hnc s hz₂,
      hfol s₁ s z fun q a _ j hm₁ hm₂ => hag₁ j q hm₁ hm₂]
  -- the payoff of `s₁` in `F₁` is that of `s` in `F₂`
  obtain ⟨z₀, hz₀, hf₀, -⟩ := F₂.exists_follows hfin₂ h0 hnc s
  have hpay₀ : ∀ i, F₁.purePayoff hfin₁ v s₁ i = F₂.purePayoff hfin₂ v s i := fun i => by
    rw [F₂.purePayoff_of_follows hfin₂ h0 hnc hz₀ hf₀,
      F₁.purePayoff_of_follows hfin₁ h01 hnc1 ((hterm z₀).mpr hz₀)
        ((hfol s₁ s z₀ fun q a _ j hm₁ hm₂ => hag₁ j q hm₁ hm₂).mpr hf₀)]
  refine ⟨s₁, hag₁, hout, fun j t => ?_⟩
  -- a deviation `t` of `j` in `F₁` is copied along its path by `pathStrategy t z`
  obtain ⟨z, hz, hf, -⟩ := F₁.exists_follows hfin₁ h01 hnc1 (update s₁ j t)
  have hf₂ : F₂.Follows (update s j (pathStrategy hR t z)) z := by
    refine (hfol _ _ z fun q a hqa j' hm₁ hm₂ => ?_).mp hf
    by_cases hj : j' = j
    · subst hj
      rw [update_self, update_self, pathStrategy_apply hR hpre t hqa hm₁ hm₂]
    · rw [update_of_ne hj, update_of_ne hj]
      exact hag₁ j' q hm₁ hm₂
  rw [F₁.purePayoff_of_follows hfin₁ h01 hnc1 hz hf, hpay₀,
    ← F₂.purePayoff_of_follows hfin₂ h0 hnc ((hterm z).mp hz) hf₂ v j]
  exact hs j _

/-- **Exercise 217.2 (a)** (O&R, p. 217), corrected. Let `Γ₂` (`F₂`) have no chance moves and let
`Γ₁` (`F₁`) differ from it only in that the information set `S₁ ∪ S₂` of player `i` is split into
`S₁` and `S₂`. If no history of `S₁ ∪ S₂` is a proper initial segment of another one (added
hypothesis; without it the claim is false, `exercise_217_2_a_printed_false`), every Nash
equilibrium in pure strategies of `Γ₂` corresponds to a Nash equilibrium of `Γ₁`: the profile
taking the same action at every history is a pure Nash equilibrium of `Γ₁` with the same
outcome. -/
theorem exercise_217_2_a [DecidableEq N] [Finite A] {F₁ F₂ : ImperfectGameForm N A} {i : N}
    {S₁ S₂ : Set (List A)} (hS : SplitsInfoSet F₁ F₂ i S₁ S₂)
    (hfin₁ : F₁.base.form.H.Finite) (hfin₂ : F₂.base.form.H.Finite)
    (h0 : F₂.base.form.IsNonterminal []) (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h)
    (hpre : ∀ h₁ ∈ S₁ ∪ S₂, ∀ h₂ ∈ S₁ ∪ S₂, h₁ <+: h₂ → h₁ = h₂)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ :=
  isPureNE_of_refines hS.refines.1 hfin₁ hfin₂ h0 hnc
    (fun j h hm hne => by rw [hS.refines.2 j h hm hne]; exact hpre) v hs

/-- **Exercise 217.2 (a)** (O&R, p. 217) when `Γ₂` has no absent-mindedness (in particular when it
has perfect recall): the added hypothesis of `exercise_217_2_a` then holds. -/
theorem exercise_217_2_a_of_noAbsentMindedness [DecidableEq N] [Finite A]
    {F₁ F₂ : ImperfectGameForm N A} {i : N} {S₁ S₂ : Set (List A)}
    (hS : SplitsInfoSet F₁ F₂ i S₁ S₂) (hfin₁ : F₁.base.form.H.Finite)
    (hfin₂ : F₂.base.form.H.Finite) (h0 : F₂.base.form.IsNonterminal [])
    (hnc : ∀ h, ¬ F₂.base.IsChanceHistory h) (hNA : F₂.NoAbsentMindedness)
    (v : N → List A → ℝ) {s : Profile F₂.PureStrategy} (hs : F₂.IsPureNE hfin₂ v s) :
    ∃ s₁ : Profile F₁.PureStrategy,
      (∀ j h (hm₁ : MovesAt F₁.base j h) (hm₂ : MovesAt F₂.base j h),
        (s₁ j (F₁.infoOf hm₁)).1 = (s j (F₂.infoOf hm₂)).1) ∧
      (∀ z, F₁.base.form.IsFiniteTerminal z → F₁.outcomeProb s₁ z = F₂.outcomeProb s z) ∧
      F₁.IsPureNE hfin₁ v s₁ := by
  obtain ⟨g, hg, hgS⟩ := hS.2.2.2.2.1
  refine exercise_217_2_a hS hfin₁ hfin₂ h0 hnc ?_ v hs
  rw [← hgS]
  exact noPrefix_of_noAbsentMindedness hNA hg

end ImperfectGameForm

/-! ### Exercise 217.2 (a) as printed: Figure 214.1 split -/

/-- The game form of Figure 214.1 has no chance moves. -/
theorem fig214_1_noChance : ∀ h, ¬ fig214_1Form.base.IsChanceHistory h :=
  fun _ hc => absurd hc.2 (Option.some_ne_none _)

/-- The payoffs of Exercise 217.2's first counterexample: `1` after `(a, b)` in Figure 214.1. -/
noncomputable def ex217_2aPay : Unit → List (Fin 2) → ℝ :=
  fun _ z => if z = [0, 1] then 1 else 0

/-- Figure 214.1 with its information set `{∅, a}` split into `{∅}` and `{a}`: the one-player
game with perfect information (`ofChance`). -/
noncomputable abbrev fig214_1Split : ImperfectGameForm Unit (Fin 2) := ofChance fig214_1Base

theorem fig214_1Split_hm0 : MovesAt fig214_1Split.base () [] := fig214_1_hm0

theorem fig214_1Split_hm1 : MovesAt fig214_1Split.base () [0] := fig214_1_hm1

theorem fig214_1Split_actionsAt (S : fig214_1Split.InfoSet ()) (a : Fin 2) :
    a ∈ fig214_1Split.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [Set.mem_singleton_iff.mp hh']
  refine fig214_1_mem_H.mpr ?_
  rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
  · revert a
    decide
  · revert a
    decide

/-- The payoff of a pure profile in the split game: `1` iff it takes `a` at `∅` and `b` at `a`. -/
theorem fig214_1Split_purePayoff (s : Profile fig214_1Split.PureStrategy) :
    fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s () =
      if (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
        (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 then 1 else 0 := by
  classical
  have hT : fig214_1Split.termSet fig214_1_H_finite = {[0, 0], [0, 1], [1]} := fig214_1_termSet
  have e1 := fig214_1Split.follows_append (s := s) fig214_1Split_hm1 1
  have e0 := fig214_1Split.follows_append (s := s) fig214_1Split_hm0 0
  simp only [List.nil_append, List.cons_append] at e0 e1
  have hf : fig214_1Split.Follows s [0, 1] ↔
      (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
        (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 := by
    rw [e1, e0]
    simp [fig214_1Split.follows_nil s]
  have v00 : ex217_2aPay () [0, 0] = 0 := by simp [ex217_2aPay]
  have v01 : ex217_2aPay () [0, 1] = 1 := by simp [ex217_2aPay]
  have v1 : ex217_2aPay () [1] = 0 := by simp [ex217_2aPay]
  unfold ImperfectGameForm.purePayoff
  rw [hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    fig214_1Split.outcomeProb_eq_follows fig214_1_H_finite fig214_1_h0 fig214_1_noChance s
      (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl))), v00, v01, v1]
  by_cases hc : (s () (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 ∧
      (s () (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1
  · have := hf.mpr hc
    simp [this, hc]
  · have : ¬ fig214_1Split.Follows s [0, 1] := fun h => hc (hf.mp h)
    simp [this, hc]

/-- In Figure 214.1 every pure profile yields `0` (`(a, b)` has probability zero). -/
theorem fig214_1_purePayoff (s : Profile fig214_1Form.PureStrategy) :
    fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0 := by
  unfold ImperfectGameForm.purePayoff
  rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, fig214_1_outcomeProb_ab]
  simp [ex217_2aPay]

/-- **Exercise 217.2 (a) as printed is false** (O&R, p. 217). Take `Γ₂` = Figure 214.1 (no chance
moves; payoff `1` after `(a, b)`, `0` otherwise) and let `Γ₁` split its information set
`{∅, a}` into `{∅}` and `{a}`. Every pure profile of `Γ₂` is a Nash equilibrium (all yield `0`),
but every pure Nash equilibrium of `Γ₁` yields `1`, so no equilibrium of `Γ₂` corresponds to one
of `Γ₁` with the same outcome; in particular the equilibrium "always `a`" of `Γ₂`, read in `Γ₁`
(the same action at every history), is not an equilibrium of `Γ₁`. The information set split
contains `∅` and its continuation `a`, which the corrected `exercise_217_2_a` excludes. -/
theorem exercise_217_2_a_printed_false :
    SplitsInfoSet fig214_1Split fig214_1Form () {[]} {[0]} ∧
    (∀ h, ¬ fig214_1Form.base.IsChanceHistory h) ∧
    (∀ s, fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s ∧
      fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0) ∧
    (∀ s₁, fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ →
      fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s₁ () = 1) ∧
    ¬ ∀ s : Profile fig214_1Form.PureStrategy,
      fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s →
      ∃ s₁ : Profile fig214_1Split.PureStrategy,
        (∀ j h (hm₁ : MovesAt fig214_1Split.base j h) (hm₂ : MovesAt fig214_1Form.base j h),
          (s₁ j (fig214_1Split.infoOf hm₁)).1 = (s j (fig214_1Form.infoOf hm₂)).1) ∧
        fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ := by
  classical
  have hsplit : SplitsInfoSet fig214_1Split fig214_1Form () {[]} {[0]} := by
    refine ⟨rfl, ⟨[], rfl⟩, ⟨[0], rfl⟩, Set.disjoint_singleton.mpr (by decide),
      ⟨[], fig214_1_hm0, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun j h hm hh => ?_⟩
    · ext x
      simp only [mem_info_ofLists, fig214_1Info, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rcases fig214_1_movesAt_iff.mp hm with rfl | rfl <;> simp at hh
  have hall : ∀ s, fig214_1Form.IsPureNE fig214_1_H_finite ex217_2aPay s ∧
      fig214_1Form.purePayoff fig214_1_H_finite ex217_2aPay s () = 0 := fun s =>
    ⟨fun i t => by rw [fig214_1_purePayoff, fig214_1_purePayoff], fig214_1_purePayoff s⟩
  -- the deviation taking `a` at `∅` and `b` at `a`
  let t : fig214_1Split.PureStrategy () := fun S =>
    if [] ∈ S.1 then ⟨0, fig214_1Split_actionsAt S 0⟩ else ⟨1, fig214_1Split_actionsAt S 1⟩
  have ht0 : (t (fig214_1Split.infoOf fig214_1Split_hm0)).1 = 0 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have ht1 : (t (fig214_1Split.infoOf fig214_1Split_hm1)).1 = 1 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have hne1 : ∀ s₁, fig214_1Split.IsPureNE fig214_1_H_finite ex217_2aPay s₁ →
      fig214_1Split.purePayoff fig214_1_H_finite ex217_2aPay s₁ () = 1 := by
    intro s₁ hs₁
    have hd := hs₁ () t
    rw [fig214_1_update, fig214_1Split_purePayoff, fig214_1Split_purePayoff] at hd
    simp only [ht0, ht1, and_self, ↓reduceIte] at hd
    rw [fig214_1Split_purePayoff]
    split_ifs at hd ⊢ <;> first | rfl | (norm_num at hd)
  refine ⟨hsplit, fig214_1_noChance, hall, hne1, fun H => ?_⟩
  obtain ⟨s₁, hag, hs₁⟩ := H (fun _ => fig214_1PureA) (hall _).1
  have h1 := hne1 s₁ hs₁
  rw [fig214_1Split_purePayoff, hag () [0] fig214_1Split_hm1 fig214_1_hm1] at h1
  simp [fig214_1PureA] at h1

/-! ### Exercise 217.2 (b): chance moves are essential -/

/-- The histories of the counterexample of Exercise 217.2 (b): chance chooses `H = 0` or `T = 1`,
then the player guesses `0` or `1`. -/
def ex217_2Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Chance moves at the root, the player after it. -/
def ex217_2Player : List (Fin 2) → Option Unit
  | [] => none
  | _ => some ()

/-- The game form with chance moves of Exercise 217.2 (b) (a fair coin). -/
noncomputable abbrev ex217_2Base : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList ex217_2Hist (by decide) (by decide) ex217_2Player
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ ex217_2Hist, ex217_2Player h = none →
        h ++ [a] ∈ ex217_2Hist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of `Γ₂` in Exercise 217.2 (b): the player does not observe chance. -/
def ex217_2Info : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | _ => []

/-- `Γ₂` of Exercise 217.2 (b): one information set `{H, T}`. -/
noncomputable abbrev ex217_2Form : ImperfectGameForm Unit (Fin 2) :=
  ofLists ex217_2Base ex217_2Hist ex217_2Player (fun _ => Iff.rfl) (fun _ => rfl) ex217_2Info
    (by decide)

/-- `Γ₁` of Exercise 217.2 (b): the information set split into `{H}` and `{T}`. -/
noncomputable abbrev ex217_2Split : ImperfectGameForm Unit (Fin 2) := ofChance ex217_2Base

/-- The payoff of Exercise 217.2 (b): `1` for a correct guess. -/
noncomputable def ex217_2bPay : Unit → List (Fin 2) → ℝ :=
  fun _ z => if z = [0, 0] ∨ z = [1, 1] then 1 else 0

theorem ex217_2_movesAt_iff {h : List (Fin 2)} :
    MovesAt ex217_2Base () h ↔ h = [0] ∨ h = [1] := by
  rw [movesAt_iff_list (L := ex217_2Hist) (P := ex217_2Player) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    decide
  · rintro (rfl | rfl) <;> decide

theorem ex217_2_mem_H {h : List (Fin 2)} : h ∈ ex217_2Base.form.H ↔ h ∈ ex217_2Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem ex217_2_finite : ex217_2Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite ex217_2Hist (by decide) (by decide) _)

theorem ex217_2_chance : ex217_2Base.IsChanceHistory [] := ⟨⟨by decide, 0, by decide⟩, rfl⟩

theorem ex217_2_half (c : Fin 2) : (ex217_2Base.chance [] ex217_2_chance c).toReal = 1 / 2 := by
  simp

theorem ex217_2_h0 : ex217_2Base.form.IsNonterminal [] := ex217_2_chance.1

theorem ex217_2_hm0 : MovesAt ex217_2Base () [0] := ex217_2_movesAt_iff.mpr (Or.inl rfl)

theorem ex217_2_hm1 : MovesAt ex217_2Base () [1] := ex217_2_movesAt_iff.mpr (Or.inr rfl)

theorem ex217_2Form_hm0 : MovesAt ex217_2Form.base () [0] := ex217_2_hm0

theorem ex217_2Form_hm1 : MovesAt ex217_2Form.base () [1] := ex217_2_hm1

theorem ex217_2Split_hm0 : MovesAt ex217_2Split.base () [0] := ex217_2_hm0

theorem ex217_2Split_hm1 : MovesAt ex217_2Split.base () [1] := ex217_2_hm1

theorem ex217_2_terminal_iff {z : List (Fin 2)} :
    ex217_2Base.form.IsFiniteTerminal z ↔ z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ ex217_2Hist, (∀ a : Fin 2, z ++ [a] ∉ ex217_2Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z (ex217_2_mem_H.mp hz) fun a h => ht a (ex217_2_mem_H.mpr h)
  · intro hz
    refine ⟨ex217_2_mem_H.mpr ?_, fun a ha => ?_⟩
    · rcases hz with rfl | rfl | rfl | rfl <;> decide
    · have h := ex217_2_mem_H.mp ha
      rcases hz with rfl | rfl | rfl | rfl <;> fin_cases a <;> simp [ex217_2Hist] at h

/-- The payoff of a pure profile in a game form with the histories, chance move and payoffs of
Exercise 217.2 (b): `1/2` for a correct guess after `H` plus `1/2` for a correct guess after
`T`. -/
theorem ex217_2_purePayoff (F : ImperfectGameForm Unit (Fin 2)) (hfin : F.base.form.H.Finite)
    (h0 : F.base.form.IsNonterminal []) (hc : F.base.IsChanceHistory [])
    (hhalf : ∀ c, (F.base.chance [] hc c).toReal = 1 / 2)
    (hterm : ∀ z, F.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1])
    (hm0 : MovesAt F.base () [0]) (hm1 : MovesAt F.base () [1]) (s : Profile F.PureStrategy) :
    F.purePayoff hfin ex217_2bPay s () =
      1 / 2 * (if (s () (F.infoOf hm0)).1 = 0 then 1 else 0) +
        1 / 2 * (if (s () (F.infoOf hm1)).1 = 1 then 1 else 0) := by
  classical
  have hT : F.termSet hfin = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
    ext z
    rw [F.mem_termSet hfin, hterm]
    simp
  have hcw : ∀ c : Fin 2, F.behavOutcome hfin h0 (fun _ _ => 0)
      (fun j => F.pureBehav (s j)) [c] = 1 / 2 := by
    intro c
    have := F.behavOutcome_append_chance hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j))
      hc c
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, hhalf] at this
    exact this
  have ho : ∀ c x : Fin 2, (hm : MovesAt F.base () [c]) →
      F.outcomeProb s [c, x] = 1 / 2 * (if (s () (F.infoOf hm)).1 = x then 1 else 0) := by
    intro c x hm
    rw [← F.behavOutcome_pureBehav hfin h0 (fun _ _ => 0) s
      ((hterm _).mpr (by fin_cases c <;> fin_cases x <;> simp))]
    have := F.behavOutcome_append_movesAt hfin h0 (fun _ _ => 0) (fun j => F.pureBehav (s j)) hm x
    simp only [List.cons_append, List.nil_append] at this
    rw [this, hcw c]
    simp [ImperfectGameForm.behavAt, ImperfectGameForm.pureBehav]
  unfold ImperfectGameForm.purePayoff
  rw [hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ho 0 0 hm0, ho 0 1 hm0, ho 1 0 hm1,
    ho 1 1 hm1]
  simp [ex217_2bPay]

/-- **Exercise 217.2 (b)** (O&R, p. 217). The requirement that there be no chance moves is
essential. In `Γ₂` chance chooses `H` or `T` with probability `1/2` and the player, not
observing it, guesses (payoff `1` for a correct guess); `Γ₁` differs only in that her
information set `{H, T}` is split into `{H}` and `{T}`; `Γ₂` has no absent-mindedness, so the
hypothesis added in `exercise_217_2_a` holds. Every pure profile of `Γ₂` is a Nash equilibrium
with payoff `1/2`, while every pure Nash equilibrium of `Γ₁` yields `1`: no equilibrium of `Γ₂`
corresponds to one of `Γ₁` (with the same outcome, or taking the same actions). -/
theorem exercise_217_2_b :
    SplitsInfoSet ex217_2Split ex217_2Form () {[0]} {[1]} ∧ ex217_2Base.IsChanceHistory [] ∧
    ex217_2Form.NoAbsentMindedness ∧
    (∀ s, ex217_2Form.IsPureNE ex217_2_finite ex217_2bPay s ∧
      ex217_2Form.purePayoff ex217_2_finite ex217_2bPay s () = 1 / 2) ∧
    (∀ s₁, ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ →
      ex217_2Split.purePayoff ex217_2_finite ex217_2bPay s₁ () = 1) ∧
    ∀ s : Profile ex217_2Form.PureStrategy, ∀ s₁ : Profile ex217_2Split.PureStrategy,
      (∀ j h (hm₁ : MovesAt ex217_2Split.base j h) (hm₂ : MovesAt ex217_2Form.base j h),
        (s₁ j (ex217_2Split.infoOf hm₁)).1 = (s j (ex217_2Form.infoOf hm₂)).1) →
      ¬ ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ := by
  classical
  have hsplit : SplitsInfoSet ex217_2Split ex217_2Form () {[0]} {[1]} := by
    refine ⟨rfl, ⟨[0], rfl⟩, ⟨[1], rfl⟩, Set.disjoint_singleton.mpr (by decide),
      ⟨[0], ex217_2_hm0, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun j h hm hh => ?_⟩
    · ext x
      simp only [mem_info_ofLists, ex217_2Info, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_union, Set.mem_singleton_iff]
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rw [Set.mem_singleton_iff.mp hh]
      rfl
    · rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;> simp at hh
  have hinfo : ex217_2Form.infoOf ex217_2Form_hm1 = ex217_2Form.infoOf ex217_2Form_hm0 :=
    Subtype.ext rfl
  have hpay₂ : ∀ s, ex217_2Form.purePayoff ex217_2_finite ex217_2bPay s () = 1 / 2 := by
    intro s
    rw [ex217_2_purePayoff ex217_2Form ex217_2_finite ex217_2_h0 ex217_2_chance ex217_2_half
      (fun _ => ex217_2_terminal_iff) ex217_2Form_hm0 ex217_2Form_hm1, hinfo]
    generalize (s () (ex217_2Form.infoOf ex217_2Form_hm0)).1 = x
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num
  have hact : ∀ (S : ex217_2Split.InfoSet ()) (a : Fin 2), a ∈ ex217_2Split.actionsAt S.1 := by
    rintro ⟨_, h, hm, rfl⟩ a h' hh'
    rw [Set.mem_singleton_iff.mp hh']
    refine ex217_2_mem_H.mpr ?_
    rcases ex217_2_movesAt_iff.mp hm with rfl | rfl
    · revert a
      decide
    · revert a
      decide
  let t : ex217_2Split.PureStrategy () := fun S =>
    if [0] ∈ S.1 then ⟨0, hact S 0⟩ else ⟨1, hact S 1⟩
  have ht0 : (t (ex217_2Split.infoOf ex217_2Split_hm0)).1 = 0 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have ht1 : (t (ex217_2Split.infoOf ex217_2Split_hm1)).1 = 1 := by
    simp [t, ImperfectGameForm.infoOf, ofChance]
  have hpay₁ := ex217_2_purePayoff ex217_2Split ex217_2_finite ex217_2_h0 ex217_2_chance
    ex217_2_half (fun _ => ex217_2_terminal_iff) ex217_2Split_hm0 ex217_2Split_hm1
  have hne₁ : ∀ s₁, ex217_2Split.IsPureNE ex217_2_finite ex217_2bPay s₁ →
      ex217_2Split.purePayoff ex217_2_finite ex217_2bPay s₁ () = 1 := by
    intro s₁ hs₁
    have hd := hs₁ () t
    rw [fig214_1_update, hpay₁, hpay₁] at hd
    simp only [ht0, ht1, ↓reduceIte] at hd
    rw [hpay₁]
    generalize (s₁ () (ex217_2Split.infoOf ex217_2Split_hm0)).1 = x at hd ⊢
    generalize (s₁ () (ex217_2Split.infoOf ex217_2Split_hm1)).1 = y at hd ⊢
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by fin_cases y <;> simp : y = 0 ∨ y = 1) with rfl | rfl <;>
      first | (norm_num [Fin.ext_iff] at hd; done) | norm_num [Fin.ext_iff]
  refine ⟨hsplit, ex217_2_chance, fun i h hm h' hh' hp => ?_,
    fun s => ⟨fun i t => by rw [hpay₂, hpay₂], hpay₂ s⟩, hne₁, fun s s₁ hag hs₁ => ?_⟩
  · have hh2 : h' = [0] ∨ h' = [1] := by
      rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;>
        simpa [mem_info_ofLists, ex217_2Info] using hh'
    rcases ex217_2_movesAt_iff.mp hm with rfl | rfl <;> rcases hh2 with rfl | rfl <;>
      first | rfl | exact absurd hp (by decide)
  · have h1 := hne₁ s₁ hs₁
    rw [hpay₁, hag () [0] ex217_2Split_hm0 ex217_2Form_hm0,
      hag () [1] ex217_2Split_hm1 ex217_2Form_hm1, hinfo] at h1
    generalize (s () (ex217_2Form.infoOf ex217_2Form_hm0)).1 = x at h1
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num at h1

end OR.ImperfectInformation
