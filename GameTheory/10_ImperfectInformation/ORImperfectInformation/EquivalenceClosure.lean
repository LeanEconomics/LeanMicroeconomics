/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.EquivalenceExamples

/-!
# Closing §11.2: chance moves, Thompson's converse, Figures 210.1 and 211.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, pp. 208-211.

## Main results

* Claim 11.2 (n), p. 209 ("the result [Exercise 208.1(b)] holds even for games with chance
  moves") is false: in the one-player game `chGame` (chance chooses `x ∈ {0, 1}` with equal
  probabilities, then the informed player chooses `y ∈ {0, 1}`, letter `y`) the strategies
  `y ≡ 0`, `y = x`, `y ≡ 1` have expected payoffs `0`, `1/2`, `1` (payoff = letter), while every
  strategy of a game whose only nonterminal history is `∅` yields a sure letter or is the only
  strategy. So no such game has the reduced strategic form of `chGame` (`claim_11_2_n`), and by
  `Equivalent.sameReducedForm` none is equivalent to it (`claim_11_2_n_printed_false`).
* No principle creates or removes a chance move (`PrincipleStep.hasChance_iff`,
  `Equivalent.hasChance_iff`; for coalescing through `IsCoalescing.exists_coalExp`).
* Claim 11.2 (o), p. 209 (Thompson's converse) is false as formalised when chance moves are
  allowed: a fair coin toss whose outcomes carry one letter and the game with no move have the
  same reduced strategic form but are not equivalent (`claim_11_2_o_printed_false`). The
  converse for games without chance moves is stated as `ThompsonConverseNoChance` and not
  proved (OPEN: O&R know no elegant proof).
-/

namespace OR.ImperfectInformation

universe u

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {O : Type*}

/-! ### Values in one-player games -/

/-- The expected payoff `w` of the lottery of letters of a strategy of the single player. -/
noncomputable def oneVal (X : LabeledForm Unit O) (w : O → ℝ) (x : X.form.PureStrategy ()) : ℝ :=
  lotteryExpect (X.out fun _ => x) w

/-- Equivalent strategies (Definition 95.1) of the single player have the same value. -/
theorem oneVal_eq_of_equiv {X : LabeledForm Unit O} (w : O → ℝ) {x y : X.form.PureStrategy ()}
    (h : IsEquivalentStrategy (X.sGame fun _ => w) () x y) : oneVal X w x = oneVal X w y := by
  have hi := h (fun _ => x) (fun _ => y) (funext fun j => absurd rfl j.2) rfl rfl ()
  exact (X.indifferent_iff (fun _ => w) () _ _).mp hi

/-- Two one-player games with the same reduced strategic form: if the first has three strategies
with pairwise different values, so has the second. -/
theorem sameReducedForm_three {X Y : LabeledForm Unit O} (hXY : SameReducedForm X Y)
    (w : O → ℝ) {x₁ x₂ x₃ : X.form.PureStrategy ()} (h12 : oneVal X w x₁ ≠ oneVal X w x₂)
    (h13 : oneVal X w x₁ ≠ oneVal X w x₃) (h23 : oneVal X w x₂ ≠ oneVal X w x₃) :
    ∃ y₁ y₂ y₃ : Y.form.PureStrategy (), oneVal Y w y₁ ≠ oneVal Y w y₂ ∧
      oneVal Y w y₁ ≠ oneVal Y w y₃ ∧ oneVal Y w y₂ ≠ oneVal Y w y₃ := by
  obtain ⟨T, hT⟩ := exists_isRepresentativeSet (X.sGame fun _ => w)
  obtain ⟨T', hT'⟩ := exists_isRepresentativeSet (Y.sGame fun _ => w)
  obtain ⟨e, he⟩ := hXY (fun _ => w) T T' hT hT'
  have hr : ∀ x, oneVal X w (repOf hT () x).1 = oneVal X w x :=
    fun x => (oneVal_eq_of_equiv w (repOf_equiv hT () x)).symm
  have key : ∀ x x', oneVal X w x ≠ oneVal X w x' →
      oneVal Y w (e () (repOf hT () x)).1 ≠ oneVal Y w (e () (repOf hT () x')).1 := by
    intro x x' hne heq
    apply hne
    rw [← hr x, ← hr x']
    have hY : Indifferent ((reducedForm (Y.sGame fun _ => w) T').pref ())
        (fun j => e j (repOf hT () x)) (fun j => e j (repOf hT () x')) :=
      (Y.indifferent_iff (fun _ => w) () _ _).mpr heq
    have hX : Indifferent ((reducedForm (X.sGame fun _ => w) T).pref ())
        (fun _ => repOf hT () x) (fun _ => repOf hT () x') :=
      ⟨(he () _ _).mpr hY.1, (he () _ _).mpr hY.2⟩
    exact (X.indifferent_iff (fun _ => w) () _ _).mp hX
  exact ⟨_, _, _, key _ _ h12, key _ _ h13, key _ _ h23⟩

/-- In a one-player game whose only nonterminal history is `∅`, either every strategy yields a
sure letter, or the player has a single strategy. -/
theorem root_only_out (Y : LabeledForm Unit O)
    (hY : ∀ g, Y.form.base.form.IsNonterminal g → g = []) :
    (∀ y : Y.form.PureStrategy (), ∃ o, Y.out (fun _ => y) = PMF.pure o) ∨
      ∀ y y' : Y.form.PureStrategy (), y = y' := by
  by_cases hm : MovesAt Y.form.base () []
  · refine Or.inl fun y => ?_
    have hF := Y.hasFiniteHorizon
    set σ := Y.form.toHistProfile fun _ => y
    set c := Y.form.base.form.act (Y.form.base.fillChance σ) [] hm.1
    refine ⟨Y.lab [c], ?_⟩
    change (Y.form.base.histLottery σ []).map Y.lab = _
    rw [Y.form.base.histLottery_player hF σ hm.1 (by rw [hm.2]; exact Option.some_ne_none _)]
    have hn : ¬ Y.form.base.form.IsNonterminal ([] ++ [c]) := fun h => by
      simpa using hY _ h
    rw [Y.form.base.histLottery_of_not_isNonterminal σ hn, PMF.pure_map]
    rfl
  · refine Or.inr fun y y' => funext fun S => ?_
    obtain ⟨S, h, hh, rfl⟩ := S
    have e := hY h hh.1
    subst e
    exact absurd hh hm

/-! ### The counterexample: chance, then an informed choice -/

/-- The histories of `chGame`: chance chooses `x = 0` or `1`, then the player chooses `y`. -/
def chHist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- Chance moves at the root; the player after each move of chance. -/
def chPlayer : List (Fin 2) → Option Unit
  | [] => none
  | _ => some ()

/-- The histories, player function and chance probabilities (`1/2` each) of `chGame`. -/
noncomputable abbrev chBase : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList chHist (by decide) (by decide) chPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ chHist, chPlayer h = none → h ++ [a] ∈ chHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The player is informed of the move of chance. -/
def chInfo : List (Fin 2) → List (List (Fin 2))
  | [0] => [[0]]
  | [1] => [[1]]
  | _ => []

/-- The game form of `chGame`. -/
noncomputable abbrev chForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists chBase chHist chPlayer (fun _ => Iff.rfl) (fun _ => rfl) chInfo (by decide)

/-- The letter of `(x, y)` is the player's choice `y`. -/
def chLab : List (Fin 2) → Fin 2
  | [_, y] => y
  | _ => 0

theorem ch_finite : chBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite chHist (by decide) (by decide) _)

/-- The one-player game with a chance move of claim 11.2 (n). -/
noncomputable abbrev chGame : LabeledForm.{0} Unit (Fin 2) := ⟨Fin 2, chForm, chLab, ch_finite⟩

theorem ch_movesAt_iff {h : List (Fin 2)} : MovesAt chForm.base () h ↔ h = [0] ∨ h = [1] := by
  rw [movesAt_iff_list (L := chHist) (P := chPlayer) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    decide
  · rintro (rfl | rfl) <;> decide

theorem ch_isChance : chForm.base.IsChanceHistory [] :=
  ⟨⟨⟨[], by decide, rfl⟩, 0, ⟨[0], by decide, rfl⟩⟩, rfl⟩

/-- `chGame` has a chance move. -/
theorem ch_not_noChance : ¬ NoChance chForm := fun h => h [] ch_isChance

/-- `chGame` has perfect information, so no information set contains a history and a
subhistory. -/
theorem ch_noSubhistoryInfo : NoSubhistoryInfo chForm := by
  intro i h t ht hm hmem
  rcases ch_movesAt_iff.mp hm with rfl | rfl <;>
  · rw [mem_info_ofLists] at hmem
    revert hmem
    rcases t with _ | ⟨x, t⟩
    · exact absurd rfl ht
    · simp [chInfo]

/-- Every action is available at every information set of `chGame`. -/
theorem ch_actionsAt {S : Set (List (Fin 2))} (hS : S ∈ chForm.infoSets ()) (a : Fin 2) :
    a ∈ chForm.actionsAt S := by
  obtain ⟨h, hm, rfl⟩ := hS
  intro g hg
  rw [mem_info_ofLists] at hg
  rcases ch_movesAt_iff.mp hm with rfl | rfl <;>
  · simp only [chInfo, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    refine ⟨_, ?_, rfl⟩
    revert a
    decide

open Classical in
/-- The strategy choosing `f x` after the move `x` of chance. -/
noncomputable def chStrat (f : Fin 2 → Fin 2) : chForm.PureStrategy () :=
  chForm.mkStrategy (fun S => if [1] ∈ S then f 1 else f 0) fun _ hS => ch_actionsAt hS _

/-- The lottery of letters of `chStrat f`: `f x` with `x` uniform. -/
theorem ch_out (f : Fin 2 → Fin 2) :
    chGame.out (fun _ => chStrat f) =
      (PMF.uniformOfFintype (Fin 2)).bind fun x => PMF.pure (f x) := by
  have hF := chGame.hasFiniteHorizon
  set σ := chForm.toHistProfile fun _ => chStrat f
  change (chForm.base.histLottery σ []).map chLab = _
  rw [chForm.base.histLottery_chance hF σ ch_isChance, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  have hm : MovesAt chForm.base () ([] ++ [x]) := ch_movesAt_iff.mpr (by revert x; decide)
  have hact : chForm.base.form.act (chForm.base.fillChance σ) ([] ++ [x]) hm.1 = f x := by
    refine chForm.act_eq_of_pick _ hm ?_
    unfold chStrat
    rw [chForm.pick_mkStrategy _ _ (chForm.info_mem_infoSets hm)]
    congr 1
    simp only [mem_info_ofLists]
    fin_cases x <;> simp [chInfo]
  rw [chForm.base.histLottery_player hF σ hm.1 (by rw [hm.2]; exact Option.some_ne_none _), hact]
  have hn : ¬ chForm.base.form.IsNonterminal ([] ++ [x] ++ [f x]) := by
    rintro ⟨-, c, ⟨y, hy, e⟩⟩
    have key : ∀ x d c : Fin 2, ∀ y ∈ chHist, [] ++ [x] ++ [d] ++ [c] = y → False := by decide
    exact key x (f x) c y hy e
  rw [chForm.base.histLottery_of_not_isNonterminal σ hn, PMF.pure_map]
  rfl

/-- The payoff `w(o) = o` of the letters. -/
def chW (o : Fin 2) : ℝ := (o : ℕ)

theorem ch_val_const (d : Fin 2) : oneVal chGame chW (chStrat fun _ => d) = chW d := by
  unfold oneVal
  rw [ch_out, PMF.bind_const, lotteryExpect_pure]

theorem ch_val_id : oneVal chGame chW (chStrat id) = 1 / 2 := by
  unfold oneVal
  rw [ch_out]
  simp only [id, PMF.bind_pure]
  rw [lotteryExpect_eq_sum (S := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp [Fin.sum_univ_two, PMF.uniformOfFintype_apply, chW]

/-- **Claim** (O&R, §11.2, p. 209), corrected. With chance moves, Exercise 208.1(b) fails
already for the reduced strategic form: the one-player game `chGame` (chance chooses
`x ∈ {0, 1}`, the informed player then chooses the letter `y`), which has perfect information,
has the same reduced strategic form as no game whose only nonterminal history (if any) is `∅`. -/
theorem claim_11_2_n :
    ¬ NoChance chForm ∧ NoSubhistoryInfo chForm ∧
      ¬ ∃ Y : LabeledForm Unit (Fin 2), SameReducedForm chGame Y ∧
        ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  refine ⟨ch_not_noChance, ch_noSubhistoryInfo, ?_⟩
  rintro ⟨Y, hXY, hY⟩
  have h0 := ch_val_const 0
  have h1 := ch_val_const 1
  have hid := ch_val_id
  simp only [chW, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  obtain ⟨y₁, y₂, y₃, h12, h13, h23⟩ := sameReducedForm_three hXY chW
    (x₁ := chStrat fun _ => 0) (x₂ := chStrat id) (x₃ := chStrat fun _ => 1)
    (by rw [h0, hid]; norm_num) (by rw [h0, h1]; norm_num) (by rw [hid, h1]; norm_num)
  rcases root_only_out Y hY with hp | hs
  · obtain ⟨o₁, e₁⟩ := hp y₁
    obtain ⟨o₂, e₂⟩ := hp y₂
    obtain ⟨o₃, e₃⟩ := hp y₃
    simp only [oneVal, e₁, e₂, e₃, lotteryExpect_pure] at h12 h13 h23
    have : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
    rcases this o₁ o₂ o₃ with e | e | e
    · exact h12 (by rw [e])
    · exact h13 (by rw [e])
    · exact h23 (by rw [e])
  · exact h12 (by rw [hs y₁ y₂])

/-- **Claim** (O&R, §11.2, p. 209): "The result holds even for games with chance moves" is false
as printed. `chGame` is a one-player game with a chance move in which no information set contains
a history and a subhistory, but it is equivalent (by the four principles) to no game whose only
nonterminal history is `∅`: equivalent games have the same reduced strategic form
(`Equivalent.sameReducedForm`), and `claim_11_2_n`. -/
theorem claim_11_2_n_printed_false :
    ¬ NoChance chForm ∧ NoSubhistoryInfo chForm ∧
      ¬ ∃ Y : LabeledForm.{0} Unit (Fin 2), Equivalent chGame Y ∧
        ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  refine ⟨ch_not_noChance, ch_noSubhistoryInfo, ?_⟩
  rintro ⟨Y, hXY, hY⟩
  exact claim_11_2_n.2.2 ⟨Y, hXY.sameReducedForm, hY⟩

/-! ### No principle creates or removes a chance move -/

variable {N : Type*}

/-- The game has a history after which chance moves. -/
def HasChance (X : LabeledForm N O) : Prop := ∃ h, X.form.base.IsChanceHistory h

/-- Removing a superfluous move keeps the existence of a chance history. -/
theorem IsSuperfluous.hasChance_iff {A : Type*} [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i : N} {h : List A} {a : A}
    (hs : IsSuperfluous F F' lab lab' i h a) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  constructor
  · rintro ⟨k, hk⟩
    have toF' : ∀ g, F.base.IsChanceHistory (superIns h a g) → F'.base.IsChanceHistory g := by
      intro g hg
      have hn := (hs.nonterminal_iff g).mpr hg.1
      exact ⟨hn, (hs.player' g hn).trans hg.2⟩
    by_cases hp : h <+: k
    · obtain ⟨t, rfl⟩ := hp
      rcases t with _ | ⟨b, t⟩
      · exact absurd (by simpa using hk) hs.movesAt.not_chance
      · have hb : h ++ [b] ∈ F.base.form.H :=
          F.base.form.mem_of_append_mem _ t (by simpa using hk.1.1)
        have hn : F.base.form.IsNonterminal (h ++ a :: t) := by
          obtain ⟨c, hc⟩ := (ExtensiveGameForm.isNonterminal_iff _).mp hk.1
          refine ⟨(hs.mem_iff b t hb).mpr hk.1.1, c, ?_⟩
          have := (hs.mem_iff b (t ++ [c]) hb).mpr (by simpa using hc)
          simpa using this
        have hpl : F.base.form.player (h ++ a :: t) = none := by
          cases hq : F.base.form.player (h ++ a :: t) with
          | none => rfl
          | some j =>
            have hm : MovesAt F.base j (h ++ a :: t) := ⟨hn, hq⟩
            exact absurd hk (F.info_movesAt j _ hm _ (hs.info_mem b t j hb hm)).not_chance
        refine ⟨h ++ t, toF' _ ?_⟩
        rw [superIns_append]
        exact ⟨hn, hpl⟩
    · exact ⟨k, toF' k (by rw [superIns_of_not hp]; exact hk)⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (hs.nonterminal_iff g).mp hg.1, (hs.player' g hg.1).symm.trans hg.2⟩

/-- Every history of `Γ` other than the deleted `(h', a)` is the image of a history of the
coalesced game. -/
theorem IsCoalescing.exists_coalExp {A : Type*} {F : ImperfectGameForm N A}
    {F' : ImperfectGameForm N (A ⊕ A)} {lab : List A → O} {lab' : List (A ⊕ A) → O} {i : N}
    {I : Set (List A)} {a : A} (hc : IsCoalescing F F' lab lab' i I a)
    (hF : F.base.form.H.Finite) :
    ∀ n (k : List A), k.length ≤ n → k ∈ F.base.form.H → k ∉ (fun g => g ++ [a]) '' I →
      ∃ g, g ∈ F'.base.form.H ∧ coalExp a g = k := by
  intro n
  induction n with
  | zero =>
    intro k hl _ _
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    refine ⟨[], (hc.mem' []).mpr ⟨F.base.form.nil_mem, fun p x hp => ?_⟩, rfl⟩
    simp at hp
  | succ n ih =>
    intro k hl hk hJ
    rcases List.eq_nil_or_concat k with rfl | ⟨k0, c, rfl⟩
    · exact ih [] (Nat.zero_le _) hk hJ
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl hk hJ ⊢
      have hk0 : k0 ∈ F.base.form.H := F.base.form.mem_of_append_mem _ _ hk
      by_cases hk0J : k0 ∈ (fun g => g ++ [a]) '' I
      · obtain ⟨p, hpI, rfl⟩ := hk0J
        have hpJ : p ∉ (fun g => g ++ [a]) '' I := fun h => hc.not_mem_of_mem_next hF h hpI
        obtain ⟨gp, hgp, e⟩ := ih p (by simp at hl; omega)
          (F.base.form.mem_of_append_mem _ _ hk0) hpJ
        refine ⟨gp ++ [Sum.inr c], (hc.mem_concat_iff hgp _).mpr ⟨?_, fun _ e' => ?_,
          fun _ _ => e ▸ hpI⟩, ?_⟩
        · rw [e]; simpa using hk
        · exact Sum.inr_ne_inl e'
        · rw [coalExp_concat, e]; simp
      · obtain ⟨g0, hg0, e⟩ := ih k0 (by omega) hk0 hk0J
        refine ⟨g0 ++ [Sum.inl c], (hc.mem_concat_iff hg0 _).mpr ⟨by rw [e]; exact hk,
          fun hI e' => hJ ⟨k0, e ▸ hI, ?_⟩, fun _ e' => (Sum.inl_ne_inr e').elim⟩, ?_⟩
        · rw [Sum.inl_injective e']
        · rw [coalExp_concat, e]; rfl

/-- Coalescing keeps the existence of a chance history. -/
theorem IsCoalescing.hasChance_iff {A : Type*} {F : ImperfectGameForm N A}
    {F' : ImperfectGameForm N (A ⊕ A)} {lab : List A → O} {lab' : List (A ⊕ A) → O} {i : N}
    {I : Set (List A)} {a : A} (hc : IsCoalescing F F' lab lab' i I a)
    (hF : F.base.form.H.Finite) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  constructor
  · rintro ⟨k, hk⟩
    have hJ : k ∉ (fun g => g ++ [a]) '' I := fun h =>
      (F.movesAt_of_mem hc.next_infoSets h).not_chance hk
    obtain ⟨g, hg, rfl⟩ := hc.exists_coalExp hF _ k le_rfl hk.1.1 hJ
    have hn := (hc.nonterminal_iff hg).mpr hk.1
    exact ⟨g, hn, (hc.player' g hn).trans hk.2⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (hc.nonterminal_iff hg.1.1).mp hg.1, (hc.player' g hg.1).symm.trans hg.2⟩

/-- Interchange of moves keeps the existence of a chance history. -/
theorem IsInterchange.hasChance_iff {A : Type*} [DecidableEq A] {F F' : ImperfectGameForm N A}
    {lab lab' : List A → O} {i j : N} {hi hj : List A} {H0 : List (List A)}
    (hx : IsInterchange F F' lab lab' i j hi hj H0) :
    (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g := by
  have hnt : ∀ g, InterOrd H0 g →
      (F'.base.form.IsNonterminal g ↔ F.base.form.IsNonterminal (interSw H0 g)) := by
    intro g hg
    unfold ExtensiveGameForm.IsNonterminal
    rw [hx.mem_ord hg.2]
    simp only [hx.mem_ord_concat hg]
  have hpl : ∀ g, InterOrd H0 g → F'.base.form.IsNonterminal g →
      F'.base.form.player g = F.base.form.player (interSw H0 g) := by
    intro g hg hn
    rw [hx.player' g hn]
    simp [hg.1, hg.2]
  constructor
  · rintro ⟨k, hk⟩
    have hinv := interSw_interSw hx.prefixFree k
    have hord : InterOrd H0 (interSw H0 k) := by
      constructor
      · intro hm
        have e1 : interSw H0 (interSw H0 k) = interSw H0 k := by
          have := interSw_of_mem hx.prefixFree hm []
          simpa [swap2] using this
        have e : k = interSw H0 k := hinv.symm.trans e1
        exact (hx.movesAt_of_mem (e ▸ hm)).not_chance hk
      · intro hm
        obtain ⟨h0, hh0, b, e⟩ := interMid_iff.mp hm
        have e' : k = h0 ++ [b] := by
          rw [← hinv, e]
          have := interSw_of_mem hx.prefixFree hh0 [b]
          simpa [swap2] using this
        have hmem : h0 ++ [b] ∈ F.base.form.H := e' ▸ hk.1.1
        exact (F.info_movesAt j hj hx.movesAt_j _ (hx.next h0 hh0 b hmem)).not_chance (e' ▸ hk)
    have hn : F'.base.form.IsNonterminal (interSw H0 k) :=
      (hnt _ hord).mpr (by rw [hinv]; exact hk.1)
    exact ⟨_, hn, (hpl _ hord hn).trans (by rw [hinv]; exact hk.2)⟩
  · rintro ⟨g, hg⟩
    have hord : InterOrd H0 g := by
      constructor
      · intro hm
        exact (hx.movesAt_h0 hm).not_chance hg
      · intro hm
        obtain ⟨h0, hh0, b, rfl⟩ := interMid_iff.mp hm
        exact (hx.movesAt_mid hh0 hg.1.1).not_chance hg
    exact ⟨_, (hnt g hord).mp hg.1, ((hpl g hord hg.1).symm.trans hg.2)⟩

/-- **Claim** (O&R, §11.2, pp. 205-209). None of the four principles creates or removes a chance
move: one step keeps the existence of a chance history. -/
theorem PrincipleStep.hasChance_iff {X Y : LabeledForm.{u} N O} (h : PrincipleStep X Y) :
    HasChance X ↔ HasChance Y := by
  rcases h with ⟨A, F, F', lab, hF, hF', i, I, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, h, a, hs, rfl, rfl⟩ |
      ⟨A, F, F', lab, lab', hF, hF', i, I, a, hs, rfl, rfl⟩ |
      ⟨A, _, F, F', lab, lab', hF, hF', i, j, hi, hj, H0, hs, rfl, rfl⟩
  · change (∃ g, F.base.IsChanceHistory g) ↔ ∃ g, F'.base.IsChanceHistory g
    rw [hs.base_eq]
  · exact hs.hasChance_iff
  · exact hs.hasChance_iff hF
  · exact hs.hasChance_iff

/-- Games equivalent according to the principles both have, or both lack, a chance move. -/
theorem Equivalent.hasChance_iff {X Y : LabeledForm.{u} N O} (h : Equivalent X Y) :
    HasChance X ↔ HasChance Y := by
  induction h with
  | rel x y hxy => exact hxy.hasChance_iff
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Thompson's converse fails with chance moves -/

/-- The histories of `coinGame`: chance chooses `0` or `1`, and the game ends. -/
def coinHist : List (List (Fin 2)) := [[], [0], [1]]

/-- Chance moves at the root. -/
def coinPlayer : List (Fin 2) → Option Unit
  | _ => none

/-- The game form in which chance tosses a fair coin and nothing else happens. -/
noncomputable abbrev coinBase : ChanceGameForm Unit (Fin 2) where
  form := ExtensiveGameForm.ofList coinHist (by decide) (by decide) coinPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, e0⟩, b, ⟨z, hz, e⟩⟩, -⟩ := hc
    subst e0
    have key : ∀ a b, ∀ h ∈ coinHist, ∀ z ∈ coinHist, h ++ [b] = z → h ++ [a] ∈ coinHist := by
      decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a b h hy z hz e)

/-- `coinGame` as a game form with (empty) information sets. -/
noncomputable abbrev coinForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists coinBase coinHist coinPlayer (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => [])
    (by decide)

theorem coin_finite : coinBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coinHist (by decide) (by decide) _)

/-- A fair coin toss whose two outcomes are the same event. -/
noncomputable abbrev coinGame : LabeledForm.{0} Unit Unit :=
  ⟨Fin 2, coinForm, fun _ => (), coin_finite⟩

/-- The game with no move. -/
noncomputable abbrev emptyBase : ChanceGameForm Unit (Fin 2) :=
  ofListNoChance [[]] (by decide) (by decide) fun _ => ()

/-- The game with no move, as a game form. -/
noncomputable abbrev emptyForm : ImperfectGameForm Unit (Fin 2) :=
  ofLists emptyBase [[]] (fun _ => some ()) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => [])
    (by decide)

theorem empty_finite : emptyBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite [[]] (by decide) (by decide) _)

/-- The game with no move and the single letter `()`. -/
noncomputable abbrev emptyGame : LabeledForm.{0} Unit Unit :=
  ⟨Fin 2, emptyForm, fun _ => (), empty_finite⟩

theorem coin_not_movesAt (h : List (Fin 2)) : ¬ MovesAt coinForm.base () h :=
  fun hm => Option.some_ne_none _ (hm.2.symm.trans rfl)

theorem empty_not_movesAt (h : List (Fin 2)) : ¬ MovesAt emptyForm.base () h := by
  rintro ⟨⟨⟨y, hy, e0⟩, c, ⟨z, hz, e⟩⟩, -⟩
  subst e0
  revert e
  revert z
  revert c
  revert h
  decide

/-- Two lotteries over a single letter are equal. -/
theorem pmf_unit_eq (p q : PMF Unit) : p = q := by
  ext x
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at hp hq
  rw [Subsingleton.elim x default, hp, hq]

/-- **Claim** (O&R, §11.2, p. 209; Thompson 1952), false as stated when chance moves are
allowed. The fair coin toss `coinGame` (both outcomes the same letter) and the game `emptyGame`
with no move have the same reduced strategic form, no information set of either contains a
history and a subhistory, but they are not equivalent according to the four principles: none of
them creates or removes a chance move (`Equivalent.hasChance_iff`). So `ThompsonConverse` fails;
the converse is meant for games without chance moves (`ThompsonConverseNoChance`, OPEN). -/
theorem claim_11_2_o_printed_false : ¬ ThompsonConverse.{0, 0, 0} Unit Unit := by
  intro hT
  have hc : HasChance coinGame :=
    ⟨[], ⟨⟨[], by decide, rfl⟩, 0, ⟨[0], by decide, rfl⟩⟩, rfl⟩
  have he : ¬ HasChance emptyGame := by
    rintro ⟨h, ⟨⟨y, hy, e0⟩, c, ⟨z, hz, e⟩⟩, -⟩
    subst e0
    revert e
    revert z
    revert c
    revert h
    decide
  have hR : SameReducedForm coinGame emptyGame := by
    have x0 : coinForm.PureStrategy () := fun S => absurd S.2.choose_spec.1
      (coin_not_movesAt _)
    have y0 : emptyForm.PureStrategy () := fun S => absurd S.2.choose_spec.1
      (empty_not_movesAt _)
    exact IsCorrespondence.sameReducedForm (R := fun _ _ _ => True)
      ⟨fun _ _ => ⟨y0, trivial⟩, fun _ _ => ⟨x0, trivial⟩, fun _ _ _ => pmf_unit_eq _ _⟩
  have hns : ∀ F : ImperfectGameForm Unit (Fin 2), (∀ h, ¬ MovesAt F.base () h) →
      NoSubhistoryInfo F := fun F hF i h _ _ hm => absurd hm (hF h)
  exact he ((hT coinGame emptyGame (hns _ coin_not_movesAt) (hns _ empty_not_movesAt)
    hR).hasChance_iff.mp hc)

/-- Thompson's converse for games without chance moves (the setting in which O&R's four
principles, which never act on chance moves, can apply): any two finite games without chance
moves in which no information set contains a history and a subhistory, and which have the same
reduced strategic form, are equivalent according to the principles. Not proved (OPEN). -/
def ThompsonConverseNoChance (N O : Type*) [Finite N] : Prop :=
  ∀ X Y : LabeledForm.{u} N O, NoChance X.form → NoChance Y.form → NoSubhistoryInfo X.form →
    NoSubhistoryInfo Y.form → SameReducedForm X Y → Equivalent X Y

end OR.ImperfectInformation
