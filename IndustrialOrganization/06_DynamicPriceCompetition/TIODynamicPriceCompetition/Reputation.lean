/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.Supergame

/-!
# Reputation for friendly behaviour (Tirole, §6.5, pp. 256-261)

**The prisoner's dilemma of Figure 6.4** (`true` = cooperate `C`, `false` = fink `F`):
`repPay a b` is a player's payoff when he plays `a` and his opponent `b`; `repStage` is the same
game in MWG's form `g : Fin 2 → (Fin 2 → Bool) → ℝ`, so that MWG's repeated-game machinery
(`IsStageNash`, `IsFiniteRepeatedSPNE`, `IsRepeatedSPNE`, `nashReversion`) applies.

* `figure_6_4`, `claim_6_5_a`: `F` is strictly dominant and `(F, F)` is the unique Nash
  equilibrium;
* `claim_6_5_b`: repeated `T + 1` times (any discount factor), every subgame-perfect equilibrium
  plays `(F, F)` after every history (MWG's `finite_repeated_spne_iff`);
* `claim_6_5_c`: infinitely repeated, the grim trigger strategies (Nash reversion to `(F, F)`)
  sustaining `(C, C)` are a perfect equilibrium iff `δ ≥ 1/4`.

**The Kreps–Milgrom–Roberts–Wilson model (pp. 258-259).** Dates `t = 0, …, T`, `δ = 1`. Each
player is sane (payoffs of Figure 6.4) with probability `1 − α` and crazy with probability `α`;
the crazy type cooperates as long as the opponent has always cooperated, and finks otherwise
(`repCrazy`). Histories are lists of action pairs in chronological order, from the point of view
of the player concerned (own action first; `repSwap` gives the rival's view), and a strategy of a
sane type is a pure strategy `RepStrat` on such histories (the game is symmetric, so one type
serves both players). `repCont s o n x` is the payoff over the `n` dates following `x` when the
player uses `s` against `o`. Sequential rationality `repSeqOpt T μ s c o x`: at history `x`,
holding belief `μ` that the rival is crazy (strategy `c`, else the sane strategy `o`), no
strategy gives a higher expected payoff over the remaining dates.

* `rep_backward`: the backward-induction engine. On the histories extending `h`, if each rival
  crazy type's play there depends only on the date (or is believed absent), then any sequentially
  rational sane strategies fink at every history up to date `T`, for every system of beliefs.
* `claim_6_5_d_eqm`, `footnote_6_36`, `claim_6_5_d`: after a fink by player 1 (who must then be
  sane: `rep_crazy_never_first`), both finking to the end is an equilibrium continuation and the
  only one, and a sane player who finks at date 0 gets at most `4`.
* `claim_6_5_e_guarantee`: the crazy type's own strategy guarantees a sane player
  `α·3(T + 1) + (1 − α)(−1)` whatever the sane rival does; `claim_6_5_e`: there is `T₀` such
  that at every history of full cooperation `x` with `T − |x| ≥ T₀` finking is not sequentially
  rational for a sane player holding the (Bayes) belief `α` (`footnote_6_37`), whatever the sane
  rival's strategy, provided play after the fink is sequentially rational;
  `claim_6_5_e_date0` (date `0`); `claim_6_5_e_instance`: "always fink" is not an equilibrium.
* `claim_6_5_f_zero` (`α = 0`), `claim_6_5_g`, `footnote_6_39`: with no crazy type, or with a
  crazy type who always cooperates, sane players fink at every history in every sequentially
  rational profile, and always finking is sequentially rational.
* `claim_6_5_h_guarantee`: with tit-for-tat craziness, tit-for-tat guarantees the same
  `α·3(T + 1) − (1 − α)`; against tit for tat any strategy earns at most `3n + 1` over `n`
  dates (`repTFT_le`), so finking first costs at least `2` against the crazy type
  (`claim_6_5_h_crazy`); but tit for tat forgives, so a date-`0` fink earns `3(n + 1)` over
  `n + 2` dates against it (`claim_6_5_h_forgives`) and the `≤ 4` bound of §6.5.1 fails. The
  equilibrium claim itself is OPEN (cited, Kreps et al. 1982).

Departures (docs/corrections.md): the crazy type cooperates from date `0` (the book prints "date
1", but play starts at `t = 0` and the payoff `3(T + 1)` counts date `0`); `δ ≥ 1/4` is our
threshold for `claim_6_5_c`; strategies of sane types are pure; "cooperation as long as
`t ≤ T − T₀`" is proved in the one-shot form above (finking at a history of full cooperation is
not optimal), not as a description of a particular equilibrium (whose existence is not proved).
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower MWG.DynamicGames Function

/-! ### The prisoner's dilemma (Figure 6.4) -/

/-- The payoffs of Figure 6.4 (p. 258) to a player who plays `a` against `b`
(`true` = cooperate `C`, `false` = fink `F`): `(C,C) ↦ 3`, `(C,F) ↦ −1`, `(F,C) ↦ 4`,
`(F,F) ↦ 0`. -/
def repPay : Bool → Bool → ℝ
  | true, true => 3
  | true, false => -1
  | false, true => 4
  | false, false => 0

/-- Figure 6.4 as a two-player stage game in MWG's form: player `i` plays `x i`, his rival
`x (1 - i)`. -/
def repStage (i : Fin 2) (x : Fin 2 → Bool) : ℝ := repPay (x i) (x (1 - i))

theorem repPay_gain (b : Bool) : repPay true b + 1 ≤ repPay false b := by
  cases b <;> norm_num [repPay]

theorem repPay_le_four (a b : Bool) : repPay a b ≤ 4 := by
  cases a <;> cases b <;> norm_num [repPay]

theorem repPay_fink_nonpos (a : Bool) : repPay a false ≤ 0 := by
  cases a <;> norm_num [repPay]

theorem repStage_bound (i : Fin 2) (x : Fin 2 → Bool) : |repStage i x| ≤ 4 := by
  unfold repStage
  cases x i <;> cases x (1 - i) <;> norm_num [repPay]

/-- **Figure 6.4** (Tirole, p. 258). The payoff matrix (player 1 chooses the row):
`(C,C) = (3,3)`, `(C,F) = (−1,4)`, `(F,C) = (4,−1)`, `(F,F) = (0,0)`. -/
theorem figure_6_4 :
    (repStage 0 ![true, true], repStage 1 ![true, true]) = (3, 3) ∧
    (repStage 0 ![true, false], repStage 1 ![true, false]) = (-1, 4) ∧
    (repStage 0 ![false, true], repStage 1 ![false, true]) = (4, -1) ∧
    (repStage 0 ![false, false], repStage 1 ![false, false]) = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [repStage, repPay]

theorem repStage_update (q : Fin 2 → Bool) (i : Fin 2) (a : Bool) :
    repStage i (update q i a) = repPay a (q (1 - i)) := by
  fin_cases i <;> simp [repStage, update]

/-- **Claim** (Tirole, §6.5.1, p. 258). In the one-shot prisoner's dilemma finking is a
(strictly) dominant strategy for both players, and the only Nash equilibrium is `(F, F)`. -/
theorem claim_6_5_a :
    (∀ i (q : Fin 2 → Bool), repStage i (update q i true) < repStage i (update q i false)) ∧
    ∀ q : Fin 2 → Bool, IsStageNash repStage q ↔ q = fun _ => false := by
  refine ⟨fun i q => ?_, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · rw [repStage_update, repStage_update]
    linarith [repPay_gain (q (1 - i))]
  · funext j
    have h := hq j false
    rw [repStage_update] at h
    unfold repStage at h
    cases hj : q j
    · rfl
    · rw [hj] at h
      linarith [repPay_gain (q (1 - j))]
  · subst hq
    intro i a
    rw [repStage_update]
    cases a <;> simp [repStage, repPay]

theorem repStage_nash : IsStageNash repStage (fun _ => false) :=
  (claim_6_5_a.2 _).2 rfl

/-- **Claim** (Tirole, §6.5.1, p. 258). Repeating the prisoner's dilemma `T + 1` times does not
help: in every subgame-perfect equilibrium both players fink after every history (whatever the
discount factor), and for `δ ≥ 0` always finking is subgame perfect (MWG's
`finite_repeated_spne_iff`, backward induction). -/
theorem claim_6_5_b (δ : ℝ) (T : ℕ) :
    (∀ σ : OSProfile fun _ : Fin 2 => Bool, IsFiniteRepeatedSPNE repStage δ (T + 1) σ →
      ∀ h : OSHist fun _ : Fin 2 => Bool, h.length ≤ T → osPlay σ h = fun _ => false) ∧
    (0 ≤ δ → IsFiniteRepeatedSPNE repStage δ (T + 1) (fun _ _ => false)) := by
  have huniq : ∀ q, IsStageNash repStage q → q = fun _ => false := fun q => (claim_6_5_a.2 q).1
  refine ⟨fun σ hσ h hh => (finite_repeated_unique_spne huniq hσ).1 h (by omega), fun hδ => ?_⟩
  exact (finite_repeated_spne_iff hδ repStage_nash huniq _).2 fun _ _ => rfl

/-- **Claim** (Tirole, §6.5.1, p. 258). In the infinitely repeated prisoner's dilemma, collusion
`(C, C)` is sustained by the threat to revert to `(F, F)` forever (grim trigger, MWG's
`nashReversion`) iff `δ ≥ 1/4`; `(F, F)` remains the only Nash equilibrium of each period's game
(`claim_6_5_a`). -/
theorem claim_6_5_c {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE repStage δ (nashReversion (fun _ _ => true) fun _ => false) ↔ 1 / 4 ≤ δ := by
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  rw [nashReversion_spne_iff hδ0 hδ1 repStage_bound _ repStage_nash]
  simp only [pathValue_const repStage hδ0 hδ1]
  have h0 : ∀ i, repStage i (fun _ => false) = 0 := fun i => by simp [repStage, repPay]
  have h3 : ∀ i, repStage i (fun _ => true) = 3 := fun i => by simp [repStage, repPay]
  simp only [h0, h3, zero_div, mul_zero, add_zero]
  constructor
  · intro h
    have := h 0 0 false (by simp)
    rw [repStage_update] at this
    simp only [repPay] at this
    rw [le_div_iff₀ h1δ] at this
    linarith
  · intro hδ t i a ha
    have ha' : a = false := by cases a <;> simp_all
    subst ha'
    rw [repStage_update]
    simp only [repPay]
    rw [le_div_iff₀ h1δ]
    linarith

/-! ### The Kreps–Milgrom–Roberts–Wilson model (pp. 258-259) -/

/-- Histories of the finitely repeated game: the action pairs of dates `0, …, t − 1` in
chronological order, as seen by one player (own action first). -/
abbrev RepHist := List (Bool × Bool)

/-- A pure strategy (of a sane type): an action after each history. -/
abbrev RepStrat := RepHist → Bool

/-- The same history from the rival's point of view. -/
def repSwap (h : RepHist) : RepHist := h.map Prod.swap

/-- The payoff `∑` (no discounting, `δ = 1`) over the `n` dates following the history `x` of a
player using `s` against a rival using `o`. -/
def repCont (s o : RepStrat) : ℕ → RepHist → ℝ
  | 0, _ => 0
  | n + 1, x => repPay (s x) (o (repSwap x)) + repCont s o n (x ++ [(s x, o (repSwap x))])

/-- The crazy type (p. 258): cooperate as long as the opponent has cooperated, otherwise fink.
(This is also the strategy of claim 6.5.e: "cooperate unless the rival deviates, then fink".) -/
def repCrazy : RepStrat := fun h => h.all fun p => p.2

/-- Always fink. -/
def repFink : RepStrat := fun _ => false

/-- **Sequential rationality** of the sane type's strategy `s` at history `x` of the game with
dates `0, …, T`: with belief `μ` that the rival is crazy (and plays `c`) rather than sane (and
plays `o`), no strategy gives a higher expected payoff over the remaining `T + 1 − |x|` dates. -/
def repSeqOpt (T : ℕ) (μ : ℝ) (s c o : RepStrat) (x : RepHist) : Prop :=
  ∀ s' : RepStrat,
    μ * repCont s' c (T + 1 - x.length) x + (1 - μ) * repCont s' o (T + 1 - x.length) x ≤
      μ * repCont s c (T + 1 - x.length) x + (1 - μ) * repCont s o (T + 1 - x.length) x

theorem repSwap_swap (h : RepHist) : repSwap (repSwap h) = h := by
  simp [repSwap, List.map_map, Function.comp_def]

theorem repSwap_length (h : RepHist) : (repSwap h).length = h.length := by
  simp [repSwap]

theorem repSwap_prefix {h x : RepHist} (hx : h <+: x) : repSwap h <+: repSwap x :=
  hx.map _

theorem repSwap_prefix_iff {h x : RepHist} : repSwap h <+: x ↔ h <+: repSwap x := by
  constructor
  · intro hx
    have := repSwap_prefix hx
    rwa [repSwap_swap] at this
  · intro hx
    have := repSwap_prefix hx
    rwa [repSwap_swap] at this

theorem repCrazy_swap (x : RepHist) : repCrazy (repSwap x) = x.all fun p => p.1 := by
  simp [repCrazy, repSwap, List.all_map, Function.comp_def]

/-- A crazy player never takes the initiative to fink first (p. 259): if he finks after `x`,
his rival has finked in `x`. -/
theorem rep_crazy_never_first {x : RepHist} (hx : repCrazy x = false) : ∃ p ∈ x, p.2 = false := by
  simpa [repCrazy] using hx

/-- The payoff from `x` depends only on the strategy at histories at least as long as `x`. -/
theorem repCont_congr {s s' o : RepStrat} {L : ℕ} (hag : ∀ z : RepHist, L ≤ z.length → s' z = s z) :
    ∀ n (x : RepHist), L ≤ x.length → repCont s' o n x = repCont s o n x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [repCont, hag x hx]
    rw [ih _ (by simp; omega)]

/-- If `s` finks and the rival's play depends only on the date at the histories extending `b`
of length `L, …, L + k − 1`, the payoff over `k` dates is the same from any two such histories
of length `L`. -/
theorem repCont_len {s q : RepStrat} {b : RepHist} (k : ℕ) :
    ∀ (L : ℕ) (y y' : RepHist), b <+: y → b <+: y' → y.length = L → y'.length = L →
      (∀ z, b <+: z → L ≤ z.length → z.length < L + k → s z = false) →
      (∀ z z', b <+: z → b <+: z' → L ≤ z.length → z.length < L + k → z.length = z'.length →
        q (repSwap z) = q (repSwap z')) →
      repCont s q k y = repCont s q k y' := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro L y y' hy hy' hyl hyl' hs hq
    have hsy : s y = false := hs y hy (by omega) (by omega)
    have hsy' : s y' = false := hs y' hy' (by omega) (by omega)
    have hqy : q (repSwap y) = q (repSwap y') := hq y y' hy hy' (by omega) (by omega) (by omega)
    simp only [repCont, hsy, hsy', hqy]
    congr 1
    refine ih (L + 1) _ _ (hy.trans (List.prefix_append _ _))
      (hy'.trans (List.prefix_append _ _)) (by simp; omega) (by simp; omega)
      (fun z hz h1 h2 => hs z hz (by omega) (by omega))
      (fun z z' hz hz' h1 h2 h3 => hq z z' hz hz' (by omega) (by omega) h3)

/-- **One-shot dominance.** At history `x` (extending `b`) with `m + 1` dates left, suppose that
afterwards `s` finks and each rival type with positive weight plays a date-dependent action. If
`s` is sequentially rational at `x`, it finks at `x`. -/
theorem rep_fink_of_opt {s c o : RepStrat} {b x : RepHist} {μ : ℝ} {m : ℕ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hbx : b <+: x)
    (hs : ∀ z, b <+: z → x.length < z.length → z.length ≤ x.length + m → s z = false)
    (ho : ∀ z z', b <+: z → b <+: z' → x.length < z.length → z.length ≤ x.length + m →
      z.length = z'.length → o (repSwap z) = o (repSwap z'))
    (hc : μ = 0 ∨ ∀ z z', b <+: z → b <+: z' → x.length < z.length →
      z.length ≤ x.length + m → z.length = z'.length → c (repSwap z) = c (repSwap z'))
    (hopt : ∀ s' : RepStrat,
      μ * repCont s' c (m + 1) x + (1 - μ) * repCont s' o (m + 1) x ≤
        μ * repCont s c (m + 1) x + (1 - μ) * repCont s o (m + 1) x) :
    s x = false := by
  by_contra hsx
  have hsx' : s x = true := by simpa using hsx
  set s' : RepStrat := fun z => if z.length = x.length then false else s z with hs'
  have hag : ∀ z : RepHist, x.length + 1 ≤ z.length → s' z = s z := fun z hz => by
    have hne : z.length ≠ x.length := by omega
    simp [hs', hne]
  have key : ∀ q : RepStrat, (∀ z z', b <+: z → b <+: z' → x.length < z.length →
      z.length ≤ x.length + m → z.length = z'.length → q (repSwap z) = q (repSwap z')) →
      repCont s q (m + 1) x + 1 ≤ repCont s' q (m + 1) x := by
    intro q hq
    have hs'x : s' x = false := by simp [hs']
    simp only [repCont, hs'x, hsx']
    rw [repCont_congr hag m _ (by simp)]
    have hlen := repCont_len (s := s) (q := q) (b := b) m (x.length + 1)
      (x ++ [(true, q (repSwap x))]) (x ++ [(false, q (repSwap x))])
      (hbx.trans (List.prefix_append _ _)) (hbx.trans (List.prefix_append _ _)) (by simp)
      (by simp) (fun z hz h1 h2 => hs z hz (by omega) (by omega))
      (fun z z' hz hz' h1 h2 h3 => hq z z' hz hz' (by omega) (by omega) h3)
    rw [hlen]
    linarith [repPay_gain (q (repSwap x))]
  have hko := key o ho
  have h := hopt s'
  rcases hc with hμ | hc
  · subst hμ
    linarith
  · have hkc := key c hc
    nlinarith

/-- **Backward induction in the reputation game.** Let `h` be a history. Suppose that, on the
histories extending `h`, the crazy type of player 2 (strategy `c₂`, as seen by player 1) plays a
date-dependent action or is believed absent by player 1, and likewise for the crazy type of
player 1 (`c₁`) and player 2's beliefs. If the sane strategies `s₁`, `s₂` are sequentially
rational (for the beliefs `μ₁`, `μ₂`, which are otherwise arbitrary) at every history extending
`h` up to date `T`, then both sane types fink at every such history. -/
theorem rep_backward {T : ℕ} {h : RepHist} {s₁ s₂ c₁ c₂ : RepStrat} {μ₁ μ₂ : RepHist → ℝ}
    (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1) (hμ₂ : ∀ x, 0 ≤ μ₂ x ∧ μ₂ x ≤ 1)
    (hc₂ : (∀ x, h <+: x → μ₁ x = 0) ∨
      ∀ x y, h <+: x → h <+: y → x.length = y.length → c₂ (repSwap x) = c₂ (repSwap y))
    (hc₁ : (∀ x, h <+: x → μ₂ x = 0) ∨
      ∀ x y, h <+: x → h <+: y → x.length = y.length → c₁ x = c₁ y)
    (hs₁ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ c₂ s₂ x)
    (hs₂ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₂ x) s₂ c₁ s₁ (repSwap x)) :
    ∀ x, h <+: x → x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  suffices H : ∀ m, ∀ x, h <+: x → x.length + m = T → s₁ x = false ∧ s₂ (repSwap x) = false by
    intro x hx hxT
    exact H (T - x.length) x hx (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hxm
    have IH : ∀ z, h <+: z → x.length < z.length → z.length ≤ x.length + m →
        s₁ z = false ∧ s₂ (repSwap z) = false := fun z hz h1 h2 =>
      ih (T - z.length) (by omega) z hz (by omega)
    have hrem : T + 1 - x.length = m + 1 := by omega
    refine ⟨?_, ?_⟩
    · have hopt := hs₁ x hx (by omega)
      unfold repSeqOpt at hopt
      rw [hrem] at hopt
      refine rep_fink_of_opt (b := h) (hμ₁ x).1 (hμ₁ x).2 hx
        (fun z hz h1 h2 => (IH z hz h1 h2).1) (fun z z' hz hz' h1 h2 h3 => ?_) ?_ hopt
      · rw [(IH z hz h1 h2).2, (IH z' hz' (by omega) (by omega)).2]
      · rcases hc₂ with h0 | hc
        · exact Or.inl (h0 x hx)
        · exact Or.inr fun z z' hz hz' _ _ h3 => hc z z' hz hz' h3
    · have hopt := hs₂ x hx (by omega)
      unfold repSeqOpt at hopt
      rw [repSwap_length, hrem] at hopt
      have hb : repSwap h <+: repSwap x := repSwap_prefix hx
      refine rep_fink_of_opt (b := repSwap h) (hμ₂ x).1 (hμ₂ x).2 hb
        (fun z hz h1 h2 => ?_) (fun z z' hz hz' h1 h2 h3 => ?_) ?_ hopt
      · rw [repSwap_prefix_iff] at hz
        rw [repSwap_length] at h1 h2
        have := (IH (repSwap z) hz (by rwa [repSwap_length]) (by rwa [repSwap_length])).2
        rwa [repSwap_swap] at this
      · rw [repSwap_prefix_iff] at hz hz'
        rw [repSwap_length] at h1 h2
        rw [(IH (repSwap z) hz (by rwa [repSwap_length]) (by rw [repSwap_length]; omega)).1,
          (IH (repSwap z') hz' (by rw [repSwap_length]; omega)
            (by rw [repSwap_length]; omega)).1]
      · rcases hc₁ with h0 | hc
        · exact Or.inl (h0 x hx)
        · refine Or.inr fun z z' hz hz' _ _ h3 => ?_
          rw [repSwap_prefix_iff] at hz hz'
          exact hc _ _ hz hz' (by rw [repSwap_length, repSwap_length, h3])

/-- Against a rival who finks at all histories extending `x` (within the next `n` dates), the
payoff over those dates is at most `0`. -/
theorem repCont_nonpos {s q : RepStrat} :
    ∀ n (x : RepHist), (∀ z, x <+: z → z.length < x.length + n → q (repSwap z) = false) →
      repCont s q n x ≤ 0 := by
  intro n
  induction n with
  | zero => intro _ _; simp [repCont]
  | succ n ih =>
    intro x hq
    simp only [repCont]
    rw [hq x (List.prefix_refl x) (by omega)]
    have h1 := repPay_fink_nonpos (s x)
    have h2 := ih (x ++ [(s x, false)]) fun z hz hl =>
      hq z ((List.prefix_append _ _).trans hz) (by simp at hl; omega)
    linarith

/-- Always finking against a rival who finks gives `0`. -/
theorem repCont_fink_zero {q : RepStrat} :
    ∀ n (x : RepHist), (∀ z, x <+: z → q (repSwap z) = false) → repCont repFink q n x = 0 := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hq
    simp only [repCont]
    rw [hq x (List.prefix_refl x), ih _ fun z hz => hq z ((List.prefix_append _ _).trans hz)]
    simp [repFink, repPay]

/-- After player 1 has finked, the crazy type of player 2 finks at every later history. -/
theorem repCrazy_after_fink {h x : RepHist} (hf : ∃ p ∈ h, p.1 = false) (hx : h <+: x) :
    repCrazy (repSwap x) = false := by
  rw [repCrazy_swap, Bool.eq_false_iff]
  obtain ⟨p, hp, hp1⟩ := hf
  intro hall
  rw [List.all_eq_true] at hall
  have := hall p (hx.subset hp)
  simp_all

/-- **Claim** (Tirole, §6.5.1, p. 259), existence part. After a history `h` in which player 1
has finked, both (sane) players finking until the end is an equilibrium continuation: at every
later history, always finking is sequentially rational for player 1 (whatever his belief about
player 2) and for player 2 (who knows that player 1 is sane, `rep_crazy_never_first`). -/
theorem claim_6_5_d_eqm {T : ℕ} {h : RepHist} (hf : ∃ p ∈ h, p.1 = false) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∀ x, h <+: x → repSeqOpt T μ repFink repCrazy repFink x ∧
      repSeqOpt T 0 repFink repCrazy repFink (repSwap x) := by
  intro x hx
  have hcr : ∀ z, x <+: z → repCrazy (repSwap z) = false := fun z hz =>
    repCrazy_after_fink hf (hx.trans hz)
  have hfk : ∀ z : RepHist, repFink z = false := fun _ => rfl
  refine ⟨fun s' => ?_, fun s' => ?_⟩
  · rw [repCont_fink_zero _ _ hcr, repCont_fink_zero _ _ fun z _ => hfk _]
    have h1 := repCont_nonpos (s := s') (T + 1 - x.length) x fun z hz _ => hcr z hz
    have h2 := repCont_nonpos (s := s') (q := repFink) (T + 1 - x.length) x
      fun z _ _ => hfk _
    nlinarith
  · rw [repCont_fink_zero _ _ fun z _ => hfk _]
    have h2 := repCont_nonpos (s := s') (q := repFink) (T + 1 - (repSwap x).length) (repSwap x)
      fun z _ _ => hfk _
    simp only [zero_mul, zero_add, sub_zero, one_mul, mul_zero]
    exact h2

/-- **Footnote 36** (Tirole, p. 259). After a history `h` in which player 1 has finked, finking
by both sane players at every later date is the ONLY equilibrium continuation: if the sane
strategies are sequentially rational at every history extending `h` (player 1 with any beliefs,
player 2 knowing that player 1 is sane), both fink at all of them (at date `T` finking is
dominant; the crazy player 2 retaliates; backward induction). -/
theorem footnote_6_36 {T : ℕ} {h : RepHist} (hf : ∃ p ∈ h, p.1 = false) {s₁ s₂ : RepStrat}
    {μ₁ : RepHist → ℝ} (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1)
    (hs₁ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repCrazy s₂ x)
    (hs₂ : ∀ x, h <+: x → x.length ≤ T → repSeqOpt T 0 s₂ repCrazy s₁ (repSwap x)) :
    ∀ x, h <+: x → x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false :=
  rep_backward (μ₂ := fun _ => 0) hμ₁ (fun _ => ⟨le_rfl, zero_le_one⟩)
    (Or.inr fun x y hx hy _ => by rw [repCrazy_after_fink hf hx, repCrazy_after_fink hf hy])
    (Or.inl fun _ _ => rfl) hs₁ hs₂

/-- The payoff of a sane player 1 who finks at the history `x`,
when afterwards the sane rival finks: at most `4` against either type of rival. -/
theorem rep_fink_payoff {T : ℕ} {x : RepHist} (hxT : x.length ≤ T) {s₁ s₂ : RepStrat}
    (hsx : s₁ x = false)
    (hs₂ : ∀ z, x ++ [(false, s₂ (repSwap x))] <+: z → z.length ≤ T → s₂ (repSwap z) = false) :
    repCont s₁ repCrazy (T + 1 - x.length) x ≤ 4 ∧ repCont s₁ s₂ (T + 1 - x.length) x ≤ 4 := by
  have hrem : T + 1 - x.length = (T - x.length) + 1 := by omega
  rw [hrem]
  simp only [repCont, hsx]
  refine ⟨?_, ?_⟩
  · have h1 := repPay_le_four false (repCrazy (repSwap x))
    have h2 := repCont_nonpos (s := s₁) (q := repCrazy) (T - x.length)
      (x ++ [(false, repCrazy (repSwap x))])
      fun z hz _ => repCrazy_after_fink ⟨(false, repCrazy (repSwap x)), by simp, rfl⟩ hz
    linarith
  · have h1 := repPay_le_four false (s₂ (repSwap x))
    have h2 := repCont_nonpos (s := s₁) (q := s₂) (T - x.length)
      (x ++ [(false, s₂ (repSwap x))]) fun z hz hl => hs₂ z hz (by simp at hl; omega)
    linarith

/-- **Claim** (Tirole, §6.5.1, p. 259). If a (necessarily sane) player 1 finks at date `0` and
play afterwards is sequentially rational (`footnote_6_36`), his payoff is at most `4`: at most
`4` at date `0` and `0` at dates `1, …, T`, against either type of player 2. -/
theorem claim_6_5_d {T : ℕ} {s₁ s₂ : RepStrat} (h0 : s₁ [] = false) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {μ₁ : RepHist → ℝ} (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1)
    (hs₁ : ∀ x, [(false, s₂ [])] <+: x → x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repCrazy s₂ x)
    (hs₂ : ∀ x, [(false, s₂ [])] <+: x → x.length ≤ T →
      repSeqOpt T 0 s₂ repCrazy s₁ (repSwap x)) :
    α * repCont s₁ repCrazy (T + 1) [] + (1 - α) * repCont s₁ s₂ (T + 1) [] ≤ 4 := by
  have hfk := footnote_6_36 ⟨(false, s₂ []), by simp, rfl⟩ hμ₁ hs₁ hs₂
  have H := rep_fink_payoff (T := T) (x := []) (by simp) h0
    (fun z hz hl => (hfk z (by simpa [repSwap] using hz) hl).2)
  simp only [List.length_nil, Nat.sub_zero] at H
  nlinarith [H.1, H.2]

/-- The crazy strategy guarantees `−1` against any rival from a history in which the rival has
always cooperated, and `0` from one in which he has not. -/
theorem repCrazy_ge (o : RepStrat) :
    ∀ n (x : RepHist), ((x.all fun p => p.2) = true → -1 ≤ repCont repCrazy o n x) ∧
      ((x.all fun p => p.2) = false → 0 ≤ repCont repCrazy o n x) := by
  intro n
  induction n with
  | zero => intro x; simp [repCont]
  | succ n ih =>
    intro x
    have hcx : repCrazy x = x.all fun p => p.2 := rfl
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [repCont, hcx, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(true, false)])).2 (by simp)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(true, true)])).1 (by simp [hx])
        simp only [repPay]; linarith
    · simp only [repCont, hcx, hx]
      have := (ih (x ++ [(false, o (repSwap x))])).2 (by simp [hx])
      revert this
      cases o (repSwap x) <;> simp only [repPay] <;> intro this <;> linarith

/-- Two crazy types facing each other after full cooperation cooperate to the end. -/
theorem repCrazy_self (n : ℕ) :
    ∀ x : RepHist, (x.all fun p => p.1) = true → (x.all fun p => p.2) = true →
      repCont repCrazy repCrazy n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x h1 h2
    have hc1 : repCrazy x = true := h2
    have hc2 : repCrazy (repSwap x) = true := by rw [repCrazy_swap]; exact h1
    simp only [repCont, hc1, hc2]
    rw [ih _ (by simp [h1]) (by simp [h2])]
    simp only [repPay]
    push_cast
    ring

/-- **Claim** (Tirole, §6.5.1, p. 259), the guarantee. From a history of full cooperation `x`
with `n` dates left, the strategy "cooperate until the rival deviates, then fink" (the crazy
type's) gives a sane player `3n` against a crazy rival and at least `−1` against any sane rival
(he is caught cooperating for at most one period); hence, with belief `α`, at least
`α·3n + (1 − α)(−1)`. At date `0`, `n = T + 1`. -/
theorem claim_6_5_e_guarantee {α : ℝ} (hα1 : α ≤ 1) (o : RepStrat) (n : ℕ)
    {x : RepHist} (h1 : (x.all fun p => p.1) = true) (h2 : (x.all fun p => p.2) = true) :
    α * (3 * n) + (1 - α) * (-1) ≤
      α * repCont repCrazy repCrazy n x + (1 - α) * repCont repCrazy o n x := by
  rw [repCrazy_self n x h1 h2]
  have := ((repCrazy_ge o n x).1 h2)
  nlinarith

/-- For every `α > 0` there is `T₀` with `α·3n + (1 − α)(−1) > 4` for every `n > T₀`. -/
theorem rep_horizon {α : ℝ} (hα0 : 0 < α) :
    ∃ T₀ : ℕ, ∀ n : ℕ, T₀ < n → 4 < α * (3 * n) + (1 - α) * (-1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / (3 * α))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have h3 : 5 < 3 * α * n := by
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  nlinarith

/-- **Claim** (Tirole, §6.5.1, p. 259, with footnote 37). For every `α > 0` there is `T₀` such
that, at any history `x` of full cooperation with `T − |x| ≥ T₀` dates left after it, finking is
not sequentially rational for a sane player 1 holding the belief `α` (the Bayes posterior,
`footnote_6_37`), whatever the sane rival's strategy `s₂`, provided play after the fink is
sequentially rational (`footnote_6_36`): the fink yields at most `4`, cooperating until a
deviation yields at least `α·3(T − |x| + 1) − (1 − α) > 4`. In particular cooperation by both
players is observed as long as `t ≤ T − T₀`, in the sense that no sane player finks first. -/
theorem claim_6_5_e {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ (T : ℕ) (x : RepHist), (x.all fun p => p.1) = true →
      (x.all fun p => p.2) = true → x.length + T₀ ≤ T →
      ∀ (s₁ s₂ : RepStrat) (μ₁ : RepHist → ℝ), (∀ y, 0 ≤ μ₁ y ∧ μ₁ y ≤ 1) →
      (∀ y, x ++ [(false, s₂ (repSwap x))] <+: y → y.length ≤ T →
        repSeqOpt T (μ₁ y) s₁ repCrazy s₂ y) →
      (∀ y, x ++ [(false, s₂ (repSwap x))] <+: y → y.length ≤ T →
        repSeqOpt T 0 s₂ repCrazy s₁ (repSwap y)) →
      s₁ x = false → ¬ repSeqOpt T α s₁ repCrazy s₂ x := by
  obtain ⟨T₀, hT₀⟩ := rep_horizon hα0
  refine ⟨T₀, fun T x h1 h2 hT s₁ s₂ μ₁ hμ₁ hs₁ hs₂ hsx hopt => ?_⟩
  have hfk := footnote_6_36 ⟨(false, s₂ (repSwap x)), by simp, rfl⟩ hμ₁ hs₁ hs₂
  have H := rep_fink_payoff (by omega) hsx fun z hz hl => (hfk z hz hl).2
  have hg := claim_6_5_e_guarantee hα1 s₂ (T + 1 - x.length) h1 h2
  have hlt := hT₀ (T + 1 - x.length) (by omega)
  have := hopt repCrazy
  nlinarith [H.1, H.2]

/-- **Claim** (Tirole, §6.5.1, p. 259), date `0`. For a sufficiently long horizon `T ≥ T₀`,
finking at date `0` is not optimal for a sane player 1, whatever the sane player 2's strategy
(given sequentially rational play after the fink). By symmetry the same holds for player 2. -/
theorem claim_6_5_e_date0 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → ∀ (s₁ s₂ : RepStrat) (μ₁ : RepHist → ℝ),
      (∀ y, 0 ≤ μ₁ y ∧ μ₁ y ≤ 1) →
      (∀ y, [(false, s₂ [])] <+: y → y.length ≤ T → repSeqOpt T (μ₁ y) s₁ repCrazy s₂ y) →
      (∀ y, [(false, s₂ [])] <+: y → y.length ≤ T → repSeqOpt T 0 s₂ repCrazy s₁ (repSwap y)) →
      s₁ [] = false → ¬ repSeqOpt T α s₁ repCrazy s₂ [] := by
  obtain ⟨T₀, hT₀⟩ := claim_6_5_e hα0 hα1
  exact ⟨T₀, fun T hT s₁ s₂ μ₁ hμ₁ hs₁ hs₂ => hT₀ T [] rfl rfl (by simpa using hT) s₁ s₂ μ₁ hμ₁
    hs₁ hs₂⟩

/-- **Claim 6.5.e, an instance.** The hypotheses of `claim_6_5_e_date0` hold for "always fink"
(`claim_6_5_d_eqm`), and for long horizons "always fink" is NOT sequentially rational at date
`0`: both sane players finking throughout is not an equilibrium. -/
theorem claim_6_5_e_instance {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → (∀ y, [(false, repFink [])] <+: y →
      repSeqOpt T α repFink repCrazy repFink y ∧
        repSeqOpt T 0 repFink repCrazy repFink (repSwap y)) ∧
      ¬ repSeqOpt T α repFink repCrazy repFink [] := by
  obtain ⟨T₀, hT₀⟩ := claim_6_5_e_date0 hα0 hα1
  refine ⟨T₀, fun T hT => ⟨claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1,
    hT₀ T hT repFink repFink (fun _ => α) (fun _ => ⟨hα0.le, hα1⟩)
      (fun y hy _ => (claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1
        y hy).1)
      (fun y hy _ => (claim_6_5_d_eqm ⟨(false, false), by simp [repFink], rfl⟩ hα0.le hα1
        y hy).2) rfl⟩⟩

/-- The Bayes posterior that the rival is crazy, from the prior `α` and the likelihoods `pc`,
`ps` of the observed history under the crazy and the sane type's strategies. -/
noncomputable def repPosterior (α pc ps : ℝ) : ℝ := α * pc / (α * pc + (1 - α) * ps)

/-- A rival's (pure) strategy `o` is consistent with the history `x` (seen by the observer):
it prescribes the actions the rival took. -/
def RepConsistent (o : RepStrat) (x : RepHist) : Prop :=
  ∀ k, k < x.length → o (repSwap (x.take k)) = (x.getD k (true, true)).2

/-- The crazy type is consistent with every history in which both players always cooperated. -/
theorem repCrazy_consistent {x : RepHist} (h1 : (x.all fun p => p.1) = true)
    (h2 : (x.all fun p => p.2) = true) : RepConsistent repCrazy x := by
  intro k hk
  rw [repCrazy_swap]
  have hmem : x.getD k (true, true) ∈ x := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have h2' : (x.getD k (true, true)).2 = true := by
    simp only [List.all_eq_true] at h2; exact h2 _ hmem
  rw [h2']
  simp only [List.all_eq_true] at h1 ⊢
  exact fun p hp => h1 p (List.mem_of_mem_take hp)

/-- **Footnote 37** (Tirole, p. 259). If both types' strategies cooperate at dates
`0, …, t − 1`, the history of full cooperation is consistent with both types of rival
(likelihood `1` each), and the posterior is still the prior `α`. -/
theorem footnote_6_37 {α : ℝ} {x : RepHist} (h1 : (x.all fun p => p.1) = true)
    (h2 : (x.all fun p => p.2) = true) {s : RepStrat} (hs : RepConsistent s x) :
    RepConsistent repCrazy x ∧ RepConsistent s x ∧ repPosterior α 1 1 = α := by
  refine ⟨repCrazy_consistent h1 h2, hs, ?_⟩
  simp [repPosterior]

/-! ### §6.5.2: other kinds of craziness -/

/-- **Claim** (Tirole, §6.5.2, p. 259), `α = 0`. Without crazy types (beliefs `0` throughout),
every sequentially rational pair of strategies of the game with dates `0, …, T` has both
players finking at every history (cooperation is not sustainable; `claim_6_5_b`). -/
theorem claim_6_5_f_zero {T : ℕ} {s₁ s₂ c₁ c₂ : RepStrat}
    (hs₁ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T 0 s₁ c₂ s₂ x)
    (hs₂ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T 0 s₂ c₁ s₁ (repSwap x)) :
    ∀ x : RepHist, x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  intro x hx
  exact rep_backward (h := []) (μ₁ := fun _ => 0) (μ₂ := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨le_rfl, zero_le_one⟩)
    (Or.inl fun _ _ => rfl) (Or.inl fun _ _ => rfl) (fun y _ hy => hs₁ y hy)
    (fun y _ hy => hs₂ y hy) x (List.nil_prefix) hx

/-- The crazy type of §6.5.2 who cooperates no matter what. -/
def repAlwaysC : RepStrat := fun _ => true

/-- **Claim** (Tirole, §6.5.2, p. 259). If a crazy player cooperates no matter what, collusion
is not sustainable for any `α`: whatever the beliefs, every sequentially rational pair of sane
strategies finks at every history. -/
theorem claim_6_5_g {T : ℕ} {s₁ s₂ : RepStrat} {μ₁ μ₂ : RepHist → ℝ}
    (hμ₁ : ∀ x, 0 ≤ μ₁ x ∧ μ₁ x ≤ 1) (hμ₂ : ∀ x, 0 ≤ μ₂ x ∧ μ₂ x ≤ 1)
    (hs₁ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T (μ₁ x) s₁ repAlwaysC s₂ x)
    (hs₂ : ∀ x : RepHist, x.length ≤ T → repSeqOpt T (μ₂ x) s₂ repAlwaysC s₁ (repSwap x)) :
    ∀ x : RepHist, x.length ≤ T → s₁ x = false ∧ s₂ (repSwap x) = false := by
  intro x hx
  exact rep_backward (h := []) hμ₁ hμ₂ (Or.inr fun _ _ _ _ _ => rfl)
    (Or.inr fun _ _ _ _ _ => rfl) (fun y _ hy => hs₁ y hy) (fun y _ hy => hs₂ y hy) x
    (List.nil_prefix) hx

/-- Against a rival whose action is fixed, always finking does at least as well as any
strategy. -/
theorem repCont_le_fink (s : RepStrat) (b : Bool) :
    ∀ n (x : RepHist), repCont s (fun _ => b) n x ≤ repCont repFink (fun _ => b) n x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro x
    simp only [repCont]
    have h1 : repPay (s x) b ≤ repPay (repFink x) b := by
      rw [show repFink x = false from rfl]
      cases s x
      · rfl
      · linarith [repPay_gain b]
    linarith [ih (x ++ [(s x, b)]), ih (x ++ [(repFink x, b)]),
      show repCont repFink (fun _ => b) n (x ++ [(s x, b)]) =
        repCont repFink (fun _ => b) n (x ++ [(repFink x, b)]) from
        repCont_len (b := []) n _ _ _ (List.nil_prefix) (List.nil_prefix) rfl
          (by simp) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)]

/-- **Footnote 39** (Tirole, p. 259). With the always-cooperating crazy type, finking is a
"dominant" strategy for the sane type at each date: always finking is sequentially rational at
every history whatever the beliefs, so the sane players play `F` in each period (and, by
`claim_6_5_g`, only then). -/
theorem footnote_6_39 {T : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (x : RepHist) :
    repSeqOpt T μ repFink repAlwaysC repFink x := by
  intro s'
  have h1 := repCont_le_fink s' true (T + 1 - x.length) x
  have h2 := repCont_le_fink s' false (T + 1 - x.length) x
  have e1 : repCont repFink repFink (T + 1 - x.length) x =
      repCont repFink (fun _ => false) (T + 1 - x.length) x := rfl
  have e2 : repCont s' repFink (T + 1 - x.length) x =
      repCont s' (fun _ => false) (T + 1 - x.length) x := rfl
  have e3 : repCont s' repAlwaysC (T + 1 - x.length) x =
      repCont s' (fun _ => true) (T + 1 - x.length) x := rfl
  have e4 : repCont repFink repAlwaysC (T + 1 - x.length) x =
      repCont repFink (fun _ => true) (T + 1 - x.length) x := rfl
  rw [e1, e2, e3, e4]
  nlinarith

/-- Tit for tat (p. 260): cooperate at date `0`, then do what the rival did on the previous
move. -/
def repTFT : RepStrat := fun h => (h.getLast?.map fun p => p.2).getD true

/-- Tit for tat guarantees `−1` from a history whose last rival move was `C` (or the empty
history) and `0` from one whose last rival move was `F`, against any rival. -/
theorem repTFT_ge (o : RepStrat) :
    ∀ n (x : RepHist), (repTFT x = true → -1 ≤ repCont repTFT o n x) ∧
      (repTFT x = false → 0 ≤ repCont repTFT o n x) := by
  intro n
  induction n with
  | zero => intro x; simp [repCont]
  | succ n ih =>
    intro x
    have hnext : ∀ a b : Bool, repTFT (x ++ [(a, b)]) = b := fun a b => by simp [repTFT]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [repCont, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(true, false)])).2 (hnext _ _)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(true, true)])).1 (hnext _ _)
        simp only [repPay]; linarith
    · simp only [repCont, hx]
      cases hd : o (repSwap x)
      · have := (ih (x ++ [(false, false)])).2 (hnext _ _)
        simp only [repPay]; linarith
      · have := (ih (x ++ [(false, true)])).1 (hnext _ _)
        simp only [repPay]; linarith

/-- Two tit-for-tat players cooperate throughout. -/
theorem repTFT_self (n : ℕ) :
    ∀ x : RepHist, repTFT x = true → repTFT (repSwap x) = true →
      repCont repTFT repTFT n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x h1 h2
    simp only [repCont, h1, h2]
    rw [ih _ (by simp [repTFT]) (by simp [repTFT, repSwap])]
    simp only [repPay]
    push_cast
    ring

/-- **Claim** (Tirole, §6.5.2, p. 260), the guarantee part. If craziness means playing tit for
tat, then tit for tat guarantees a sane player `α·3(T + 1) + (1 − α)(−1)` from date `0`,
whatever the sane rival does. (That cooperation is then sustained in equilibrium, Kreps et al.
1982, is OPEN: unlike the grim crazy type, tit for tat forgives, so a fink at date `0` is not
punished forever and the bound `4` of `claim_6_5_d` fails.) -/
theorem claim_6_5_h_guarantee {α : ℝ} (hα1 : α ≤ 1) (o : RepStrat) (T : ℕ) :
    α * (3 * (T + 1 : ℕ)) + (1 - α) * (-1) ≤
      α * repCont repTFT repTFT (T + 1) [] + (1 - α) * repCont repTFT o (T + 1) [] := by
  rw [repTFT_self (T + 1) [] rfl rfl]
  have := (repTFT_ge o (T + 1) []).1 rfl
  nlinarith

theorem repTFT_swap_snoc (x : RepHist) (a b : Bool) : repTFT (repSwap (x ++ [(a, b)])) = a := by
  simp [repTFT, repSwap]

/-- **Best reply to tit for tat** (Tirole, §6.5.2, p. 260): against tit for tat, any strategy
earns at most `3n + 1` over `n` dates when tit for tat cooperates next, at most `3n` when it
finks next, and at most `3n` over `n + 1` dates when it finks next (the best is to cooperate
until the last date and fink then). -/
theorem repTFT_le (s : RepStrat) :
    ∀ n (x : RepHist), (repTFT (repSwap x) = true → repCont s repTFT n x ≤ 3 * n + 1) ∧
      (repTFT (repSwap x) = false → repCont s repTFT n x ≤ 3 * n) ∧
      (repTFT (repSwap x) = false → repCont s repTFT (n + 1) x ≤ 3 * n) := by
  intro n
  induction n with
  | zero =>
    intro x
    refine ⟨fun _ => by simp [repCont], fun _ => by simp [repCont], fun hx => ?_⟩
    simp only [repCont, hx]
    have := repPay_fink_nonpos (s x)
    push_cast; linarith
  | succ n ih =>
    have hC : ∀ x : RepHist, repTFT (repSwap x) = true →
        repCont s repTFT (n + 1) x ≤ 3 * ((n + 1 : ℕ) : ℝ) + 1 := by
      intro x hx
      simp only [repCont, hx]
      cases hsx : s x
      · have := (ih (x ++ [(false, true)])).2.1 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
      · have := (ih (x ++ [(true, true)])).1 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
    intro x
    refine ⟨hC x, fun hx => ?_, fun hx => ?_⟩
    · have := (ih x).2.2 hx
      push_cast; linarith
    · rw [repCont]
      simp only [hx]
      cases hsx : s x
      · have := (ih (x ++ [(false, false)])).2.2 (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast; linarith
      · have := hC (x ++ [(true, false)]) (repTFT_swap_snoc _ _ _)
        simp only [repPay]; push_cast at this ⊢; linarith

/-- **Claim** (Tirole, §6.5.2, p. 260), the crazy-type half of the comparison. Against a crazy
(tit-for-tat) rival who cooperates next, a sane player who finks first with `n + 2` dates left
earns at most `3(n + 2) − 2`, at least `2` less than tit for tat itself (`3(n + 2)` from a
history of full cooperation, `repTFT_self`). -/
theorem claim_6_5_h_crazy {s : RepStrat} {x : RepHist} (hx : repTFT (repSwap x) = true)
    (hsx : s x = false) (n : ℕ) :
    repCont s repTFT (n + 2) x ≤ 3 * ((n + 2 : ℕ) : ℝ) - 2 := by
  rw [repCont]
  simp only [hx, hsx]
  have := (repTFT_le s n (x ++ [(false, true)])).2.2 (repTFT_swap_snoc _ _ _)
  simp only [repPay]; push_cast; linarith

/-- Finking at date `0` and cooperating afterwards. -/
def repFinkFirst : RepStrat := fun h => !h.isEmpty

/-- Cooperating against tit for tat from a nonempty history whose last own move was `C`. -/
theorem repFinkFirst_cont (n : ℕ) :
    ∀ x : RepHist, x ≠ [] → repTFT (repSwap x) = true →
      repCont repFinkFirst repTFT n x = 3 * n := by
  induction n with
  | zero => intro _ _ _; simp [repCont]
  | succ n ih =>
    intro x hne hx
    have hs : repFinkFirst x = true := by simp [repFinkFirst, hne]
    simp only [repCont, hs, hx]
    rw [ih _ (by simp) (repTFT_swap_snoc _ _ _)]
    simp only [repPay]; push_cast; ring

/-- **Claim** (Tirole, §6.5.2, p. 260): the argument of §6.5.1 does not carry over to tit-for-tat
craziness. There a first fink yields at most `4` (`claim_6_5_d`) because the crazy type punishes
forever; tit for tat forgives, so finking at date `0` and cooperating afterwards earns `3(n + 1)`
over `n + 2` dates against it (more than `4` once `n ≥ 1`), only `3` less than cooperating. -/
theorem claim_6_5_h_forgives (n : ℕ) :
    repCont repFinkFirst repTFT (n + 2) [] = 3 * ((n + 1 : ℕ) : ℝ) ∧
    repCont repTFT repTFT (n + 2) [] = 3 * ((n + 2 : ℕ) : ℝ) := by
  refine ⟨?_, repTFT_self (n + 2) [] rfl rfl⟩
  have h0 : repFinkFirst [] = false := rfl
  have ht0 : repTFT (repSwap []) = true := rfl
  rw [repCont, repCont]
  simp only [h0, ht0, List.nil_append]
  have h1 : repFinkFirst [(false, true)] = true := rfl
  have ht1 : repTFT (repSwap [(false, true)]) = false := rfl
  simp only [h1, ht1]
  rw [repFinkFirst_cont n _ (by simp) (repTFT_swap_snoc _ _ _)]
  simp only [repPay]; push_cast; ring

end TIO.DynamicPriceCompetition
