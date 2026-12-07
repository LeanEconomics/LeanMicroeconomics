/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.SPEImplementation

/-!
# Virtual SPE implementation (Abreu-Matsushima, Glazer-Perry)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.5, Proposition 193.1 and its
proof (pp. 193-195), and the Notes (pp. 195-196).

Setting (192.1): outcomes are pairs `(L, m)` of a finitely supported lottery over `C*` and
fines; the profile `u ∈ Uᴺ` of payoff functions induces the preferences `E_L uᵢ − mᵢ`
(`lfProfile`, module `SPEImplementation`).

* **The game form** (pp. 193-194; `VSPEData`, `VSPEData.form`, `VSPEData.gameForm`). Players are
  enumerated by `e : N ≃ Fin n`. There are `K + 1` stages of `n` substages: in substage `e j` of
  each of the first `K` stages player `j` announces a profile in `Uᴺ`, in stage `K + 1` a payoff
  function in `U` (actions `VAct N X = (N → X → ℝ) ⊕ (X → ℝ)`; a history is a list of at most
  `n (K + 1)` admissible actions). Outcome of a terminal history (`lottery`, `fine`): each of the
  first `K` stages contributes, with probability `(1 − ε)/K`, `f(p)` if all players but possibly
  one announce `p` and `c*` otherwise (`stageCons`); each substage `j` of stage `K + 1`
  contributes, with probability `ε/n`, the average over `W` of `L*(wⱼ, v, v')` (`vspePiece`);
  the last liar pays `δ` (`LastLiar`) and the odd player out of each stage pays `δ/K`
  (`OddOut`).
* **The constants** `B` (`vspeB`, `claim_10_5_e`), `D` (`vspeD`, the maximum over the finite set
  `range(f) ∪ {c*}` of possible stage consequences, §5 E7(c)), `δ` and `K` (`claim_10_5_g`),
  collected in `VSPEData.Calibrated`; `exists_calibrated` builds them. `claim_10_5_f`: with
  `|N| ≥ 3` the consensus profile and the odd player out are unique; with two players not.
* **The equilibrium analysis.** `pay_stageK1`: in stage `K + 1` announcing one's true payoff
  function gains at least `εB/n − δ > 0` whatever the other announcements (dominance). The "last
  liar" argument is made a backward induction over all histories (§5 E7(e)): `pay_firstK`, if
  all later moves are truthful, announcing the true profile is strictly better than any other
  profile (either the player avoids the odd-player-out fine without changing the lottery, or he
  avoids the last-liar fine `δ` at a cost of at most `(1 − ε)D/K + δ/K < δ`; the book's case
  split, applied at every history). Hence (`truth_better`, OR5's one-deviation property) the
  truthful profile is a subgame perfect equilibrium (`truthProfile_isSubgamePerfect`), every
  subgame perfect equilibrium is truthful after every history (`spe_truthful`,
  `claim_10_5_h`, `claim_10_5_i`), so it is unique (`eq_truthProfile`) and its outcome gives
  `f(u)` probability at least `1 − ε` (`truthProfile_prob`, `claim_10_5_j`); `claim_10_5_k`
  states the two ideas.
* **Proposition 193.1** (`proposition_193_1`), under the corrected hypotheses: `U` finite, no
  member constant on `C*`, no two distinct members positive affine transformations of each
  other, `C*` nonempty. A concrete instance: `proposition_193_1_instance`. As printed the
  proposition is false (`proposition_193_1_printed_false`: `U = {v, v + 1}`).
* **The sharp version** (beyond the book). `VSPEData` carries the stage-`K + 1` menu (a lottery
  `piece w` and a fine `sfine w` for the announcement `w`; the book's is `vspePiece`, no fine).
  With consequences with fines `O*(w, v, v')` instead of lotteries `L*(w, v, v')`
  (`vspe_exists_fineSep`) the proposition holds when no two distinct members of `U` differ by a
  constant (`proposition_193_1_sharp`); this cannot be weakened
  (`proposition_193_1_sharp_converse`), whence the characterisation `proposition_193_1_iff`.
* **Notes** (pp. 195-196): attributions only (listed as verbal in the source map).

Departures (docs/corrections.md): the affine-transformation hypothesis; `D` over
`range(f) ∪ {c*}`; the tie-break of `L*`; ties broken in `stageCons` by the uniqueness of the
consensus profile; the backward induction replacing the "last player not to announce the
truth" argument; existence of the equilibrium shown by verifying the truthful profile; the
construction uses `ε₀ = min(ε, 1/2)`.
-/

namespace OR.Implementation

universe u v

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

/-! ### List lemmas -/

/-- Changing the entry at position `|g|` of `g ++ x :: r` does not change the other entries. -/
theorem vspe_getD_mid {α : Type*} (g r : List α) (x y d : α) {t : ℕ} (ht : t ≠ g.length) :
    (g ++ x :: r).getD t d = (g ++ y :: r).getD t d := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne ht with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h.le, List.getElem?_append_right h.le]
    obtain ⟨m, hm⟩ : ∃ m, t - g.length = m + 1 := ⟨t - g.length - 1, by omega⟩
    rw [hm]
    simp

/-- The entry at position `|g|` of `g ++ x :: r` is `x`. -/
theorem vspe_getD_mid_self {α : Type*} (g r : List α) (x d : α) :
    (g ++ x :: r).getD g.length d = x := by
  simp

/-! ### The game form of the proof of Proposition 193.1 -/

/-- The actions of the game form: a preference profile `(uⱼ)ⱼ ∈ Uᴺ` (first `K` stages) or a
payoff function in `U` (stage `K + 1`). -/
abbrev VAct (N : Type u) (X : Type v) : Type (max u v) := (N → X → ℝ) ⊕ (X → ℝ)

/-- The data of the construction in the proof of Proposition 193.1 (O&R, pp. 193-194): the
enumeration `N ≅ {1, …, n}` of the players, the number `K` of profile-announcement stages, the
probability `ε`, the fine `δ`, the finite set `U`, the choice function `f`, the fixed
consequence `c*` and the menu of stage `K + 1`: a player announcing `w` there receives, with
probability `ε/n`, the lottery `piece w` and pays the fine `sfine w`. In the book's construction
`piece w` is the average over `W` of `L*(w, v, v')` (`vspePiece`) and `sfine = 0`
(`exists_calibrated`); `proposition_193_1_sharp` uses a menu of consequences with fines. -/
structure VSPEData (N : Type u) (X : Type v) where
  /-- The number `n = |N|` of players. -/
  n : ℕ
  /-- The enumeration of the players: player `j` moves in substage `e j` of each stage. -/
  e : N ≃ Fin n
  /-- `n > 0`. -/
  npos : 0 < n
  /-- The number `K` of stages of profile announcements. -/
  K : ℕ
  /-- `K > 0`. -/
  Kpos : 0 < K
  /-- The probability `ε` given to the payoff-announcement stage. -/
  ε : ℝ
  /-- `0 ≤ ε`. -/
  ε0 : 0 ≤ ε
  /-- `ε ≤ 1`. -/
  ε1 : ε ≤ 1
  /-- The fine `δ`. -/
  δ : ℝ
  /-- The finite set `U` of payoff functions. -/
  U : Finset (X → ℝ)
  /-- The choice function `f : Uᴺ → C*`. -/
  f : (N → X → ℝ) → X
  /-- The fixed consequence `c*`. -/
  cstar : X
  /-- The lottery of a player announcing `w` in stage `K + 1`. -/
  piece : (X → ℝ) → Lottery X
  /-- The fine of a player announcing `w` in stage `K + 1` (paid with weight `ε/n`). -/
  sfine : (X → ℝ) → ℝ

variable {N : Type u} {X : Type v}

/-- `W`, the set of ordered pairs of distinct members of `U` (O&R, p. 193); `M = |W|`. -/
noncomputable def vspeW (U : Finset (X → ℝ)) : Finset ((X → ℝ) × (X → ℝ)) := by
  classical exact U.offDiag

/-- Membership in `W`. -/
theorem mem_vspeW {U : Finset (X → ℝ)} {x : (X → ℝ) × (X → ℝ)} :
    x ∈ vspeW U ↔ x.1 ∈ U ∧ x.2 ∈ U ∧ x.1 ≠ x.2 := by
  classical
  simp only [vspeW]
  convert Finset.mem_offDiag using 2

/-- The lottery attributed to a player who announces `w` in stage `K + 1`: the average over
`(v, v') ∈ W` of `L*(w, v, v')` (each pair gets probability `1/M` of the player's share); if
`W = ∅` (at most one payoff function) it is `[c*]`. -/
noncomputable def vspePiece (U : Finset (X → ℝ))
    (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (cstar : X) (w : X → ℝ) : Lottery X :=
  if hW : (vspeW U).Nonempty then
    Lottery.mix (vspeW U) (fun _ => 1 / ((vspeW U).card : ℝ)) (fun x => Lstar sep w x.1 x.2)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW.card_pos.ne'])
  else Lottery.pure cstar

/-- The expected payoff of `vspePiece` when `W ≠ ∅`. -/
theorem expect_vspePiece {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    {cstar : X} (hW : (vspeW U).Nonempty) (w u : X → ℝ) :
    (vspePiece U sep cstar w).expect u =
      (1 / ((vspeW U).card : ℝ)) * ∑ x ∈ vspeW U, (Lstar sep w x.1 x.2).expect u := by
  simp only [vspePiece, hW, ↓reduceDIte, Lottery.expect_mix, Finset.mul_sum]

namespace VSPEData

variable (D : VSPEData N X)

/-- The total number `n (K + 1)` of moves. -/
def T : ℕ := D.n * (D.K + 1)

/-- The action `a` is admissible at position `t` (`t = 0, 1, …`): a profile in `Uᴺ` in the first
`nK` positions, a payoff function in `U` in the last `n`. -/
def Valid (t : ℕ) : VAct N X → Prop :=
  Sum.elim (fun p => t < D.n * D.K ∧ ∀ i, p i ∈ D.U) (fun w => D.n * D.K ≤ t ∧ w ∈ D.U)

/-- The game form `⟨N, H, P⟩` of the proof of Proposition 193.1 (O&R, p. 193): `K + 1` stages
of `n` substages; in substage `j` of each stage player `e⁻¹ j` moves; a history is a list of at
most `n (K + 1)` admissible actions. -/
def form : ExtensiveGameForm N (VAct N X) where
  H := {h | h.length ≤ D.T ∧ ∀ t (ht : t < h.length), D.Valid t h[t]}
  nil_mem := ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  mem_of_append_mem h h' hh := by
    obtain ⟨h1, h2⟩ := hh
    refine ⟨le_trans (by simp) h1, fun t ht => ?_⟩
    have := h2 t (by simp; omega)
    rwa [List.getElem_append_left ht] at this
  player h := D.e.symm ⟨h.length % D.n, Nat.mod_lt _ D.npos⟩

theorem mem_H {h : List (VAct N X)} :
    h ∈ D.form.H ↔ h.length ≤ D.T ∧ ∀ t (ht : t < h.length), D.Valid t h[t] := Iff.rfl

theorem player_eq (h : List (VAct N X)) :
    D.form.player h = D.e.symm ⟨h.length % D.n, Nat.mod_lt _ D.npos⟩ := rfl

/-- `e (P(h)) = |h| mod n`. -/
theorem e_player (h : List (VAct N X)) : (D.e (D.form.player h) : ℕ) = h.length % D.n := by
  simp [player_eq]

/-- Extending a history by an admissible action. -/
theorem append_mem {h : List (VAct N X)} (hh : h ∈ D.form.H) (hl : h.length < D.T)
    {a : VAct N X} (ha : D.Valid h.length a) : h ++ [a] ∈ D.form.H := by
  refine ⟨by simp; omega, fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_or_ge t h.length with h1 | h1
  · rw [List.getElem_append_left h1]
    exact hh.2 t h1
  · have e : t = h.length := by omega
    subst e
    simpa using ha

/-- An action after which the history stays in `H` is admissible and the history was short. -/
theorem valid_of_append_mem {h : List (VAct N X)} {a : VAct N X} (ha : h ++ [a] ∈ D.form.H) :
    D.Valid h.length a ∧ h.length < D.T := by
  obtain ⟨h1, h2⟩ := ha
  simp only [List.length_append, List.length_singleton] at h1 h2
  refine ⟨?_, by omega⟩
  have := h2 h.length (by omega)
  simpa using this

/-- With `U ≠ ∅`, the nonterminal histories are those of length `< n (K + 1)`. -/
theorem isNonterminal_iff (hU : D.U.Nonempty) {h : List (VAct N X)} :
    D.form.IsNonterminal h ↔ h ∈ D.form.H ∧ h.length < D.T := by
  constructor
  · rintro ⟨hh, a, ha⟩
    exact ⟨hh, (D.valid_of_append_mem ha).2⟩
  · rintro ⟨hh, hl⟩
    obtain ⟨w, hw⟩ := hU
    by_cases hk : h.length < D.n * D.K
    · exact ⟨hh, Sum.inl fun _ => w, D.append_mem hh hl ⟨hk, fun _ => hw⟩⟩
    · exact ⟨hh, Sum.inr w, D.append_mem hh hl ⟨not_lt.mp hk, hw⟩⟩

/-- A nonterminal history is shorter than `n (K + 1)`. -/
theorem length_lt_of_isNonterminal {h : List (VAct N X)} (hh : D.form.IsNonterminal h) :
    h.length < D.T := by
  obtain ⟨-, a, ha⟩ := hh
  exact (D.valid_of_append_mem ha).2

/-! #### Decoding the announcements of a history -/

/-- The profile announced at position `t` (positions `0, …, nK − 1`). -/
def annP (h : List (VAct N X)) (t : ℕ) : N → X → ℝ :=
  Sum.elim id (fun _ _ _ => 0) (h.getD t (Sum.inr 0))

/-- The payoff function announced by player `j` in stage `K + 1` (position `nK + e j`). -/
def annW (h : List (VAct N X)) (j : N) : X → ℝ :=
  Sum.elim (fun _ _ => 0) id (h.getD (D.n * D.K + D.e j) (Sum.inr 0))

/-- The announcements of stage `k` (`k = 0, …, K − 1`): player `j`'s at position `nk + e j`. -/
def stageProf (h : List (VAct N X)) (k : ℕ) (j : N) : N → X → ℝ :=
  annP h (D.n * k + D.e j)

end VSPEData

/-- All players except possibly `i₀` announce `p`. -/
def NearCons {N : Type u} {Y : Type v} (a : N → Y) (p : Y) : Prop := ∃ i₀, ∀ j, j ≠ i₀ → a j = p

/-- Player `i` is the odd player out: all the other players announce the same `p`, and `i`
announces something else. -/
def OddOut {N : Type u} {Y : Type v} (a : N → Y) (i : N) : Prop :=
  ∃ p, (∀ j, j ≠ i → a j = p) ∧ a i ≠ p

/-- **Claim** (O&R, §10.5, p. 194), the role of `|N| ≥ 3`. With at least three players a
"consensus up to one player" is unique and so is the odd player out; with two players both
fail: if `1` and `2` announce `p ≠ q`, both `p` and `q` are consensus profiles and both
players are odd players out. -/
theorem claim_10_5_f :
    (∀ {N : Type u} {Y : Type v} [Fintype N], 3 ≤ Fintype.card N →
      ∀ (a : N → Y) (p q : Y), NearCons a p → NearCons a q → p = q) ∧
    (∀ {N : Type u} {Y : Type v} [Fintype N], 3 ≤ Fintype.card N →
      ∀ (a : N → Y) (i i' : N), OddOut a i → OddOut a i' → i = i') ∧
    ∃ (a : Fin 2 → Bool), NearCons a true ∧ NearCons a false ∧ OddOut a 0 ∧ OddOut a 1 := by
  refine ⟨fun {N Y} _ hN a p q ⟨i₀, hp⟩ ⟨i₁, hq⟩ => ?_, fun {N Y} _ hN a i i' ⟨p, hp, hpi⟩
    ⟨q, hq, hqi⟩ => ?_, ![true, false], ⟨1, ?_⟩, ⟨0, ?_⟩, ⟨false, ?_, by simp⟩,
    ⟨true, ?_, by simp⟩⟩
  · classical
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ ∧ j ≠ i₁ := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset N) ⊆ {i₀, i₁} := fun j _ => by
        by_cases h : j = i₀
        · simp [h]
        · simp [hc j h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans Finset.card_le_two
      omega
    rw [← hp j hj.1, hq j hj.2]
  · classical
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i ∧ j ≠ i' := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset N) ⊆ {i, i'} := fun j _ => by
        by_cases h : j = i
        · simp [h]
        · simp [hc j h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans Finset.card_le_two
      omega
    -- `a i = q` (as `i ≠ i'`) and `a j = p = q`, contradicting `a i ≠ p`
    have h1 : a i = q := hq i hne
    have h2 : p = q := by rw [← hp j hj.1, hq j hj.2]
    exact hpi (h1.trans h2.symm)
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj

/-- The consequences that can appear as stage consequences: `c*` and the values `f(p)`,
`p ∈ Uᴺ` (the finite set `range(f) ∪ {c*}` over which the book's `D` should be taken). -/
def vspeConsSet (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) : Set X :=
  {c | c = cstar ∨ ∃ p ∈ profileSet (N := N) U, c = f p}

namespace VSPEData

variable (D : VSPEData N X)

open Classical in
/-- The consequence contributed by stage `k` (O&R, p. 193): `f(p)` if all players except
possibly one announce the profile `p`, otherwise `c*`. -/
noncomputable def stageCons (h : List (VAct N X)) (k : ℕ) : X :=
  if hc : ∃ p, NearCons (D.stageProf h k) p then D.f hc.choose else D.cstar

/-- Player `i` is the last player in the first `K` stages to announce a profile different from
the profile of announcements of stage `K + 1` (O&R, p. 194). -/
def LastLiar (h : List (VAct N X)) (i : N) : Prop :=
  ∃ t, t < D.n * D.K ∧ t % D.n = D.e i ∧ annP h t ≠ D.annW h ∧
    ∀ t', t < t' → t' < D.n * D.K → annP h t' = D.annW h

open Classical in
/-- The fine of player `i` (O&R, p. 194): `δ` if he is the last liar, plus `δ/K` for every stage
of the first `K` in which he is the odd player out. -/
noncomputable def fine (h : List (VAct N X)) (i : N) : ℝ :=
  (if D.LastLiar h i then D.δ else 0) +
    ∑ k ∈ Finset.range D.K, (if OddOut (D.stageProf h k) i then D.δ / D.K else 0)

/-- The set of components of the outcome lottery: the `K` stages and the `n` substages of stage
`K + 1`. -/
def comps (N : Type u) [Fintype N] (K : ℕ) : Finset (ℕ ⊕ N) :=
  (Finset.range K).disjSum Finset.univ

/-- The probabilities of the components: `(1 − ε)/K` for each of the first `K` stages and `ε/n`
for each substage of stage `K + 1`. -/
noncomputable def compWeight : ℕ ⊕ N → ℝ :=
  Sum.elim (fun _ => (1 - D.ε) / D.K) (fun _ => D.ε / D.n)

/-- `|N| = n`. -/
theorem card_eq [Fintype N] : Fintype.card N = D.n := by
  rw [Fintype.card_congr D.e, Fintype.card_fin]

theorem compWeight_nonneg [Fintype N] : ∀ x ∈ comps N D.K, 0 ≤ D.compWeight x := by
  have := D.ε1
  have := D.ε0
  rintro (k | j) _
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact div_nonneg D.ε0 (Nat.cast_nonneg _)

theorem compWeight_sum [Fintype N] : ∑ x ∈ comps N D.K, D.compWeight x = 1 := by
  rw [comps, Finset.sum_disjSum]
  simp only [compWeight, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_range,
    Finset.card_univ, D.card_eq, nsmul_eq_mul]
  have hK : (D.K : ℝ) ≠ 0 := by exact_mod_cast D.Kpos.ne'
  have hn : (D.n : ℝ) ≠ 0 := by exact_mod_cast D.npos.ne'
  field_simp
  ring

/-- The lottery of a component. -/
noncomputable def compLottery (h : List (VAct N X)) : ℕ ⊕ N → Lottery X :=
  Sum.elim (fun k => Lottery.pure (D.stageCons h k))
    (fun j => D.piece (D.annW h j))

/-- The outcome lottery of the terminal history `h` (O&R, pp. 193-194). -/
noncomputable def lottery [Fintype N] (h : List (VAct N X)) : Lottery X :=
  Lottery.mix (comps N D.K) D.compWeight (D.compLottery h) D.compWeight_nonneg D.compWeight_sum

/-- The outcome function on (finite or infinite) sequences: `(lottery, fines)`, the fine of
`i` being `fine h i` plus `ε/n` times the stage-`K + 1` fine of his announcement; infinite
sequences do not occur. -/
noncomputable def outcomeFn [Fintype N] : ActionSeq (VAct N X) → LFOutcome N X :=
  Sum.elim (fun h => (D.lottery h, fun i => D.fine h i + D.ε / D.n * D.sfine (D.annW h i)))
    (fun _ => (Lottery.pure D.cstar, 0))

/-- The extensive game form with consequences in `C` (192.1) of the proof of Proposition
193.1. -/
noncomputable def gameForm [Fintype N] : ExtGameForm N (VAct N X) (LFOutcome N X) :=
  ⟨D.form, fun z => D.outcomeFn z.1⟩

/-- Player `i`'s payoff `E_L uᵢ − mᵢ` at the terminal history `h`. -/
noncomputable def pay [Fintype N] (u : N → X → ℝ) (i : N) (h : List (VAct N X)) : ℝ :=
  lfPay (u i) i (D.outcomeFn (Sum.inl h))

/-- The payoff, component by component. -/
theorem pay_eq [Fintype N] (u : N → X → ℝ) (i : N) (h : List (VAct N X)) :
    D.pay u i h = (1 - D.ε) / D.K * ∑ k ∈ Finset.range D.K, u i (D.stageCons h k) +
      D.ε / D.n * ∑ j, (D.piece (D.annW h j)).expect (u i) -
        D.ε / D.n * D.sfine (D.annW h i) - D.fine h i := by
  simp only [pay, lfPay, outcomeFn, Sum.elim_inl, lottery, Lottery.expect_mix, comps,
    Finset.sum_disjSum, compWeight, compLottery, Sum.elim_inr, Lottery.expect_pure,
    Finset.mul_sum]
  ring

end VSPEData

/-! #### Truthful play and its completions -/

namespace VSPEData

variable (D : VSPEData N X)

/-- The truthful action at position `t` under the true profile `u`: announce `u` in the first
`nK` positions, announce one's own payoff function `uⱼ` in stage `K + 1`. -/
def truthAct (u : N → X → ℝ) (t : ℕ) : VAct N X :=
  if t < D.n * D.K then Sum.inl u else Sum.inr (u (D.e.symm ⟨t % D.n, Nat.mod_lt _ D.npos⟩))

/-- Truthful actions are admissible. -/
theorem valid_truthAct {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (t : ℕ) : D.Valid t (D.truthAct u t) := by
  unfold truthAct
  split_ifs with h
  · exact ⟨h, hu⟩
  · exact ⟨not_lt.mp h, hu _⟩

/-- The truthful actions at positions `s, s + 1, …, n (K + 1) − 1`. -/
def tailFrom (u : N → X → ℝ) (s : ℕ) : List (VAct N X) :=
  (List.range' s (D.T - s)).map (D.truthAct u)

/-- The terminal history in which the history `h` is followed by truthful play. -/
def comp (u : N → X → ℝ) (h : List (VAct N X)) : List (VAct N X) := h ++ D.tailFrom u h.length

theorem length_comp (u : N → X → ℝ) {h : List (VAct N X)} (hh : h.length ≤ D.T) :
    (D.comp u h).length = D.T := by
  simp only [comp, tailFrom, List.length_append, List.length_map, List.length_range']
  omega

theorem getD_comp_ge (u : N → X → ℝ) {h : List (VAct N X)} {t : ℕ} (d : VAct N X)
    (h1 : h.length ≤ t) (h2 : t < D.T) : (D.comp u h).getD t d = D.truthAct u t := by
  rw [List.getD_eq_getElem?_getD, comp, List.getElem?_append_right h1, tailFrom,
    List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Nat.one_mul, Option.map_some, Option.getD_some]
  congr 1
  omega

theorem getD_comp_lt (u : N → X → ℝ) {h : List (VAct N X)} {t : ℕ} (d : VAct N X)
    (h1 : t < h.length) : (D.comp u h).getD t d = h.getD t d := by
  simp only [List.getD_eq_getElem?_getD, comp, List.getElem?_append_left h1]

theorem comp_append (u : N → X → ℝ) (g : List (VAct N X)) (x : VAct N X) :
    D.comp u (g ++ [x]) = g ++ x :: D.tailFrom u (g.length + 1) := by
  simp [comp]

theorem comp_eq_cons (u : N → X → ℝ) {g : List (VAct N X)} (hg : g.length < D.T) :
    D.comp u g = g ++ D.truthAct u g.length :: D.tailFrom u (g.length + 1) := by
  simp only [comp, tailFrom]
  obtain ⟨m, hm⟩ : ∃ m, D.T - g.length = m + 1 := ⟨D.T - g.length - 1, by omega⟩
  have hm' : D.T - (g.length + 1) = m := by omega
  rw [hm, hm', List.range'_succ, List.map_cons]

/-- Membership in `H` through `getD`. -/
theorem mem_H_iff_getD {h : List (VAct N X)} :
    h ∈ D.form.H ↔ h.length ≤ D.T ∧ ∀ t, t < h.length → D.Valid t (h.getD t (Sum.inr 0)) := by
  rw [mem_H]
  refine and_congr Iff.rfl (forall_congr' fun t => ⟨fun h1 ht => ?_, fun h1 ht => ?_⟩)
  · rw [List.getD_eq_getElem _ _ ht]; exact h1 ht
  · have := h1 ht; rwa [List.getD_eq_getElem _ _ ht] at this

/-- A history followed by truthful play is a terminal history. -/
theorem comp_mem {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    {h : List (VAct N X)} (hh : h ∈ D.form.H) : D.comp u h ∈ D.form.H := by
  rw [mem_H_iff_getD] at hh ⊢
  refine ⟨(D.length_comp u hh.1).le, fun t ht => ?_⟩
  rw [D.length_comp u hh.1] at ht
  rcases Nat.lt_or_ge t h.length with h1 | h1
  · rw [D.getD_comp_lt u _ h1]; exact hh.2 t h1
  · rw [D.getD_comp_ge u _ h1 ht]; exact D.valid_truthAct hu t

theorem comp_isFiniteTerminal {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {h : List (VAct N X)}
    (hh : h ∈ D.form.H) : D.form.IsFiniteTerminal (D.comp u h) := by
  refine ⟨D.comp_mem hu hh, fun a ha => ?_⟩
  have := (D.valid_of_append_mem ha).2
  rw [D.length_comp u hh.1] at this
  exact lt_irrefl _ this

/-- An announced profile at an admissible position of a history in `H` lies in `Uᴺ`. -/
theorem annP_mem {c : List (VAct N X)} (hc : c ∈ D.form.H) {t : ℕ} (ht : t < c.length)
    (htK : t < D.n * D.K) : annP c t ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by
  rw [mem_H_iff_getD] at hc
  have hv := hc.2 t ht
  unfold annP
  revert hv
  rcases c.getD t (Sum.inr 0) with p | w
  · exact fun hv => hv.2
  · exact fun hv => absurd hv.1 (not_le.mpr htK)

/-! #### Stage consequences and the odd player out -/

/-- With `|N| ≥ 3`, a stage in which all players but possibly one announce `p` contributes
`f(p)`. -/
theorem stageCons_eq [Fintype N] (hN : 3 ≤ Fintype.card N) {h : List (VAct N X)} {k : ℕ}
    {p : N → X → ℝ} (hp : NearCons (D.stageProf h k) p) : D.stageCons h k = D.f p := by
  have hex : ∃ q, NearCons (D.stageProf h k) q := ⟨p, hp⟩
  simp only [stageCons, hex, ↓reduceDIte]
  rw [claim_10_5_f.1 hN _ _ _ hex.choose_spec hp]

/-- A stage consequence is `c*` or `f(p)` for some `p ∈ Uᴺ`. -/
theorem stageCons_mem [Fintype N] (hN : 3 ≤ Fintype.card N) {h : List (VAct N X)} {k : ℕ}
    (hval : ∀ j, D.stageProf h k j ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    D.stageCons h k ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar := by
  by_cases hex : ∃ q, NearCons (D.stageProf h k) q
  · obtain ⟨q, i₀, hq⟩ := hex
    rw [D.stageCons_eq hN ⟨i₀, hq⟩]
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
    exact Or.inr ⟨q, by rw [← hq j hj]; exact hval j, rfl⟩
  · simp only [stageCons, hex, ↓reduceDIte]
    exact Or.inl rfl

/-- `NearCons` for a unanimous announcement vector. -/
theorem nearCons_of_forall_ne {Y : Type*} [Nonempty N] {a : N → Y} {p : Y} (i : N)
    (h : ∀ j, j ≠ i → a j = p) : NearCons a p := ⟨i, h⟩

/-- Two positions in the first `K` stages coincide iff stage and player coincide. -/
theorem pos_eq_iff {k k' : ℕ} {j j' : N} :
    D.n * k + D.e j = D.n * k' + D.e j' ↔ k = k' ∧ j = j' := by
  constructor
  · intro h
    have hj := (D.e j).2
    have hj' := (D.e j').2
    have h1 : (D.n * k + D.e j) / D.n = k := by
      rw [Nat.mul_add_div D.npos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have h2 : (D.n * k' + D.e j') / D.n = k' := by
      rw [Nat.mul_add_div D.npos, Nat.div_eq_of_lt hj', Nat.add_zero]
    have hk : k = k' := by rw [← h1, ← h2, h]
    subst hk
    exact ⟨rfl, D.e.injective (Fin.ext (by omega))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The position `nK + e j` of player `j` in stage `K + 1` decodes to player `j`. -/
theorem symm_mod_last (j : N) :
    D.e.symm ⟨(D.n * D.K + D.e j) % D.n, Nat.mod_lt _ D.npos⟩ = j := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (D.e j).2]

/-- The position `|h|` decodes, as `nk + e i`, to the mover `i = P(h)`. -/
theorem length_eq_pos (h : List (VAct N X)) :
    h.length = D.n * (h.length / D.n) + D.e (D.form.player h) := by
  rw [D.e_player]
  exact (Nat.div_add_mod _ _).symm

/-! #### The induced games and play -/

/-- The extensive game `⟨Γ, u⟩` induced by the profile `u` of payoff functions. -/
noncomputable def game [Fintype N] (u : N → X → ℝ) : ExtensiveGame N (VAct N X) :=
  inducedExtGame D.gameForm (lfProfile u) (isPrefProfile_lfProfile u)

theorem game_form [Fintype N] (u : N → X → ℝ) : (D.game u).form = D.form := rfl

theorem game_pref [Fintype N] (u : N → X → ℝ) (i : N) (z z' : D.form.Terminal) :
    (D.game u).pref i z z' ↔ lfPay (u i) i (D.outcomeFn z'.1) ≤ lfPay (u i) i (D.outcomeFn z.1) :=
  Iff.rfl

/-- If from the history `h` on every mover acts truthfully, the terminal history reached from `h`
is `h` followed by truthful play. -/
theorem outcomeFrom_eq_comp {u : N → X → ℝ} (hU : D.U.Nonempty)
    (s : Profile D.form.Strategy) :
    ∀ d h (hh : h ∈ D.form.H), D.T - h.length ≤ d →
      (∀ g (hg : D.form.IsNonterminal g), h.length ≤ g.length →
        D.form.act s g hg = D.truthAct u g.length) →
      (D.form.outcomeFrom s h hh).1 = Sum.inl (D.comp u h) := by
  have hfin : ∀ h (hh : h ∈ D.form.H), ¬D.form.IsNonterminal h →
      (D.form.outcomeFrom s h hh).1 = Sum.inl (D.comp u h) := by
    intro h hh hn
    rw [D.form.outcomeFrom_of_not_isNonterminal s hh hn]
    have hl : ¬h.length < D.T := fun hl => hn ((D.isNonterminal_iff hU).2 ⟨hh, hl⟩)
    have : D.T - h.length = 0 := by omega
    simp [comp, tailFrom, this]
  intro d
  induction d with
  | zero =>
    intro h hh hd _
    exact hfin h hh fun hnt => by have := D.length_lt_of_isNonterminal hnt; omega
  | succ d ih =>
    intro h hh hd hact
    by_cases hnt : D.form.IsNonterminal h
    · rw [D.form.outcomeFrom_eq_append_act s hnt]
      have ha := hact h hnt le_rfl
      have hmem : h ++ [D.truthAct u h.length] ∈ D.form.H := by
        rw [← ha]; exact D.form.act_mem s h hnt
      rw [D.form.outcomeFrom_congr s (by rw [ha]) (D.form.act_mem s h hnt) hmem,
        ih _ hmem (by simp; omega) (fun g hg hl => hact g hg (by simp at hl; omega)),
        D.comp_append, D.comp_eq_cons u (D.length_lt_of_isNonterminal hnt)]
    · exact hfin h hh hnt

end VSPEData

/-! #### Comparing two terminal histories that differ in one announcement -/

/-- Two sums over `s` that differ at most at the index `k`. -/
theorem vspe_sum_eq_add_single {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {k : ι} (hk : k ∈ s)
    (h : ∀ k' ∈ s, k' ≠ k → f k' = g k') :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x + (f k - g k) := by
  have : ∑ x ∈ s, (f x - g x) = f k - g k :=
    Finset.sum_eq_single k (fun b hb hbk => by rw [h b hb hbk, sub_self])
      (fun hks => absurd hk hks)
  rw [← this, Finset.sum_sub_distrib]
  ring

namespace VSPEData

variable (D : VSPEData N X)

theorem annP_mid_ne (g r : List (VAct N X)) (x y : VAct N X) {t : ℕ} (ht : t ≠ g.length) :
    annP (g ++ x :: r) t = annP (g ++ y :: r) t := by
  unfold annP
  rw [vspe_getD_mid g r x y _ ht]

theorem annP_mid_self (g r : List (VAct N X)) (p : N → X → ℝ) :
    annP (g ++ Sum.inl p :: r) g.length = p := by
  simp [annP]

theorem annW_mid_ne (g r : List (VAct N X)) (x y : VAct N X) {j : N}
    (hj : D.n * D.K + D.e j ≠ g.length) : D.annW (g ++ x :: r) j = D.annW (g ++ y :: r) j := by
  unfold annW
  rw [vspe_getD_mid g r x y _ hj]

theorem annW_mid_self (g r : List (VAct N X)) (w : X → ℝ) {j : N}
    (hj : D.n * D.K + D.e j = g.length) : D.annW (g ++ Sum.inr w :: r) j = w := by
  unfold annW
  rw [hj]
  simp

theorem stageCons_congr {c c' : List (VAct N X)} {k : ℕ} (h : D.stageProf c k = D.stageProf c' k) :
    D.stageCons c k = D.stageCons c' k := by
  unfold stageCons
  rw [h]

/-- A position `nk + e j` of the first `K` stages lies before `nK`. -/
theorem pos_lt {k : ℕ} (hk : k < D.K) (j : N) : D.n * k + D.e j < D.n * D.K := by
  have h1 := (D.e j).2
  have h2 := Nat.mul_le_mul_left D.n (show k + 1 ≤ D.K from hk)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

open Classical in
/-- **The payoff-announcement stage** (O&R, p. 194). Whatever the other announcements, player
`i` loses at least `ε/n` times his gain `uᵢ(piece(w)) − uᵢ(piece(v))` minus `δ` by announcing
`v` instead of `w` in stage `K + 1`: only his own lotteries `L*(·, v, v')` change, and at most
the fine `δ` of the last liar. -/
theorem pay_stageK1 [Fintype N] (u : N → X → ℝ) (i : N) (g r : List (VAct N X))
    (hg : g.length = D.n * D.K + D.e i) (hδ : 0 ≤ D.δ) (v w : X → ℝ) :
    D.ε / D.n * ((D.piece w).expect (u i) - D.sfine w -
        ((D.piece v).expect (u i) - D.sfine v)) - D.δ ≤
      D.pay u i (g ++ Sum.inr w :: r) - D.pay u i (g ++ Sum.inr v :: r) := by
  have hsp : ∀ k ∈ Finset.range D.K, D.stageProf (g ++ Sum.inr w :: r) k =
      D.stageProf (g ++ Sum.inr v :: r) k := by
    intro k hk
    funext j
    have := D.pos_lt (Finset.mem_range.mp hk) j
    exact annP_mid_ne g r _ _ (by omega)
  have hcons : ∑ k ∈ Finset.range D.K, u i (D.stageCons (g ++ Sum.inr w :: r) k) =
      ∑ k ∈ Finset.range D.K, u i (D.stageCons (g ++ Sum.inr v :: r) k) :=
    Finset.sum_congr rfl fun k hk => by rw [D.stageCons_congr (hsp k hk)]
  have hodd : ∑ k ∈ Finset.range D.K,
      (if OddOut (D.stageProf (g ++ Sum.inr w :: r) k) i then D.δ / D.K else 0) =
      ∑ k ∈ Finset.range D.K,
      (if OddOut (D.stageProf (g ++ Sum.inr v :: r) k) i then D.δ / D.K else 0) :=
    Finset.sum_congr rfl fun k hk => by rw [hsp k hk]
  have hpiece := vspe_sum_eq_add_single Finset.univ
    (fun j => (D.piece (D.annW (g ++ Sum.inr w :: r) j)).expect (u i))
    (fun j => (D.piece (D.annW (g ++ Sum.inr v :: r) j)).expect (u i))
    (Finset.mem_univ i) (fun j _ hj => by
      have : (D.e j : ℕ) ≠ D.e i := fun e => hj (D.e.injective (Fin.ext e))
      rw [D.annW_mid_ne g r _ _ (by omega)])
  simp only [D.annW_mid_self g r _ hg.symm] at hpiece
  rw [D.pay_eq, D.pay_eq, hcons, hpiece, D.annW_mid_self g r w hg.symm,
    D.annW_mid_self g r v hg.symm]
  unfold fine
  rw [hodd]
  rw [mul_add]
  split_ifs <;> linarith

open Classical in
/-- **The profile-announcement stages** (O&R, pp. 194-195; the "last liar" argument made local,
§5 E7(e)). Let `g` be a history in the first `K` stages, `i = P(g)` the mover and suppose all
later moves are truthful. Announcing the true profile `u` instead of any other `p ∈ Uᴺ` is
strictly better for `i`: if all other players of the stage announce `u` he avoids the
odd-player-out fine `δ/K` (and the last-liar fine does not increase); otherwise he avoids the
fine `δ` of the last liar, at a cost of at most `(1 − ε)D/K + δ/K < δ`. -/
theorem pay_firstK [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {g : List (VAct N X)}
    (hg : g ∈ D.form.H) (hgK : g.length < D.n * D.K) {p : N → X → ℝ}
    (hp : p ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (hpu : p ≠ u) (hδ : 0 < D.δ) {Dm : ℝ}
    (hDm : ∀ w ∈ D.U, ∀ c ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar,
      ∀ c' ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar, w c - w c' ≤ Dm)
    (hK : (1 - D.ε) * Dm / D.K + D.δ / D.K < D.δ) :
    D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl p])) <
      D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl u])) := by
  set i := D.form.player g with hi
  set t := g.length with htdef
  set k := t / D.n with hkdef
  set r := D.tailFrom u (t + 1) with hr
  have hTK : D.n * D.K ≤ D.T := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hT : t < D.T := lt_of_lt_of_le hgK hTK
  have hm1 : g ++ [Sum.inl u] ∈ D.form.H := D.append_mem hg hT ⟨hgK, hu⟩
  have hm2 : g ++ [Sum.inl p] ∈ D.form.H := D.append_mem hg hT ⟨hgK, hp⟩
  have hc1H := D.comp_mem hu hm1
  have hc2H := D.comp_mem hu hm2
  have hl1 := D.length_comp u hm1.1
  have hl2 := D.length_comp u hm2.1
  have he1 : D.comp u (g ++ [Sum.inl u]) = g ++ Sum.inl u :: r := D.comp_append u g _
  have he2 : D.comp u (g ++ [Sum.inl p]) = g ++ Sum.inl p :: r := D.comp_append u g _
  have ht_eq : t = D.n * k + D.e i := D.length_eq_pos g
  have hkK : k < D.K := by
    rw [hkdef, Nat.div_lt_iff_lt_mul D.npos]
    rw [Nat.mul_comm]
    exact hgK
  have hei := (D.e i).2
  -- announcements after position `t` are truthful
  have hafter : ∀ x : N → X → ℝ, ∀ t', t < t' → t' < D.n * D.K →
      annP (D.comp u (g ++ [Sum.inl x])) t' = u := by
    intro x t' h1 h2
    unfold annP
    rw [D.getD_comp_ge u _ (by simp; omega) (by omega)]
    simp [truthAct, h2]
  have hW : ∀ x : N → X → ℝ, D.annW (D.comp u (g ++ [Sum.inl x])) = u := by
    intro x
    funext j
    have hj := (D.e j).2
    unfold annW
    rw [D.getD_comp_ge u _ (by simp; omega) (by unfold T; rw [Nat.mul_succ]; omega)]
    simp only [truthAct, show ¬(D.n * D.K + D.e j < D.n * D.K) by omega, ↓reduceIte,
      Sum.elim_inr, id, D.symm_mod_last]
  have hA1 := hafter u
  have hA2 := hafter p
  have hW1 := hW u
  have hW2 := hW p
  rw [he1] at hA1 hW1
  rw [he2] at hA2 hW2
  rw [he1] at hc1H hl1
  rw [he2] at hc2H hl2
  rw [he1, he2]
  have hP1t : annP (g ++ Sum.inl u :: r) t = u := annP_mid_self g r u
  have hP2t : annP (g ++ Sum.inl p :: r) t = p := annP_mid_self g r p
  -- stage profiles
  have hsp : ∀ k', k' ≠ k →
      D.stageProf (g ++ Sum.inl u :: r) k' = D.stageProf (g ++ Sum.inl p :: r) k' := by
    intro k' hk'
    funext j
    refine annP_mid_ne g r _ _ fun h => hk' ?_
    rw [← htdef, ht_eq] at h
    exact ((D.pos_eq_iff).1 h).1
  have hspj : ∀ j, j ≠ i →
      D.stageProf (g ++ Sum.inl u :: r) k j = D.stageProf (g ++ Sum.inl p :: r) k j := by
    intro j hj
    refine annP_mid_ne g r _ _ fun h => hj ?_
    rw [← htdef, ht_eq] at h
    exact ((D.pos_eq_iff).1 h).2
  have hsi1 : D.stageProf (g ++ Sum.inl u :: r) k i = u := by
    unfold stageProf; rw [← ht_eq]; exact hP1t
  have hsi2 : D.stageProf (g ++ Sum.inl p :: r) k i = p := by
    unfold stageProf; rw [← ht_eq]; exact hP2t
  have hval : ∀ c : List (VAct N X), c ∈ D.form.H → c.length = D.T → ∀ k' < D.K, ∀ j,
      D.stageProf c k' j ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by
    intro c hc hl k' hk' j
    have := D.pos_lt hk' j
    exact D.annP_mem hc (by omega) this
  -- the payoff sums
  have hkr : k ∈ Finset.range D.K := Finset.mem_range.mpr hkK
  have hcons := vspe_sum_eq_add_single (Finset.range D.K)
    (fun k' => u i (D.stageCons (g ++ Sum.inl u :: r) k'))
    (fun k' => u i (D.stageCons (g ++ Sum.inl p :: r) k')) hkr
    (fun k' _ hk' => by simp only [D.stageCons_congr (hsp k' hk')])
  have hodd := vspe_sum_eq_add_single (Finset.range D.K)
    (fun k' => if OddOut (D.stageProf (g ++ Sum.inl u :: r) k') i then D.δ / D.K else 0)
    (fun k' => if OddOut (D.stageProf (g ++ Sum.inl p :: r) k') i then D.δ / D.K else 0) hkr
    (fun k' _ hk' => by simp only [hsp k' hk'])
  have hLL2 : D.LastLiar (g ++ Sum.inl p :: r) i := by
    refine ⟨t, hgK, ?_, ?_, fun t' h1 h2 => ?_⟩
    · rw [D.e_player]
    · rw [hP2t, hW2]; exact hpu
    · rw [hA2 t' h1 h2, hW2]
  have hKpos : (0 : ℝ) < D.K := by exact_mod_cast D.Kpos
  have hδK : 0 < D.δ / D.K := div_pos hδ hKpos
  rw [D.pay_eq, D.pay_eq, hcons, hW1, hW2]
  unfold fine
  rw [hodd]
  simp only [hLL2, ↓reduceIte]
  by_cases hI : ∀ j, j ≠ i → D.stageProf (g ++ Sum.inl u :: r) k j = u
  · -- all the other players of stage `k` announce `u`
    have hc1 : D.stageCons (g ++ Sum.inl u :: r) k = D.f u := D.stageCons_eq hN ⟨i, hI⟩
    have hc2 : D.stageCons (g ++ Sum.inl p :: r) k = D.f u :=
      D.stageCons_eq hN ⟨i, fun j hj => by rw [← hspj j hj]; exact hI j hj⟩
    have ho2 : OddOut (D.stageProf (g ++ Sum.inl p :: r) k) i :=
      ⟨u, fun j hj => by rw [← hspj j hj]; exact hI j hj, by rw [hsi2]; exact hpu⟩
    have ho1 : ¬OddOut (D.stageProf (g ++ Sum.inl u :: r) k) i := by
      rintro ⟨q, hq, hqi⟩
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      rw [hsi1, ← hq j hj, hI j hj] at hqi
      exact hqi rfl
    simp only [hc1, hc2, ho1, ho2, ↓reduceIte, sub_self, add_zero]
    split_ifs <;> linarith
  · -- some other player of stage `k` lies: `i` is not the last liar
    push Not at hI
    obtain ⟨j, hj, hju⟩ := hI
    have hLL1 : ¬D.LastLiar (g ++ Sum.inl u :: r) i := by
      rintro ⟨s', h1, h2, h3, h4⟩
      rw [hW1] at h3 h4
      have hej := (D.e j).2
      have htj : D.n * k + D.e j ≠ t := by
        intro h
        rw [ht_eq] at h
        exact hj ((D.pos_eq_iff).1 h).2
      have htjK := D.pos_lt hkK j
      have htj_lt : D.n * k + D.e j < t := by
        rcases Nat.lt_or_ge t (D.n * k + D.e j) with h | h
        · exact absurd (hA1 _ h htjK) hju
        · omega
      have hs_ne : s' ≠ t := fun h => h3 (by rw [h]; exact hP1t)
      have hs_lt : s' < t := by
        rcases Nat.lt_or_ge t s' with h | h
        · exact absurd (hA1 s' h h1) h3
        · omega
      have hs_ge : D.n * k + D.e j ≤ s' := by
        by_contra h
        exact hju (h4 _ (by omega) htjK)
      have hs_eq : s' = D.n * (s' / D.n) + D.e i := by
        rw [← h2]; exact (Nat.div_add_mod _ _).symm
      have hq1 : D.n * (s' / D.n) < D.n * k := by omega
      have hq2 : D.n * k < D.n * (s' / D.n + 1) := by rw [Nat.mul_succ]; omega
      have := Nat.lt_of_mul_lt_mul_left hq1
      have := Nat.lt_of_mul_lt_mul_left hq2
      omega
    have hcm1 := D.stageCons_mem hN (hval _ hc1H hl1 k hkK)
    have hcm2 := D.stageCons_mem hN (hval _ hc2H hl2 k hkK)
    have hD := hDm (u i) (hu i) _ hcm2 _ hcm1
    have hε1 : 0 ≤ 1 - D.ε := by linarith [D.ε1]
    have hmul : (1 - D.ε) / D.K * (-Dm) ≤ (1 - D.ε) / D.K *
        (u i (D.stageCons (g ++ Sum.inl u :: r) k) - u i (D.stageCons (g ++ Sum.inl p :: r) k)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε1 hKpos.le)
    have hrw : (1 - D.ε) / D.K * (-Dm) = -((1 - D.ε) * Dm / D.K) := by ring
    simp only [hLL1, ↓reduceIte, zero_add]
    rw [mul_add]
    split_ifs <;> linarith

end VSPEData

/-! #### Calibration and subgame perfect equilibrium -/

namespace VSPEData

variable (D : VSPEData N X)

/-- The calibration of the construction (O&R, pp. 193-194): `|N| ≥ 3`; `δ > 0`; a lower bound
`B` on the gain from announcing one's true payoff function in stage `K + 1`, with
`εB/|N| > δ`; a bound `D` (named `Dm`) on the payoff differences between stage consequences,
with `(1 − ε)D/K + δ/K < δ`. -/
structure Calibrated [Fintype N] (B Dm : ℝ) : Prop where
  /-- At least three players. -/
  three_le : 3 ≤ Fintype.card N
  /-- `δ > 0`. -/
  δ_pos : 0 < D.δ
  /-- `εB/n > δ`. -/
  δ_lt : D.δ < D.ε * B / D.n
  /-- `B` bounds the gain from the truthful payoff announcement. -/
  gain : ∀ w ∈ D.U, ∀ w' ∈ D.U, w ≠ w' →
    B ≤ (D.piece w).expect w - D.sfine w - ((D.piece w').expect w - D.sfine w')
  /-- `Dm` bounds the differences of payoffs of stage consequences. -/
  bound : ∀ w ∈ D.U, ∀ c ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar,
    ∀ c' ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar, w c - w c' ≤ Dm
  /-- `(1 − ε)D/K + δ/K < δ`. -/
  K_large : (1 - D.ε) * Dm / D.K + D.δ / D.K < D.δ

/-- **Truth is strictly better at every history** (the two steps of O&R, pp. 194-195): if all
later moves are truthful, the mover at `g` strictly prefers the truthful action to any other
admissible action. -/
theorem truth_better [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {g : List (VAct N X)}
    (hg : g ∈ D.form.H) (hlen : g.length < D.T) {b : VAct N X} (hb : D.Valid g.length b)
    (hne : b ≠ D.truthAct u g.length) :
    D.pay u (D.form.player g) (D.comp u (g ++ [b])) <
      D.pay u (D.form.player g) (D.comp u (g ++ [D.truthAct u g.length])) := by
  by_cases hk : g.length < D.n * D.K
  · rcases b with p | w
    · have hτ : D.truthAct u g.length = Sum.inl u := by simp [truthAct, hk]
      rw [hτ] at hne ⊢
      exact D.pay_firstK hC.three_le hu hg hk hb.2 (fun h => hne (by rw [h])) hC.δ_pos hC.bound
        hC.K_large
    · exact absurd hb.1 (not_le.mpr hk)
  · rcases b with p | w
    · exact absurd hb.1 hk
    · set i := D.form.player g with hi
      have hτ : D.truthAct u g.length = Sum.inr (u i) := by simp [truthAct, hk, hi, player_eq]
      rw [hτ] at hne ⊢
      have hwi : w ≠ u i := fun h => hne (by rw [h])
      have hgl : g.length = D.n * D.K + D.e i := by
        have h1 := D.length_eq_pos g
        have h2 : g.length / D.n = D.K := by
          have hT : g.length < D.n * (D.K + 1) := hlen
          refine le_antisymm ?_ ?_
          · have := (Nat.div_lt_iff_lt_mul D.npos).2 (by rw [Nat.mul_comm]; exact hT)
            omega
          · exact (Nat.le_div_iff_mul_le D.npos).2 (by rw [Nat.mul_comm]; omega)
        rw [h2] at h1
        exact h1
      rw [D.comp_append, D.comp_append]
      have hst := D.pay_stageK1 u i g (D.tailFrom u (g.length + 1)) hgl hC.δ_pos.le w (u i)
      have hgain := hC.gain (u i) (hu i) w hb.2 (Ne.symm hwi)
      have hn : (0 : ℝ) < D.n := by exact_mod_cast D.npos
      have h1 : D.ε / D.n * B ≤ D.ε / D.n * ((D.piece (u i)).expect (u i) - D.sfine (u i) -
          ((D.piece w).expect (u i) - D.sfine w)) :=
        mul_le_mul_of_nonneg_left hgain (div_nonneg D.ε0 hn.le)
      have h2 : D.ε / D.n * B = D.ε * B / D.n := by ring
      linarith [hC.δ_lt]

/-- The payoff of a terminal history in the induced game. -/
theorem lfPay_outcomeFn [Fintype N] (u : N → X → ℝ) (i : N) (c : List (VAct N X)) :
    lfPay (u i) i (D.outcomeFn (Sum.inl c)) = D.pay u i c := rfl

/-- `U ≠ ∅` when `Uᴺ` has a member and `N ≠ ∅`. -/
theorem U_nonempty [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) : D.U.Nonempty := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact ⟨u (Classical.arbitrary N), hu _⟩

/-- **Claims h and i** (O&R, p. 194), combined: in every subgame perfect equilibrium of
`⟨Γ, u⟩`, after every history, the mover acts truthfully (backward induction over the length
of histories, using `truth_better`). -/
theorem spe_truthful [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (s : Profile D.form.Strategy)
    (hs : (D.game u).IsSubgamePerfect s) :
    ∀ g (hg : D.form.IsNonterminal g), D.form.act s g hg = D.truthAct u g.length := by
  have hU := D.U_nonempty hC.three_le hu
  have hd : ∀ h (hh : D.form.IsNonterminal h) a (ha : h ++ [a] ∈ D.form.H),
      lfPay (u (D.form.player h)) (D.form.player h) (D.outcomeFn (D.form.outcomeFrom s
        (h ++ [a]) ha).1) ≤
      lfPay (u (D.form.player h)) (D.form.player h)
        (D.outcomeFn (D.form.outcomeFrom s h hh.1).1) :=
    fun h hh a ha => hs.noProfitableOneDeviation h hh a ha
  suffices key : ∀ d g (hg : D.form.IsNonterminal g), D.T - g.length ≤ d →
      D.form.act s g hg = D.truthAct u g.length from
    fun g hg => key _ g hg le_rfl
  intro d
  induction d with
  | zero =>
    intro g hg hd0
    have := D.length_lt_of_isNonterminal hg
    omega
  | succ d ih =>
    intro g hg hdg
    by_contra hne
    have hlen := D.length_lt_of_isNonterminal hg
    have hτ : g ++ [D.truthAct u g.length] ∈ D.form.H :=
      D.append_mem hg.1 hlen (D.valid_truthAct hu _)
    have hb := D.form.act_mem s g hg
    have hlater : ∀ x (hx : g ++ [x] ∈ D.form.H),
        (D.form.outcomeFrom s (g ++ [x]) hx).1 = Sum.inl (D.comp u (g ++ [x])) := by
      intro x hx
      refine D.outcomeFrom_eq_comp hU s d _ hx (by simp; omega) fun g' hg' hl => ?_
      exact ih g' hg' (by simp at hl; omega)
    have h1 := hd g hg _ hτ
    rw [D.form.outcomeFrom_eq_append_act s hg, hlater _ hτ, hlater _ hb, lfPay_outcomeFn,
      lfPay_outcomeFn] at h1
    have := D.truth_better hC hu hg.1 hlen (D.valid_of_append_mem hb).1 hne
    linarith

/-- The truthful strategy profile: after every history announce `u` (first `K` stages) or one's
own payoff function (stage `K + 1`). -/
def truthProfile {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    Profile D.form.Strategy :=
  fun _ g => ⟨D.truthAct u g.1.length,
    D.append_mem g.2.1.1 (D.length_lt_of_isNonterminal g.2.1) (D.valid_truthAct hu _)⟩

theorem act_truthProfile {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (g : List (VAct N X)) (hg : D.form.IsNonterminal g) :
    D.form.act (D.truthProfile hu) g hg = D.truthAct u g.length := rfl

/-- The game form has a finite horizon `n (K + 1)`. -/
theorem hasFiniteHorizon : D.form.HasFiniteHorizon := ⟨D.T, fun _ hh => hh.1⟩

/-- The truthful profile is a subgame perfect equilibrium (one deviation property, OR5
Lemma 98.2, and `truth_better`). -/
theorem truthProfile_isSubgamePerfect [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    (D.game u).IsSubgamePerfect (D.truthProfile hu) := by
  have hU := D.U_nonempty hC.three_le hu
  refine ((D.game u).isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon D.hasFiniteHorizon
    _).2 fun h hh a ha => ?_
  change lfPay (u (D.form.player h)) (D.form.player h) (D.outcomeFn (D.form.outcomeFrom
    (D.truthProfile hu) (h ++ [a]) ha).1) ≤ lfPay (u (D.form.player h)) (D.form.player h)
    (D.outcomeFn (D.form.outcomeFrom (D.truthProfile hu) h hh.1).1)
  have hall : ∀ g (hg : D.form.IsNonterminal g), 0 ≤ g.length →
      D.form.act (D.truthProfile hu) g hg = D.truthAct u g.length := fun _ _ _ => rfl
  rw [D.outcomeFrom_eq_comp hU _ _ _ ha le_rfl fun g hg _ => hall g hg (Nat.zero_le _),
    D.outcomeFrom_eq_comp hU _ _ _ hh.1 le_rfl fun g hg _ => hall g hg (Nat.zero_le _),
    lfPay_outcomeFn, lfPay_outcomeFn]
  have hlen := D.length_lt_of_isNonterminal hh
  have hceq : D.comp u h = D.comp u (h ++ [D.truthAct u h.length]) := by
    rw [D.comp_append, D.comp_eq_cons u hlen]
  rw [hceq]
  by_cases hat : a = D.truthAct u h.length
  · rw [hat]
  · exact (D.truth_better hC hu hh.1 hlen (D.valid_of_append_mem ha).1 hat).le

/-- Every subgame perfect equilibrium is the truthful profile. -/
theorem eq_truthProfile [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (s : Profile D.form.Strategy)
    (hs : (D.game u).IsSubgamePerfect s) : s = D.truthProfile hu := by
  have ht := D.spe_truthful hC hu s hs
  funext i
  refine D.form.strategy_ext fun k hk hp => ?_
  subst hp
  exact ht k hk

/-- The outcome of truthful play assigns probability at least `1 − ε` to `f(u)`: each of the
first `K` stages contributes `f(u)` with probability `(1 − ε)/K`. -/
theorem truthProfile_prob [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    1 - D.ε ≤ (D.gameForm.outcome (D.form.outcome (D.truthProfile hu))).1.dist (D.f u) := by
  have hU := D.U_nonempty hN hu
  have hne : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have ho : (D.form.outcome (D.truthProfile hu)).1 = Sum.inl (D.comp u []) :=
    D.outcomeFrom_eq_comp hU _ _ _ D.form.nil_mem le_rfl fun _ _ _ => rfl
  change 1 - D.ε ≤ (D.outcomeFn (D.form.outcome (D.truthProfile hu)).1).1.dist (D.f u)
  rw [ho]
  have hcons : ∀ k < D.K, D.stageCons (D.comp u []) k = D.f u := by
    intro k hk
    refine D.stageCons_eq hN ⟨Classical.arbitrary N, fun j _ => ?_⟩
    have hp := D.pos_lt hk j
    unfold stageProf annP
    rw [D.getD_comp_ge u _ (Nat.zero_le _) (lt_of_lt_of_le hp
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))]
    simp [truthAct, hp]
  simp only [outcomeFn, Sum.elim_inl, lottery, Lottery.dist_mix, comps, Finset.sum_disjSum,
    compWeight, compLottery, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ k ∈ Finset.range D.K,
      (1 - D.ε) / D.K * (Lottery.pure (D.stageCons (D.comp u []) k)).dist (D.f u) = 1 - D.ε := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [hcons k (Finset.mem_range.mp hk), Lottery.dist_pure_self, mul_one]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK : (D.K : ℝ) ≠ 0 := by exact_mod_cast D.Kpos.ne'
    field_simp
  have h2 : 0 ≤ ∑ j,
      D.ε / D.n * (D.piece (D.annW (D.comp u []) j)).dist (D.f u) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg D.ε0 (Nat.cast_nonneg _))
      ((D.piece _).nonneg _)
  linarith

end VSPEData

/-! ### The constants `B`, `D`, `δ`, `K` (pp. 193-194) -/

/-- The average gain `(1/M) Σ_{(v, v') ∈ W} [w(L*(w, v, v')) − w(L*(w', v, v'))]` of a player
with payoff function `w` from announcing `w` rather than `w'` in stage `K + 1`. -/
noncomputable def vspeGain (U : Finset (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X)
    (w w' : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) *
    ∑ y ∈ vspeW U, ((Lstar sep w y.1 y.2).expect w - (Lstar sep w' y.1 y.2).expect w)

/-- The difference of expected payoffs of the stage-`K + 1` lotteries is the average gain. -/
theorem vspePiece_sub {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    {cstar : X} (hW : (vspeW U).Nonempty) (w w' : X → ℝ) :
    (vspePiece U sep cstar w).expect w - (vspePiece U sep cstar w').expect w =
      vspeGain U sep w w' := by
  rw [expect_vspePiece hW, expect_vspePiece hW, vspeGain, Finset.sum_sub_distrib, mul_sub]

/-- The average gain from announcing the true payoff function is positive. -/
theorem vspeGain_pos {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    (hsep : IsSeparating (U : Set (X → ℝ)) sep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U)
    (hne : w ≠ w') : 0 < vspeGain U sep w w' := by
  have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
  obtain ⟨-, hle, hlt⟩ := claim_10_5_d sep (U : Set (X → ℝ)) hsep
  have hc : (0 : ℝ) < (vspeW U).card := by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  unfold vspeGain
  refine mul_pos (by positivity) (Finset.sum_pos' (fun y _ => sub_nonneg.2 (hle w w' y.1 y.2))
    ⟨(w, w'), hmem, sub_pos.2 (hlt w hw w' hw' hne)⟩)

/-- `B`, the minimum over `(u, u') ∈ W` of the average gain (O&R, p. 193); `1` if `W = ∅`. -/
noncomputable def vspeB (U : Finset (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) :
    ℝ :=
  if hW : (vspeW U).Nonempty then (vspeW U).inf' hW fun y => vspeGain U sep y.1 y.2 else 1

/-- **Claim** (O&R, §10.5, p. 193). `B > 0`, and `B` bounds the gain of every player from
announcing his true payoff function `w` rather than any other `w' ∈ U` in stage `K + 1`. -/
theorem claim_10_5_e {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    (cstar : X) (hsep : IsSeparating (U : Set (X → ℝ)) sep) :
    0 < vspeB U sep ∧ ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      vspeB U sep ≤ (vspePiece U sep cstar w).expect w - (vspePiece U sep cstar w').expect w := by
  refine ⟨?_, fun w hw w' hw' hne => ?_⟩
  · unfold vspeB
    split_ifs with hW
    · rw [Finset.lt_inf'_iff]
      intro y hy
      obtain ⟨h1, h2, h3⟩ := mem_vspeW.1 hy
      exact vspeGain_pos hsep h1 h2 h3
    · exact one_pos
  · have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
    have hW : (vspeW U).Nonempty := ⟨_, hmem⟩
    rw [vspePiece_sub hW]
    have hB : vspeB U sep = (vspeW U).inf' hW fun y => vspeGain U sep y.1 y.2 := by
      unfold vspeB
      simp only [hW, ↓reduceDIte]
    rw [hB]
    exact Finset.inf'_le _ hmem

/-- The finite set `range(f) ∪ {c*}` (over `Uᴺ`) of possible stage consequences. -/
noncomputable def vspeS [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    Finset X := by
  classical exact insert cstar ((Fintype.piFinset fun _ : N => U).image f)

/-- Every possible stage consequence lies in `vspeS`. -/
theorem mem_vspeS [Fintype N] {U : Finset (X → ℝ)} {f : (N → X → ℝ) → X} {cstar c : X}
    (hc : c ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar) : c ∈ vspeS U f cstar := by
  classical
  unfold vspeS
  rcases hc with rfl | ⟨p, hp, rfl⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, ?_, rfl⟩)
    exact Fintype.mem_piFinset.2 fun i => hp i

/-- `range(f) ∪ {c*}` is nonempty. -/
theorem vspeS_nonempty [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    (vspeS U f cstar).Nonempty :=
  ⟨cstar, mem_vspeS (N := N) (Or.inl rfl)⟩

/-- `D = max{v(c) − v(c') : v ∈ U, c, c' ∈ range(f) ∪ {c*}}` (O&R, p. 194, with the maximum
over the finite set of possible stage consequences instead of all of `C*`, §5 E7(c)); `0` if
`U = ∅`. -/
noncomputable def vspeD [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    ℝ := by
  classical
  exact if hU : U.Nonempty then
      Finset.sup' (U ×ˢ (vspeS U f cstar ×ˢ vspeS U f cstar))
        (hU.product ((vspeS_nonempty U f cstar).product (vspeS_nonempty U f cstar)))
        (fun x => x.1 x.2.1 - x.1 x.2.2)
    else 0

/-- `D` bounds the payoff differences between possible stage consequences. -/
theorem le_vspeD [Fintype N] {U : Finset (X → ℝ)} {f : (N → X → ℝ) → X} {cstar : X}
    {w : X → ℝ} (hw : w ∈ U) {c c' : X} (hc : c ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar)
    (hc' : c' ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar) :
    w c - w c' ≤ vspeD U f cstar := by
  classical
  have hU : U.Nonempty := ⟨w, hw⟩
  unfold vspeD
  simp only [hU, ↓reduceDIte]
  have hmem : (w, c, c') ∈ U ×ˢ (vspeS U f cstar ×ˢ vspeS U f cstar) :=
    Finset.mem_product.2 ⟨hw, Finset.mem_product.2 ⟨mem_vspeS (N := N) hc,
      mem_vspeS (N := N) hc'⟩⟩
  exact Finset.le_sup' (fun x : (X → ℝ) × X × X => x.1 x.2.1 - x.1 x.2.2) hmem

/-- **Claim** (O&R, §10.5, p. 194; the `ε` in `εB/|N|` is on the page image, pdftotext drops
it). For `ε > 0`, `B > 0` and `n > 0` there are `δ > 0` with `εB/n > δ` and `K ≥ 1` with
`(1 − ε)D/K + δ/K < δ`. -/
theorem claim_10_5_g {ε B Dm : ℝ} {n : ℕ} (hε : 0 < ε) (hB : 0 < B) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε * B / n ∧ ∃ K : ℕ, 0 < K ∧ (1 - ε) * Dm / K + δ / K < δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set δ := ε * B / (2 * n) with hδ
  have hδp : 0 < δ := by positivity
  refine ⟨δ, hδp, ?_, ⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1, Nat.succ_pos _, ?_⟩
  · rw [hδ, div_lt_div_iff₀ (by positivity) hn']
    nlinarith [mul_pos hε hB]
  · have hx := Nat.le_ceil (((1 - ε) * Dm + δ) / δ)
    have hK : ((1 - ε) * Dm + δ) / δ < ((⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hKp : (0 : ℝ) < ((⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [← add_div, div_lt_iff₀ hKp]
    rw [div_lt_iff₀ hδp] at hK
    linarith

/-! ### Proposition 193.1 -/

/-- **The construction of the proof of Proposition 193.1** (O&R, pp. 193-194). Under the
corrected hypotheses, for every `ε > 0` there are data `D` (with `U`, `f` the given ones and
`ε_D ≤ ε`) and constants `B`, `D` satisfying the calibration. In particular `Calibrated` has
instances. -/
theorem exists_calibrated [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Finset (X → ℝ)) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') (f : (N → X → ℝ) → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (D : VSPEData N X) (B Dm : ℝ), D.U = U ∧ D.f = f ∧ D.ε ≤ ε ∧ D.Calibrated B Dm := by
  obtain ⟨sep, hsep⟩ := exists_isSeparating (U : Set (X → ℝ)) hc ha
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀p : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set cstar : X := Classical.arbitrary X
  obtain ⟨hB, hgain⟩ := claim_10_5_e cstar hsep
  have hn : 0 < Fintype.card N := by omega
  obtain ⟨δ, hδ, hδB, K, hK, hKl⟩ := claim_10_5_g (Dm := vspeD U f cstar) hε₀p hB hn
  refine ⟨⟨Fintype.card N, Fintype.equivFin N, hn, K, hK, ε₀, hε₀p.le, hε₀1, δ, U, f, cstar,
    vspePiece U sep cstar, fun _ => 0⟩, vspeB U sep, vspeD U f cstar, rfl, rfl, min_le_left _ _,
    ⟨hN, hδ, hδB, fun w hw w' hw' hne => by simpa using hgain w hw w' hw' hne, ?_, hKl⟩⟩
  intro w hw c hcm c' hcm'
  exact le_vspeD hw hcm hcm'

/-- **Proposition 193.1** (O&R, p. 193; Abreu-Matsushima, Glazer-Perry), corrected. Let `C` be
given by (192.1), `|N| ≥ 3`, `P = Uᴺ` with `U` a finite set of payoff functions on `C*` none of
which is constant on `C*` and no two distinct members of which are positive affine
transformations of each other, and `G` the extensive game forms with perfect information. Then
every choice function `f : P → C*` is virtually SPE-implementable: for every `ε > 0` the game
form of the proof (`VSPEData.gameForm`) has, at every `u ∈ P`, a unique subgame perfect
equilibrium (truthful announcements after every history), whose outcome assigns probability
at least `1 − ε` to `f(u)`. (`C*` nonempty: the book's fixed `c* ∈ C*`.) The printed statement,
without the affine-transformation hypothesis, is false: `proposition_193_1_printed_false`. -/
theorem proposition_193_1 [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Set (X → ℝ)) (hUf : U.Finite) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') (f : (N → X → ℝ) → X) :
    VirtuallySPEImplementable U f := by
  intro ε hε
  have hUe : ((hUf.toFinset : Finset (X → ℝ)) : Set (X → ℝ)) = U := hUf.coe_toFinset
  obtain ⟨D, B, Dm, hDU, hDf, hDε, hC⟩ := exists_calibrated hN hUf.toFinset
    (fun v hv => hc v (hUf.mem_toFinset.1 hv))
    (fun v hv v' hv' => ha v (hUf.mem_toFinset.1 hv) v' (hUf.mem_toFinset.1 hv')) f hε
  refine ⟨VAct N X, D.gameForm, fun u hu => ?_⟩
  have hu' : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by rw [hDU, hUe]; exact hu
  refine ⟨D.truthProfile hu', D.truthProfile_isSubgamePerfect hC hu',
    fun t ht => D.eq_truthProfile hC hu' t ht, ?_⟩
  have := D.truthProfile_prob hC.three_le hu'
  rw [hDf] at this
  exact le_trans (by linarith) this

/-! ### The proof-step claims (pp. 193-195) -/

/-- **Claim** (O&R, §10.5, p. 194). In every subgame perfect equilibrium, after every history
of stage `K + 1`, the mover announces his true payoff function. -/
theorem claim_10_5_h [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (s : Profile D.form.Strategy) (hs : (D.game u).IsSubgamePerfect s) (g : List (VAct N X))
    (hg : D.form.IsNonterminal g) (hgK : D.n * D.K ≤ g.length) :
    D.form.act s g hg = Sum.inr (u (D.form.player g)) := by
  rw [D.spe_truthful hC hu s hs g hg]
  simp [VSPEData.truthAct, not_lt.mpr hgK, VSPEData.player_eq]

/-- **Claim** (O&R, §10.5, pp. 194-195). In every subgame perfect equilibrium, after every
history of the first `K` stages, the mover announces the true profile `u`. -/
theorem claim_10_5_i [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (s : Profile D.form.Strategy) (hs : (D.game u).IsSubgamePerfect s) (g : List (VAct N X))
    (hg : D.form.IsNonterminal g) (hgK : g.length < D.n * D.K) :
    D.form.act s g hg = Sum.inl u := by
  rw [D.spe_truthful hC hu s hs g hg]
  simp [VSPEData.truthAct, hgK]

/-- **Claim** (O&R, §10.5, p. 195). Hence the game `⟨Γ, u⟩` has a unique subgame perfect
equilibrium, the truthful profile, and its outcome assigns probability at least `1 − ε` to
`f(u)`. -/
theorem claim_10_5_j [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    IsVirtualSPEOutcome D.gameForm u (D.f u) D.ε :=
  ⟨D.truthProfile hu, D.truthProfile_isSubgamePerfect hC hu,
    fun t ht => D.eq_truthProfile hC hu t ht, D.truthProfile_prob hC.three_le hu⟩

/-- **Claim** (O&R, §10.5, p. 195), the two ideas of the construction. (1) In stage `K + 1`
announcing one's true payoff function is strictly dominant: whatever the other announcements
(before and after), announcing `uᵢ` instead of any `v ≠ uᵢ` in `U` raises `i`'s payoff by at
least `εB/n − δ > 0`. (2) No player wants to be the last to lie in the first `K` stages: if all
later announcements are truthful, announcing the true profile is strictly better than any
other. -/
theorem claim_10_5_k [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    (∀ (i : N) (g r : List (VAct N X)), g.length = D.n * D.K + D.e i → ∀ v ∈ D.U, v ≠ u i →
      0 < D.ε * B / D.n - D.δ ∧
      D.ε * B / D.n - D.δ ≤ D.pay u i (g ++ Sum.inr (u i) :: r) - D.pay u i (g ++ Sum.inr v :: r))
    ∧ ∀ (g : List (VAct N X)), g ∈ D.form.H → g.length < D.n * D.K → ∀ p,
      p ∈ profileSet (N := N) (D.U : Set (X → ℝ)) → p ≠ u →
      D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl p])) <
        D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl u])) := by
  refine ⟨fun i g r hg v hv hvu => ⟨by linarith [hC.δ_lt], ?_⟩,
    fun g hg hgK p hp hpu =>
      D.pay_firstK hC.three_le hu hg hgK hp hpu hC.δ_pos hC.bound hC.K_large⟩
  have hst := D.pay_stageK1 u i g r hg hC.δ_pos.le v (u i)
  have hgain := hC.gain (u i) (hu i) v hv (Ne.symm hvu)
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.npos
  have h1 : D.ε / D.n * B ≤ D.ε / D.n * ((D.piece (u i)).expect (u i) - D.sfine (u i) -
      ((D.piece v).expect (u i) - D.sfine v)) :=
    mul_le_mul_of_nonneg_left hgain (div_nonneg D.ε0 hn.le)
  have h2 : D.ε / D.n * B = D.ε * B / D.n := by ring
  linarith

/-! ### The printed statement is false (§5 E7(b)) -/

/-- The probabilities of `false` and `true` sum to one. -/
theorem Lottery.dist_false_add_true (L : Lottery Bool) : L.dist false + L.dist true = 1 := by
  have h := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simpa [Fintype.sum_bool, add_comm] using h

/-- The payoff function `v = 1_{true}` on `C* = {false, true}`. -/
def vspeIndicator : Bool → ℝ := fun b => if b then 1 else 0

/-- **Proposition 193.1** (O&R, p. 193), as printed: FALSE. Take three players, `C* = {false,
true}`, `U = {v, v + 1}` with `v = 1_{true}` (finite, no member constant on `C*`) and `f(u) =
true` if `u₁ = v`, `false` otherwise. The profiles `(v, v, v)` and `(v + 1, v, v)` induce the
same preferences on `C` (192.1), hence the same games and the same subgame perfect
equilibria, but `f` differs on them; so for `ε < 1/2` no game form works. -/
theorem proposition_193_1_printed_false :
    ∃ (U : Set (Bool → ℝ)) (f : (Fin 3 → Bool → ℝ) → Bool), U.Finite ∧
      (∀ v ∈ U, ¬IsConstantOn v) ∧ ¬VirtuallySPEImplementable.{0, 0} U f := by
  classical
  set v := vspeIndicator
  set v' : Bool → ℝ := fun b => v b + 1
  have hvv : v ≠ v' := fun h => by
    have := congrFun h false
    simp [v', v, vspeIndicator] at this
  refine ⟨{v, v'}, fun u => if u 0 = v then true else false, Set.toFinite _, ?_, ?_⟩
  · rintro w (rfl | rfl) h
    · have := h true false
      simp [v, vspeIndicator] at this
    · have := h true false
      simp [v', v, vspeIndicator] at this
  · intro hI
    obtain ⟨A, Γ, hΓ⟩ := hI (1 / 4) (by norm_num)
    set u₁ : Fin 3 → Bool → ℝ := fun _ => v
    set u₂ : Fin 3 → Bool → ℝ := fun j => if j = 0 then v' else v
    have hu₁ : u₁ ∈ profileSet ({v, v'} : Set (Bool → ℝ)) := fun _ => Or.inl rfl
    have hu₂ : u₂ ∈ profileSet ({v, v'} : Set (Bool → ℝ)) := fun j => by
      by_cases hj : j = 0
      · simp [u₂, hj]
      · simp [u₂, hj]
    have heq : lfProfile u₂ = lfProfile u₁ := by
      rw [← lfProfile_add_const u₁ fun j => if j = 0 then 1 else 0]
      congr 1
      funext j x
      by_cases hj : j = 0 <;> simp [u₁, u₂, v', hj]
    have hgame : ∀ (p q : PrefProfile (Fin 3) (LFOutcome (Fin 3) Bool)) (hp : IsPrefProfile p)
        (hq : IsPrefProfile q), p = q → ∀ s : Profile Γ.form.Strategy,
        (inducedExtGame Γ p hp).IsSubgamePerfect s →
          (inducedExtGame Γ q hq).IsSubgamePerfect s := by
      rintro p q hp hq rfl s h
      exact h
    obtain ⟨s₁, -, hun₁, hp₁⟩ := hΓ u₁ hu₁
    obtain ⟨s₂, hs₂, -, hp₂⟩ := hΓ u₂ hu₂
    have e := hun₁ s₂ (hgame _ _ _ (isPrefProfile_lfProfile u₁) heq s₂ hs₂)
    rw [e] at hp₂
    have hf₁ : (if u₁ 0 = v then true else false) = true := by simp [u₁]
    have hf₂ : (if u₂ 0 = v then true else false) = false := by simp [u₂, Ne.symm hvv]
    beta_reduce at hp₁ hp₂
    rw [hf₁] at hp₁
    rw [hf₂] at hp₂
    have := Lottery.dist_false_add_true (Γ.outcome (Γ.form.outcome s₁)).1
    linarith

/-! ### A concrete instance of the hypotheses -/

/-- `1 − v`: the payoff function `1_{false}`. -/
def vspeIndicator' : Bool → ℝ := fun b => if b then 0 else 1

/-- **Proposition 193.1**, a concrete instance of its (corrected) hypotheses: `C* = {false,
true}`, `U = {1_{true}, 1_{false}}` (finite, no member constant, neither a positive affine
transformation of the other), so with three players every choice function is virtually
SPE-implementable. -/
theorem proposition_193_1_instance (f : (Fin 3 → Bool → ℝ) → Bool) :
    VirtuallySPEImplementable.{0, 0} ({vspeIndicator, vspeIndicator'} : Set (Bool → ℝ)) f := by
  refine proposition_193_1 (by simp) _ (Set.toFinite _) ?_ ?_ f
  · rintro w (rfl | rfl) h
    · have := h true false
      simp [vspeIndicator] at this
    · have := h true false
      simp [vspeIndicator'] at this
  · rintro w (rfl | rfl) w' (rfl | rfl) hne ⟨α, hα, β, h⟩
    · exact hne rfl
    · have h1 := h true
      have h2 := h false
      simp [vspeIndicator, vspeIndicator'] at h1 h2
      linarith
    · have h1 := h true
      have h2 := h false
      simp [vspeIndicator, vspeIndicator'] at h1 h2
      linarith
    · exact hne rfl

/-- Every probability of a lottery is at most one. -/
theorem Lottery.dist_le_one (L : Lottery X) (c : X) : L.dist c ≤ 1 := by
  classical
  have hm := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
  simp only [smul_eq_mul, mul_one] at hm
  by_cases hc : c ∈ L.dist.support
  · rw [← hm]
    exact Finset.single_le_sum (fun x _ => L.nonneg x) hc
  · rw [Finsupp.notMem_support_iff.1 hc]
    norm_num

/-! ### Proposition 193.1 under the weaker hypothesis: separation with fines -/

/-- `v'` differs from `v` by a constant: `v' = v + β`. Then `v` and `v'` induce the same
preferences on `C` (192.1) (`lfProfile_add_const`). -/
def DiffersByConst (v v' : X → ℝ) : Prop := ∃ β : ℝ, ∀ x, v' x = v x + β

/-- Not differing by a constant is weaker than not being positive affine transformations of
each other (take `α = 1`). -/
theorem not_differsByConst_of_not_isPosAffine {v v' : X → ℝ} (h : ¬IsPosAffine v v') :
    ¬DiffersByConst v v' := fun ⟨β, hβ⟩ => h ⟨1, one_pos, β, fun x => by rw [hβ]; ring⟩

/-- The payoff `w(c) − m` of the consequence `c` together with the fine `m`. -/
def vspeFVal (w : X → ℝ) (o : X × ℝ) : ℝ := w o.1 - o.2

/-- **Separation with fines.** If `v'` does not differ from `v` by a constant (for instance
`v' = αv + β` with `α > 0`, `α ≠ 1`, or `v, v'` distinct constants), there are consequences
with fines `o₁, o₂ ∈ C* × ℝ` with `v(o₁) > v(o₂)` and `v'(o₂) > v'(o₁)`: take `x, y` with
`v(x) − v(y) ≠ v'(x) − v'(y)` and the fine halfway between the two differences. -/
theorem vspe_exists_fineSep {v v' : X → ℝ} (h : ¬DiffersByConst v v') :
    ∃ o₁ o₂ : X × ℝ, vspeFVal v o₂ < vspeFVal v o₁ ∧ vspeFVal v' o₁ < vspeFVal v' o₂ := by
  by_cases hX : Nonempty X
  swap
  · exact absurd ⟨0, fun x => absurd ⟨x⟩ hX⟩ h
  obtain ⟨x₀⟩ := hX
  obtain ⟨x, y, hxy⟩ : ∃ x y, v' x - v x ≠ v' y - v y := by
    by_contra hc
    push Not at hc
    exact h ⟨v' x₀ - v x₀, fun x => by linarith [hc x x₀]⟩
  have hab : v x - v y ≠ v' x - v' y := fun e => hxy (by linarith)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨(y, 0), (x, (v x - v y + (v' x - v' y)) / 2), ?_, ?_⟩ <;>
      simp only [vspeFVal] <;> linarith
  · refine ⟨(x, (v x - v y + (v' x - v' y)) / 2), (y, 0), ?_, ?_⟩ <;>
      simp only [vspeFVal] <;> linarith

/-- A family of separating consequences with fines for `U`: for distinct `v, v' ∈ U` the pair
`fsep v v' = (o₁, o₂)` satisfies `v(o₁) > v(o₂)` and `v'(o₂) > v'(o₁)`. -/
def IsFineSeparating (U : Set (X → ℝ)) (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) :
    Prop :=
  ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' →
    vspeFVal v (fsep v v').2 < vspeFVal v (fsep v v').1 ∧
      vspeFVal v' (fsep v v').1 < vspeFVal v' (fsep v v').2

/-- If no two distinct members of `U` differ by a constant, a separating family with fines
exists (`vspe_exists_fineSep`). -/
theorem exists_isFineSeparating [Nonempty X] (U : Set (X → ℝ))
    (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v') :
    ∃ fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ), IsFineSeparating U fsep := by
  classical
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun v v' => if h : ∃ o₁ o₂ : X × ℝ, vspeFVal v o₂ < vspeFVal v o₁ ∧
      vspeFVal v' o₁ < vspeFVal v' o₂ then (h.choose, h.choose_spec.choose)
      else ((x₀, 0), (x₀, 0)), ?_⟩
  intro v hv v' hv' hne
  have h := vspe_exists_fineSep (hd v hv v' hv' hne)
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

open Classical in
/-- `O*(w, v, v')`: the member of `fsep v v'` preferred by `w` (ties to the first), the analogue
of `L*` with fines. -/
noncomputable def vspeOstar (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w v v' : X → ℝ) :
    X × ℝ :=
  if vspeFVal w (fsep v v').2 ≤ vspeFVal w (fsep v v').1 then (fsep v v').1 else (fsep v v').2

/-- `w(O*(w, v, v')) ≥ w(O*(w', v, v'))`. -/
theorem vspeOstar_le (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w w' v v' : X → ℝ) :
    vspeFVal w (vspeOstar fsep w' v v') ≤ vspeFVal w (vspeOstar fsep w v v') := by
  unfold vspeOstar
  split_ifs <;> linarith

/-- For a separating family and distinct `w, w' ∈ U`, `w(O*(w, w, w')) > w(O*(w', w, w'))`. -/
theorem vspeOstar_lt {U : Set (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (hs : IsFineSeparating U fsep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U) (hne : w ≠ w') :
    vspeFVal w (vspeOstar fsep w' w w') < vspeFVal w (vspeOstar fsep w w w') := by
  obtain ⟨h1, h2⟩ := hs w hw w' hw' hne
  unfold vspeOstar
  simp only [h1.le, not_le.mpr h2, ↓reduceIte]
  exact h1

/-- The stage-`K + 1` lottery with fines: the average over `W` of the consequence of
`O*(w, v, v')`; `[c*]` if `W = ∅`. -/
noncomputable def vspeFPiece (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (cstar : X) (w : X → ℝ) : Lottery X :=
  if hW : (vspeW U).Nonempty then
    Lottery.mix (vspeW U) (fun _ => 1 / ((vspeW U).card : ℝ))
      (fun x => Lottery.pure (vspeOstar fsep w x.1 x.2).1) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW.card_pos.ne'])
  else Lottery.pure cstar

/-- The stage-`K + 1` fine: the average over `W` of the fine of `O*(w, v, v')`. -/
noncomputable def vspeFFine (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) * ∑ x ∈ vspeW U, (vspeOstar fsep w x.1 x.2).2

/-- The average gain of a player with payoff function `w` from announcing `w` rather than `w'`
in stage `K + 1`, with fines. -/
noncomputable def vspeFGain (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w w' : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) * ∑ y ∈ vspeW U,
    (vspeFVal w (vspeOstar fsep w y.1 y.2) - vspeFVal w (vspeOstar fsep w' y.1 y.2))

/-- The payoff difference of the stage-`K + 1` menu is the average gain. -/
theorem vspeFPiece_sub {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    {cstar : X} (hW : (vspeW U).Nonempty) (w w' : X → ℝ) :
    (vspeFPiece U fsep cstar w).expect w - vspeFFine U fsep w -
        ((vspeFPiece U fsep cstar w').expect w - vspeFFine U fsep w') =
      vspeFGain U fsep w w' := by
  simp only [vspeFPiece, hW, ↓reduceDIte, Lottery.expect_mix, Lottery.expect_pure, vspeFFine,
    vspeFGain, vspeFVal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The average gain from announcing the true payoff function is positive. -/
theorem vspeFGain_pos {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (hs : IsFineSeparating (U : Set (X → ℝ)) fsep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U)
    (hne : w ≠ w') : 0 < vspeFGain U fsep w w' := by
  have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
  have hc : (0 : ℝ) < (vspeW U).card := by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  unfold vspeFGain
  refine mul_pos (by positivity) (Finset.sum_pos'
    (fun y _ => sub_nonneg.2 (vspeOstar_le fsep w w' y.1 y.2))
    ⟨(w, w'), hmem, sub_pos.2 (vspeOstar_lt hs (by exact_mod_cast hw) (by exact_mod_cast hw')
      hne)⟩)

/-- `B` with fines: the minimum over `W` of the average gain; `1` if `W = ∅`. -/
noncomputable def vspeFB (U : Finset (X → ℝ)) (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) :
    ℝ :=
  if hW : (vspeW U).Nonempty then (vspeW U).inf' hW fun y => vspeFGain U fsep y.1 y.2 else 1

/-- The analogue of `claim_10_5_e` with fines: `B > 0` bounds the gain of every player from
announcing his true payoff function rather than any other member of `U` in stage `K + 1`. -/
theorem vspeFB_spec {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (cstar : X) (hs : IsFineSeparating (U : Set (X → ℝ)) fsep) :
    0 < vspeFB U fsep ∧ ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      vspeFB U fsep ≤ (vspeFPiece U fsep cstar w).expect w - vspeFFine U fsep w -
        ((vspeFPiece U fsep cstar w').expect w - vspeFFine U fsep w') := by
  refine ⟨?_, fun w hw w' hw' hne => ?_⟩
  · unfold vspeFB
    split_ifs with hW
    · rw [Finset.lt_inf'_iff]
      intro y hy
      obtain ⟨h1, h2, h3⟩ := mem_vspeW.1 hy
      exact vspeFGain_pos hs h1 h2 h3
    · exact one_pos
  · have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
    have hW : (vspeW U).Nonempty := ⟨_, hmem⟩
    rw [vspeFPiece_sub hW]
    have hB : vspeFB U fsep = (vspeW U).inf' hW fun y => vspeFGain U fsep y.1 y.2 := by
      unfold vspeFB
      simp only [hW, ↓reduceDIte]
    rw [hB]
    exact Finset.inf'_le _ hmem

/-- The construction of the proof of Proposition 193.1 with the stage-`K + 1` menu of
consequences with fines: if no two distinct members of `U` differ by a constant, for every
`ε > 0` there are calibrated data with `U`, `f` the given ones and `ε_D ≤ ε`. -/
theorem exists_calibrated_fines [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Finset (X → ℝ)) (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v')
    (f : (N → X → ℝ) → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : VSPEData N X) (B Dm : ℝ), D.U = U ∧ D.f = f ∧ D.ε ≤ ε ∧ D.Calibrated B Dm := by
  obtain ⟨fsep, hs⟩ := exists_isFineSeparating (U : Set (X → ℝ)) hd
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀p : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set cstar : X := Classical.arbitrary X
  obtain ⟨hB, hgain⟩ := vspeFB_spec cstar hs
  have hn : 0 < Fintype.card N := by omega
  obtain ⟨δ, hδ, hδB, K, hK, hKl⟩ := claim_10_5_g (Dm := vspeD U f cstar) hε₀p hB hn
  refine ⟨⟨Fintype.card N, Fintype.equivFin N, hn, K, hK, ε₀, hε₀p.le, hε₀1, δ, U, f, cstar,
    vspeFPiece U fsep cstar, vspeFFine U fsep⟩, vspeFB U fsep, vspeD U f cstar, rfl, rfl,
    min_le_left _ _, ⟨hN, hδ, hδB, hgain, ?_, hKl⟩⟩
  intro w hw c hcm c' hcm'
  exact le_vspeD hw hcm hcm'

/-- **Proposition 193.1** (O&R, p. 193), under the sharp hypothesis. Let `C` be given by
(192.1), `|N| ≥ 3`, `P = Uᴺ` with `U` a finite set of payoff functions on `C*` no two distinct
members of which differ by a constant (members may be constant, and may be positive affine
transformations `αv + β`, `α ≠ 1`, of each other: fines enter `C` with weight one, so such
members induce different preferences on `C`). Then every choice function `f : P → C*` is
virtually SPE-implementable. The game form is that of the book's proof with the stage-`K + 1`
lotteries `L*` replaced by consequences with fines `O*` (`vspe_exists_fineSep`). The
hypothesis cannot be weakened: `proposition_193_1_sharp_converse`, `proposition_193_1_iff`. -/
theorem proposition_193_1_sharp [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Set (X → ℝ)) (hUf : U.Finite) (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v')
    (f : (N → X → ℝ) → X) : VirtuallySPEImplementable U f := by
  intro ε hε
  have hUe : ((hUf.toFinset : Finset (X → ℝ)) : Set (X → ℝ)) = U := hUf.coe_toFinset
  obtain ⟨D, B, Dm, hDU, hDf, hDε, hC⟩ := exists_calibrated_fines hN hUf.toFinset
    (fun v hv v' hv' => hd v (hUf.mem_toFinset.1 hv) v' (hUf.mem_toFinset.1 hv')) f hε
  refine ⟨VAct N X, D.gameForm, fun u hu => ?_⟩
  have hu' : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by rw [hDU, hUe]; exact hu
  refine ⟨D.truthProfile hu', D.truthProfile_isSubgamePerfect hC hu',
    fun t ht => D.eq_truthProfile hC hu' t ht, ?_⟩
  have := D.truthProfile_prob hC.three_le hu'
  rw [hDf] at this
  exact le_trans (by linarith) this

/-- Two distinct consequences have total probability at most one. -/
theorem Lottery.dist_add_le_one (L : Lottery X) {x y : X} (hxy : x ≠ y) :
    L.dist x + L.dist y ≤ 1 := by
  classical
  have hm := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
  simp only [smul_eq_mul, mul_one] at hm
  have hsub : L.dist.support ⊆ L.dist.support ∪ {x, y} := Finset.subset_union_left
  have h1 : ∑ c ∈ L.dist.support ∪ {x, y}, L.dist c = 1 := by
    rw [← hm]
    exact (Finset.sum_subset hsub fun c _ hc => Finsupp.notMem_support_iff.1 hc).symm
  have h2 : ∑ c ∈ ({x, y} : Finset X), L.dist c ≤ ∑ c ∈ L.dist.support ∪ {x, y}, L.dist c :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun c _ _ => L.nonneg c
  rw [Finset.sum_pair hxy] at h2
  linarith

/-- **Proposition 193.1**: the sharp hypothesis cannot be weakened. If `U` contains distinct
`v` and `v' = v + β` and `C*` has two distinct members `x, y`, the choice function `f(u) = x`
if `u_{i₀} = v` and `y` otherwise is not virtually SPE-implementable: the profiles `(v, …, v)`
and `(v', v, …, v)` induce the same preferences on `C`, hence the same subgame perfect
equilibria, but `f` differs on them (for `ε < 1/2`, whatever the game form). This generalises
`proposition_193_1_printed_false`. -/
theorem proposition_193_1_sharp_converse [Nonempty N] {x y : X} (hxy : x ≠ y)
    {U : Set (X → ℝ)} {v v' : X → ℝ} (hv : v ∈ U) (hv' : v' ∈ U) (hne : v ≠ v')
    (hd : DiffersByConst v v') :
    ∃ f : (N → X → ℝ) → X, ¬VirtuallySPEImplementable U f := by
  classical
  obtain ⟨β, hβ⟩ := hd
  set i₀ : N := Classical.arbitrary N
  refine ⟨fun u => if u i₀ = v then x else y, fun hI => ?_⟩
  obtain ⟨A, Γ, hΓ⟩ := hI (1 / 4) (by norm_num)
  set u₁ : N → X → ℝ := fun _ => v
  set u₂ : N → X → ℝ := fun j => if j = i₀ then v' else v
  have hu₁ : u₁ ∈ profileSet (N := N) U := fun _ => hv
  have hu₂ : u₂ ∈ profileSet (N := N) U := fun j => by
    by_cases hj : j = i₀
    · simp only [u₂, hj, ↓reduceIte]; exact hv'
    · simp only [u₂, hj, ↓reduceIte]; exact hv
  have heq : lfProfile u₂ = lfProfile u₁ := by
    rw [← lfProfile_add_const u₁ fun j => if j = i₀ then β else 0]
    congr 1
    funext j z
    by_cases hj : j = i₀
    · simp [u₁, u₂, hj, hβ]
    · simp [u₁, u₂, hj]
  have hgame : ∀ (p q : PrefProfile N (LFOutcome N X)) (hp : IsPrefProfile p)
      (hq : IsPrefProfile q), p = q → ∀ s : Profile Γ.form.Strategy,
      (inducedExtGame Γ p hp).IsSubgamePerfect s →
        (inducedExtGame Γ q hq).IsSubgamePerfect s := by
    rintro p q hp hq rfl s h
    exact h
  obtain ⟨s₁, -, hun₁, hp₁⟩ := hΓ u₁ hu₁
  obtain ⟨s₂, hs₂, -, hp₂⟩ := hΓ u₂ hu₂
  have e := hun₁ s₂ (hgame _ _ _ (isPrefProfile_lfProfile u₁) heq s₂ hs₂)
  rw [e] at hp₂
  have hf₁ : (if u₁ i₀ = v then x else y) = x := by simp [u₁]
  have hf₂ : (if u₂ i₀ = v then x else y) = y := by simp [u₂, Ne.symm hne]
  beta_reduce at hp₁ hp₂
  rw [hf₁] at hp₁
  rw [hf₂] at hp₂
  have := Lottery.dist_add_le_one (Γ.outcome (Γ.form.outcome s₁)).1 hxy
  linarith

/-- **Proposition 193.1**, the characterisation. With `|N| ≥ 3`, `U` finite and `C*` having two
distinct members, every choice function on `Uᴺ` is virtually SPE-implementable iff no two
distinct members of `U` differ by a constant. -/
theorem proposition_193_1_iff [Fintype N] (hN : 3 ≤ Fintype.card N) {x y : X} (hxy : x ≠ y)
    (U : Set (X → ℝ)) (hUf : U.Finite) :
    (∀ f : (N → X → ℝ) → X, VirtuallySPEImplementable U f) ↔
      ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v' := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun h v hv v' hv' hne hd => ?_, fun hd f => proposition_193_1_sharp hN U hUf hd f⟩
  obtain ⟨f, hf⟩ := proposition_193_1_sharp_converse (N := N) hxy hv hv' hne hd
  exact hf (h f)

/-- `2 · 1_{true}`, a positive affine transformation of `1_{true}` that does not differ from it
by a constant. -/
def vspeIndicatorTwo : Bool → ℝ := fun b => if b then 2 else 0

/-- **Proposition 193.1**, an instance covered by `proposition_193_1_sharp` but not by
`proposition_193_1`: `U = {1_{true}, 2 · 1_{true}}` on `C* = {false, true}`; the two members are
positive affine transformations of each other, yet with three players every choice function is
virtually SPE-implementable. -/
theorem proposition_193_1_sharp_instance (f : (Fin 3 → Bool → ℝ) → Bool) :
    IsPosAffine vspeIndicator vspeIndicatorTwo ∧
      VirtuallySPEImplementable.{0, 0} ({vspeIndicator, vspeIndicatorTwo} : Set (Bool → ℝ)) f := by
  refine ⟨⟨2, two_pos, 0, fun b => by cases b <;> simp [vspeIndicator, vspeIndicatorTwo]⟩,
    proposition_193_1_sharp (by simp) _ (Set.toFinite _) ?_ f⟩
  rintro w (rfl | rfl) w' (rfl | rfl) hne ⟨β, h⟩
  · exact hne rfl
  · have h1 := h true
    have h2 := h false
    simp [vspeIndicator, vspeIndicatorTwo] at h1 h2
    linarith
  · have h1 := h true
    have h2 := h false
    simp [vspeIndicator, vspeIndicatorTwo] at h1 h2
    linarith
  · exact hne rfl

end OR.Implementation
