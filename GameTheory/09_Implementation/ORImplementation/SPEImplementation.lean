/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.NashExamples
import ORPerfectInformation.SubgamePerfect
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Subgame perfect equilibrium implementation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.5 "Subgame Perfect
Equilibrium Implementation", pp. 191-193 (up to Proposition 193.1 and the first paragraph of
its proof).

* **Example 191.2** (Solomon's predicament, SPE version). The game form of Figure 191.1
  (`solForm`, `solGameForm`): player 1 says "his" (outcome `(2, 0, 0)`) or "mine"; then player
  2 says "hers" (`(1, 0, 0)`) or "mine" (`(2, ε, M)`), with `v_L < M < v_H` and `ε > 0`. When
  player 1 is the owner the game has a unique SPE, (mine, hers), with outcome `(1, 0, 0)`; when
  player 2 is, a unique SPE, (his, mine), with outcome `(2, 0, 0)` (`example_191_2_spe`). So the
  form SPE-implements the choice function of Example 190.1 (`example_191_2`); Solomon's
  original rule (Example 186.3, no fines) is not Nash-implementable (`example_191_2_contrast`).
  O&R's players `1, 2` are `0, 1`, the action "mine" is `true`.
* **Lotteries and fines** (192.1). A lottery over `C*` is a finitely supported probability
  (`Lottery`: a nonnegative `X →₀ ℝ` of total mass one); the expected payoff `E_L u` is
  Mathlib's `Finsupp.linearCombination` (`Lottery.expect`). Outcomes are pairs `(L, m)` of a
  lottery and a profile of fines (`LFOutcome`), and the profile `u` of payoff functions induces
  the preferences represented by `E_L uᵢ − mᵢ` (`lfPay`, `lfProfile`, `claim_10_5_a`); the
  identification of profiles with payoff profiles is not injective (positive affine
  transformations give the same preferences, `lfProfile_affine`).
* **Virtual SPE implementation** (p. 192, `claim_10_5_b`): `VirtuallySPEImplementable U f`.
* **Separation** (p. 193, `claim_10_5_c`): for nonconstant `v, v'` neither a positive affine
  transformation of the other there are lotteries `L, L'` with `v(L) > v(L')` and
  `v'(L') > v'(L)`. As printed (only "distinct") it is false: `claim_10_5_c_printed_false`
  (`v' = v + 1`).
* **The lottery `L*`** (p. 193, `claim_10_5_d`): `Lstar sep u v v'` is the member of
  `{L(v, v'), L'(v, v')}` that `u` prefers, ties broken in favour of `L(v, v')`.

Departures: lotteries are finitely supported (all lotteries used by the book are). The
hypothesis "U excludes the constant function" is read as "no member of `U` is constant on
`C*`", and the separation needs the extra hypothesis that no two members of `U` are positive
affine transformations of each other (see `ORImplementation.VirtualSPE`).
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

/-! ### Example 191.2: Solomon's predicament, SPE implementation -/

/-- The histories of Figure 191.1: `[]`, `[his]`, `[mine]`, `[mine, hers]`, `[mine, mine]`
(`true` = "mine"). -/
def solHistories : Set (List Bool) :=
  {h | h.length ≤ 2 ∧ (h.length = 2 → h.head? = some true)}

/-- The game form `⟨N, H, P⟩` of Figure 191.1 (O&R, p. 191): player `1` (index `0`) moves at
`[]`, player `2` (index `1`) after `[mine]`. -/
def solForm : ExtensiveGameForm (Fin 2) Bool where
  H := solHistories
  nil_mem := by simp [solHistories]
  mem_of_append_mem h h' hh := by
    obtain ⟨h1, h2⟩ := hh
    rw [List.length_append] at h1 h2
    refine ⟨by omega, fun hl => ?_⟩
    have h0 : h' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simpa using h2 (by simpa using hl)
  player h := if h = [] then 0 else 1

/-- The outcomes of Figure 191.1: `[his] ↦ (2, 0, 0)`, `[mine, hers] ↦ (1, 0, 0)`,
`[mine, mine] ↦ (2, ε, M)`. -/
def solOutcome (ε M : ℝ) : ActionSeq Bool → FineOutcome
  | Sum.inl [false] => (2, 0, 0)
  | Sum.inl [true, false] => (1, 0, 0)
  | _ => (2, ε, M)

/-- The extensive game form with outcomes of Figure 191.1 (O&R, Example 191.2). -/
def solGameForm (ε M : ℝ) : ExtGameForm (Fin 2) Bool FineOutcome :=
  ⟨solForm, fun z => solOutcome ε M z.1⟩

theorem sol_mem_H {h : List Bool} : h ∈ solForm.H ↔ h.length ≤ 2 ∧
    (h.length = 2 → h.head? = some true) := Iff.rfl

/-- `[his]` is terminal. -/
theorem sol_term_his : solForm.IsFiniteTerminal [false] :=
  ⟨by simp [sol_mem_H], fun a ha => by simp [sol_mem_H] at ha⟩

/-- `[mine, b]` is terminal. -/
theorem sol_term_mine (b : Bool) : solForm.IsFiniteTerminal [true, b] :=
  ⟨by simp [sol_mem_H], fun a ha => by simp [sol_mem_H] at ha⟩

/-- `[]` is nonterminal. -/
theorem sol_nt_nil : solForm.IsNonterminal [] :=
  ⟨solForm.nil_mem, true, by simp [sol_mem_H]⟩

/-- `[mine]` is nonterminal. -/
theorem sol_nt_mine : solForm.IsNonterminal [true] :=
  ⟨by simp [sol_mem_H], false, by simp [sol_mem_H]⟩

/-- Every history of length one or two is in `H` after `[]` or `[mine]`. -/
theorem sol_mem_nil_append (a : Bool) : [] ++ [a] ∈ solForm.H := by simp [sol_mem_H]

theorem sol_mem_mine_append (a : Bool) : [true] ++ [a] ∈ solForm.H := by simp [sol_mem_H]

/-- The nonterminal histories of Figure 191.1 are `[]` and `[mine]`. -/
theorem sol_nonterminal_cases {h : List Bool} (hh : solForm.IsNonterminal h) :
    h = [] ∨ h = [true] := by
  obtain ⟨-, a, ha⟩ := hh
  rw [sol_mem_H] at ha
  obtain ⟨h1, h2⟩ := ha
  match h, h1, h2 with
  | [], _, _ => exact Or.inl rfl
  | [b], _, h2 => cases b <;> simp_all
  | _ :: _ :: _, h1, _ => simp at h1

/-- The terminal histories of Figure 191.1: `[his]`, `[mine, hers]`, `[mine, mine]`. -/
theorem sol_terminal_cases (z : solForm.Terminal) :
    z.1 = Sum.inl [false] ∨ z.1 = Sum.inl [true, false] ∨ z.1 = Sum.inl [true, true] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inr x =>
    exfalso
    have := hz 3
    simp [sol_mem_H, seqPrefix] at this
  | inl h =>
    obtain ⟨hH, hT⟩ := hz
    rw [sol_mem_H] at hH
    obtain ⟨h1, h2⟩ := hH
    match h, h1, h2, hT with
    | [], _, _, hT => exact absurd (sol_mem_nil_append true) (hT true)
    | [true], _, _, hT => exact absurd (sol_mem_mine_append false) (hT false)
    | [false], _, _, _ => exact Or.inl rfl
    | [true, false], _, _, _ => exact Or.inr (Or.inl rfl)
    | [true, true], _, _, _ => exact Or.inr (Or.inr rfl)
    | [false, _], _, h2, _ => simp at h2
    | _ :: _ :: _ :: _, h1, _, _ => simp at h1

/-- The induced game of Figure 191.1 at the profile in which `o` is the owner. -/
def solGame (vH vL ε M : ℝ) (o : Fin 2) : ExtensiveGame (Fin 2) Bool :=
  inducedExtGame (solGameForm ε M) (fineProfile vH vL o)
    (isPrefProfile_typeProfile (Θ := fun _ => Fin 2) _ _)

/-- The preferences of the induced game: payoffs `finePay` of the outcomes. -/
theorem solGame_pref (vH vL ε M : ℝ) (o i : Fin 2) (z z' : solForm.Terminal) :
    (solGame vH vL ε M o).pref i z z' ↔
      finePay vH vL i (solOutcome ε M z'.1) o ≤ finePay vH vL i (solOutcome ε M z.1) o :=
  Iff.rfl

/-- The terminal history `[his]`. -/
def solZhis : solForm.Terminal := ⟨Sum.inl [false], sol_term_his⟩

/-- The terminal history `[mine, b]`. -/
def solZmine (b : Bool) : solForm.Terminal := ⟨Sum.inl [true, b], sol_term_mine b⟩

/-- The terminal history reached from `[mine, b]`. -/
theorem sol_outcomeFrom_mine (s : Profile solForm.Strategy) (b : Bool) :
    solForm.outcomeFrom s [true, b] (sol_term_mine b).1 = solZmine b :=
  solForm.outcomeFrom_of_isFiniteTerminal s (sol_term_mine b)

/-- The terminal history reached from `[his]`. -/
theorem sol_outcomeFrom_his (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [false] sol_term_his.1 = solZhis :=
  solForm.outcomeFrom_of_isFiniteTerminal s sol_term_his

/-- The terminal history reached from `[mine]` is `[mine, s₂(mine)]`. -/
theorem sol_outcomeFrom_mineNode (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [true] sol_nt_mine.1 = solZmine (solForm.act s [true] sol_nt_mine) := by
  rw [solForm.outcomeFrom_eq_append_act s sol_nt_mine]
  exact sol_outcomeFrom_mine s _

/-- The terminal history reached from `[]`. -/
theorem sol_outcomeFrom_nil (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [] solForm.nil_mem =
      if solForm.act s [] sol_nt_nil then solZmine (solForm.act s [true] sol_nt_mine)
      else solZhis := by
  rw [solForm.outcomeFrom_eq_append_act s sol_nt_nil]
  obtain ⟨b, hb⟩ : ∃ b, solForm.act s [] sol_nt_nil = b := ⟨_, rfl⟩
  have e := solForm.outcomeFrom_congr s (show [] ++ [solForm.act s [] sol_nt_nil] = [] ++ [b]
    by rw [hb]) (solForm.act_mem s [] sol_nt_nil) (sol_mem_nil_append b)
  rw [e, hb]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact sol_outcomeFrom_his s
  · simp only [ite_true]
    exact sol_outcomeFrom_mineNode s

/-- The players are never indifferent between distinct terminal histories of Figure 191.1. -/
theorem sol_no_indiff {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH) (hε : 0 < ε)
    (o i : Fin 2) (z z' : solForm.Terminal) (h1 : (solGame vH vL ε M o).pref i z z')
    (h2 : (solGame vH vL ε M o).pref i z' z) : z = z' := by
  rw [solGame_pref] at h1 h2
  obtain ⟨z, hz⟩ := z
  obtain ⟨z', hz'⟩ := z'
  have c1 := sol_terminal_cases ⟨z, hz⟩
  have c2 := sol_terminal_cases ⟨z', hz'⟩
  apply Subtype.ext
  simp only at c1 c2 h1 h2 ⊢
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    first
    | rfl
    | (fin_cases o <;> fin_cases i <;> simp [solOutcome, finePay] at h1 h2 <;> linarith)

/-- The SPE outcome of Figure 191.1: `[mine, hers]` when player `1` is the owner, `[his]` when
player `2` is. -/
theorem sol_spe_outcome {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) (o : Fin 2) (s : Profile solForm.Strategy)
    (hs : (solGame vH vL ε M o).IsSubgamePerfect s) :
    solForm.outcome s = if o = 0 then solZmine false else solZhis := by
  have hd := hs.noProfitableOneDeviation
  have d1 := hd [true] sol_nt_mine
  have d0 := hd [] sol_nt_nil
  have hp1 : (solGame vH vL ε M o).form.player [true] = 1 := rfl
  have hp0 : (solGame vH vL ε M o).form.player [] = 0 := rfl
  rw [hp1] at d1
  rw [hp0] at d0
  have e1 : ∀ b, (solGame vH vL ε M o).form.outcomeFrom s ([true] ++ [b])
      (sol_mem_mine_append b) = solZmine b := fun b => sol_outcomeFrom_mine s b
  have e0 : (solGame vH vL ε M o).form.outcomeFrom s ([] ++ [false]) (sol_mem_nil_append false)
      = solZhis := sol_outcomeFrom_his s
  have e0' : (solGame vH vL ε M o).form.outcomeFrom s ([] ++ [true]) (sol_mem_nil_append true)
      = solZmine (solForm.act s [true] sol_nt_mine) := sol_outcomeFrom_mineNode s
  have m1 := sol_outcomeFrom_mineNode s
  have m0 := sol_outcomeFrom_nil s
  change solForm.outcomeFrom s [] solForm.nil_mem = _
  rw [m0]
  have da := d1 false (sol_mem_mine_append false)
  have db := d1 true (sol_mem_mine_append true)
  have dc := d0 false (sol_mem_nil_append false)
  have dd := d0 true (sol_mem_nil_append true)
  rw [e1] at da db
  rw [e0] at dc
  rw [e0'] at dd
  change (solGame vH vL ε M o).pref 1 (solForm.outcomeFrom s [true] sol_nt_mine.1) _ at da db
  change (solGame vH vL ε M o).pref 0 (solForm.outcomeFrom s [] solForm.nil_mem) _ at dc dd
  rw [m1] at da db
  rw [m0] at dc dd
  rw [solGame_pref] at da db dc dd
  cases h1 : solForm.act s [true] sol_nt_mine <;> cases h0 : solForm.act s [] sol_nt_nil <;>
    rw [h1] at da db <;> simp only [h0, h1, ite_true, ite_false, Bool.false_eq_true] at dc dd ⊢ <;>
    fin_cases o <;>
    simp [solOutcome, finePay, solZmine, solZhis] at da db dc dd ⊢ <;> linarith

/-- **Example 191.2** (Solomon's predicament; O&R, pp. 191-192), the equilibria. For
`0 < v_L < M < v_H` and `ε > 0`, the game of Figure 191.1 has a unique subgame perfect
equilibrium at each profile, with outcome `[mine, hers]` (outcome `(1, 0, 0)`) when player `1`
is the owner and `[his]` (outcome `(2, 0, 0)`) when player `2` is. -/
theorem example_191_2_spe {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) (o : Fin 2) :
    ∃! s, (solGame vH vL ε M o).IsSubgamePerfect s ∧
      solForm.outcome s = if o = 0 then solZmine false else solZhis := by
  have hF : (solGame vH vL ε M o).form.IsFinite := by
    rw [ExtensiveGameForm.isFinite_iff]
    refine (Set.toFinite ({[], [false], [true], [true, false], [true, true]} :
      Set (List Bool))).subset fun h hh => ?_
    change h ∈ solForm.H at hh
    rw [sol_mem_H] at hh
    obtain ⟨h1, h2⟩ := hh
    match h, h1, h2 with
    | [], _, _ => simp
    | [a], _, _ => cases a <;> simp
    | [a, b], _, h2 => cases a <;> cases b <;> simp_all
    | _ :: _ :: _ :: _, h1, _ => simp at h1
  obtain ⟨s, hs, hu⟩ := (solGame vH vL ε M o).claim_6_2_k hF
    (sol_no_indiff hL hLM hMH hε o)
  exact ⟨s, ⟨hs, sol_spe_outcome hL hLM hMH hε o s hs⟩, fun t ht => hu t ht.1⟩

/-- **Example 191.2** (Solomon's predicament; O&R, pp. 191-192). For `0 < v_L < M < v_H` and
`ε > 0`, the extensive game form of Figure 191.1 SPE-implements the choice function of Example
190.1 (`f(≿) = (1, 0, 0)`, `f(≿') = (2, 0, 0)`) on `P = {≿, ≿'}`. -/
theorem example_191_2 {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) :
    ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) ∧
      ExtSImplementable.{0, 0, 0} spe (fun _ => Set.univ) (fineP vH vL) (fineRule vH vL) := by
  have hLH : vL < vH := hLM.trans hMH
  have key : ∀ o : Fin 2, (solGameForm ε M).outcome '' speSet (solGameForm ε M)
      (fineProfile vH vL o) = {if o = 0 then ((1, 0, 0) : FineOutcome) else (2, 0, 0)} := by
    intro o
    obtain ⟨s, ⟨hs, ho⟩, -⟩ := example_191_2_spe hL hLM hMH hε o
    have hp : IsPrefProfile (fineProfile vH vL o) :=
      isPrefProfile_typeProfile (Θ := fun _ => Fin 2) _ _
    ext c
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_speSet_iff _ hp z).1 hz
      have := sol_spe_outcome hL hLM hMH hε o t ht
      change solOutcome ε M (solForm.outcome t).1 = _
      rw [this]
      fin_cases o <;> rfl
    · rintro rfl
      refine ⟨solForm.outcome s, (mem_speSet_iff _ hp _).2 ⟨s, hs, rfl⟩, ?_⟩
      change solOutcome ε M (solForm.outcome s).1 = _
      rw [ho]
      fin_cases o <;> rfl
  have hI : ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) := by
    intro p hp
    rcases hp with rfl | hp
    · change (solGameForm ε M).outcome '' speSet _ _ = _
      rw [key 0, fineRule_zero hLH]
      rfl
    · obtain rfl := Set.mem_singleton_iff.1 hp
      change (solGameForm ε M).outcome '' speSet _ _ = _
      rw [key 1, fineRule_one hLH]
      rfl
  exact ⟨hI, Bool, solGameForm ε M, Set.mem_univ _, hI⟩

/-- **Example 191.2** (O&R, pp. 191-192), the contrast drawn in §10.4-§10.5: Solomon's original
rule (Example 186.3, outcomes without fines) is not Nash-implementable, while the rule with fines
of Example 190.1 is SPE-implemented by the two-stage form of Figure 191.1. -/
theorem example_191_2_contrast {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) :
    ¬IsNashImplementable.{0, 0, w} solomonP solomonRule ∧
      ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) :=
  ⟨example_186_3.2.2.2.2.2, (example_191_2 hL hLM hMH hε).1⟩

/-! ### Lotteries and fines (192.1) -/

/-- A *lottery* over the set `C*` of deterministic consequences (O&R, p. 192): a finitely
supported probability distribution, i.e. a nonnegative `X →₀ ℝ` of total mass one. -/
structure Lottery (X : Type v) where
  /-- The probabilities. -/
  dist : X →₀ ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ dist x
  /-- The total mass is one. -/
  mass : Finsupp.linearCombination ℝ (fun _ : X => (1 : ℝ)) dist = 1

namespace Lottery

variable {X : Type v}

/-- The expected payoff `E_L u = Σ_c L(c) u(c)` (O&R write `u(L)`). -/
noncomputable def expect (L : Lottery X) (u : X → ℝ) : ℝ := Finsupp.linearCombination ℝ u L.dist

/-- The expectation as a finite sum over the support. -/
theorem expect_eq_sum (L : Lottery X) (u : X → ℝ) :
    L.expect u = ∑ x ∈ L.dist.support, L.dist x * u x := by
  simp only [expect, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- Expected payoff is affine in the payoff function: `E_L (α u + β) = α E_L u + β`. -/
theorem expect_affine (L : Lottery X) (u : X → ℝ) (α β : ℝ) :
    L.expect (fun x => α * u x + β) = α * L.expect u + β := by
  have hm := L.mass
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one] at hm
  rw [expect_eq_sum, expect_eq_sum, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hm, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Adding a constant to the payoff function adds it to the expected payoff. -/
theorem expect_add_const (L : Lottery X) (u : X → ℝ) (β : ℝ) :
    L.expect (fun x => u x + β) = L.expect u + β := by
  simpa using L.expect_affine u 1 β

/-- The degenerate lottery `[c]` that yields `c` with probability one. -/
noncomputable def pure (c : X) : Lottery X where
  dist := Finsupp.single c 1
  nonneg x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  mass := by simp

/-- `E_[c] u = u(c)`. -/
theorem expect_pure (c : X) (u : X → ℝ) : (pure c).expect u = u c := by
  simp [expect, pure]

/-- The compound lottery `Σ_{k ∈ s} w_k L_k` (weights nonnegative, summing to one). -/
noncomputable def mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) : Lottery X where
  dist := ∑ k ∈ s, w k • (L k).dist
  nonneg x := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun k hk => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hw k hk) ((L k).nonneg x)
  mass := by
    rw [map_sum]
    simp only [map_smul, (L _).mass, smul_eq_mul, mul_one]
    exact h1

/-- The expected payoff of a compound lottery: `E_{Σ w_k L_k} u = Σ w_k E_{L_k} u`. -/
theorem expect_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) (u : X → ℝ) :
    (mix s w L hw h1).expect u = ∑ k ∈ s, w k * (L k).expect u := by
  simp only [expect, mix, map_sum, map_smul, smul_eq_mul]

/-- The probability of `c` under a compound lottery. -/
theorem dist_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) (c : X) :
    (mix s w L hw h1).dist c = ∑ k ∈ s, w k * (L k).dist c := by
  simp only [mix, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The probability of `c` under `[c]` is one. -/
theorem dist_pure_self (c : X) : (pure c).dist c = 1 := by
  simp [pure]

/-- A lottery on at most three points `x, a, b` with nonnegative weights summing to one. -/
noncomputable def three (x a b : X) (w₁ w₂ w₃ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hs : w₁ + w₂ + w₃ = 1) : Lottery X :=
  mix Finset.univ ![w₁, w₂, w₃] ![pure x, pure a, pure b]
    (fun k _ => by fin_cases k <;> simpa) (by simpa [Fin.sum_univ_three] using hs)

/-- The expected payoff of a three-point lottery. -/
theorem expect_three (x a b : X) (w₁ w₂ w₃ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hs : w₁ + w₂ + w₃ = 1) (u : X → ℝ) :
    (three x a b w₁ w₂ w₃ h₁ h₂ h₃ hs).expect u = w₁ * u x + w₂ * u a + w₃ * u b := by
  simp [three, expect_mix, Fin.sum_univ_three, expect_pure]

end Lottery

/-- An outcome `(L, m)` of (192.1): a lottery `L` over `C*` and a profile `m ∈ ℝᴺ` of fines
(`mᵢ` is paid by player `i` and not transferred). -/
abbrev LFOutcome (N : Type u) (X : Type v) : Type (max u v) := Lottery X × (N → ℝ)

variable {N : Type u} {X : Type v}

/-- Player `i`'s payoff `E_L uᵢ − mᵢ` from the outcome `(L, m)` (O&R, p. 192). -/
noncomputable def lfPay (ui : X → ℝ) (i : N) (c : LFOutcome N X) : ℝ := c.1.expect ui - c.2 i

/-- The preference profile over `C` (192.1) induced by the profile `(uᵢ)` of payoff functions
on `C*`: `(L, m) ≿ᵢ (L', m')` iff `E_L uᵢ − mᵢ ≥ E_{L'} uᵢ − m'ᵢ`. -/
noncomputable def lfProfile (u : N → X → ℝ) : PrefProfile N (LFOutcome N X) :=
  typeProfile (Θ := fun _ => X → ℝ) (fun i c ui => lfPay ui i c) u

/-- Induced profiles are preference profiles. -/
theorem isPrefProfile_lfProfile (u : N → X → ℝ) : IsPrefProfile (lfProfile u) :=
  isPrefProfile_typeProfile (Θ := fun _ => X → ℝ) _ _

/-- The induced preferences, unfolded. -/
theorem lfProfile_iff (u : N → X → ℝ) (i : N) (c c' : LFOutcome N X) :
    lfProfile u i c c' ↔ lfPay (u i) i c' ≤ lfPay (u i) i c :=
  Iff.rfl

/-- Adding a constant to each payoff function does not change the induced preferences on `C`:
the identification of preference profiles with payoff profiles is not injective. -/
theorem lfProfile_add_const (u : N → X → ℝ) (β : N → ℝ) :
    lfProfile (fun j x => u j x + β j) = lfProfile u := by
  funext i c c'
  apply propext
  rw [lfProfile_iff, lfProfile_iff]
  simp only [lfPay, Lottery.expect_add_const]
  constructor <;> intro h <;> linarith

/-- **Claim** (O&R, §10.5, p. 192; definition (192.1)). With `C` the set of pairs `(L, m)` of a
lottery over `C*` and fines, the profile `(uᵢ)` of payoff functions on `C*` induces a preference
profile on `C` in which player `i`'s preference is represented by `E_L uᵢ − mᵢ`. Different payoff
profiles may induce the same preferences (`uᵢ` and `uᵢ + 1`), so identifying a preference
profile with a payoff profile is not injective. -/
theorem claim_10_5_a (u : N → X → ℝ) :
    IsPrefProfile (lfProfile u) ∧
      (∀ i, Represents (fun c => lfPay (u i) i c) (lfProfile u i)) ∧
      lfProfile (fun j x => u j x + 1) = lfProfile u := by
  refine ⟨isPrefProfile_lfProfile u, fun i c c' => Iff.rfl, ?_⟩
  simpa using lfProfile_add_const u fun _ => 1

/-- The identification is not injective whenever there is a player and a consequence. -/
theorem lfProfile_not_injective [Nonempty N] [Nonempty X] :
    ¬Injective (lfProfile : (N → X → ℝ) → PrefProfile N (LFOutcome N X)) := by
  intro h
  have e := h (claim_10_5_a (N := N) (X := X) (fun _ _ => 0)).2.2
  have := congrFun (congrFun e (Classical.arbitrary N)) (Classical.arbitrary X)
  norm_num at this

/-! ### Virtual SPE implementation (p. 192) -/

/-- The set `P = Uᴺ` of payoff profiles with every component in `U` (O&R, p. 192). -/
def profileSet (U : Set (X → ℝ)) : Set (N → X → ℝ) := {u | ∀ i, u i ∈ U}

/-- The extensive game form `Γ` (with outcomes in `C`, (192.1)) has, at the payoff profile `u`,
a unique subgame perfect equilibrium, and in it the outcome assigns probability at least
`1 − ε` to the consequence `c`. -/
def IsVirtualSPEOutcome {A : Type w} (Γ : ExtGameForm N A (LFOutcome N X)) (u : N → X → ℝ)
    (c : X) (ε : ℝ) : Prop :=
  ∃ s : Profile Γ.form.Strategy,
    (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect s ∧
      (∀ t, (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect t →
        t = s) ∧
      1 - ε ≤ (Γ.outcome (Γ.form.outcome s)).1.dist c

/-- `f : P → C*` is *virtually SPE-implementable* (O&R, p. 192): for every `ε > 0` there is an
extensive game form with perfect information (with consequences in `C`, (192.1)) such that for
every profile `u ∈ P = Uᴺ` the game `⟨Γ, u⟩` has a unique subgame perfect equilibrium, whose
outcome is `f(u)` with probability at least `1 − ε`. Action types live in `Type (max u v)`. -/
def VirtuallySPEImplementable (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) : Prop :=
  ∀ ε > 0, ∃ (A : Type (max u v)) (Γ : ExtGameForm N A (LFOutcome N X)),
    ∀ u ∈ profileSet (N := N) U, IsVirtualSPEOutcome Γ u (f u) ε

/-- **Claim** (O&R, §10.5, p. 192; definition of virtual SPE implementation), unfolded. -/
theorem claim_10_5_b (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) :
    VirtuallySPEImplementable U f ↔
      ∀ ε > 0, ∃ (A : Type (max u v)) (Γ : ExtGameForm N A (LFOutcome N X)),
        ∀ u, (∀ i, u i ∈ U) → ∃ s : Profile Γ.form.Strategy,
          (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect s ∧
          (∀ t, (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect t
            → t = s) ∧
          1 - ε ≤ (Γ.outcome (Γ.form.outcome s)).1.dist (f u) :=
  Iff.rfl

/-! ### Separating lotteries (p. 193) -/

/-- `v` is constant on `C*`. -/
def IsConstantOn (v : X → ℝ) : Prop := ∀ x y, v x = v y

/-- `v'` is a positive affine transformation of `v`: `v' = α v + β` with `α > 0`. -/
def IsPosAffine (v v' : X → ℝ) : Prop := ∃ α > 0, ∃ β : ℝ, ∀ x, v' x = α * v x + β

/-- The arithmetic core of the separation step: if `v_b < v_a`, `w_a − w_b = α (v_a − v_b)` with
`α ≥ 0` and `w_x − w_b ≠ α (v_x − v_b)`, some lottery on `x, a, b` is better than the uniform one
under `v` and worse under `w`. -/
theorem sep_arith (vx va vb wx wa wb α : ℝ) (hab : vb < va) (hα : 0 ≤ α)
    (ha : wa = wb + α * (va - vb)) (he : wx - wb - α * (vx - vb) ≠ 0) :
    ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      1 / 3 * vx + 1 / 3 * va + 1 / 3 * vb < w₁ * vx + w₂ * va + w₃ * vb ∧
      w₁ * wx + w₂ * wa + w₃ * wb < 1 / 3 * wx + 1 / 3 * wa + 1 / 3 * wb := by
  generalize hE : wx - wb - α * (vx - vb) = e at he
  have hwx : wx = wb + α * (vx - vb) + e := by linarith
  subst hwx ha
  have he2 : 0 < e ^ 2 := by positivity
  obtain ⟨η, hη, hηp⟩ : ∃ η, (α + 1) * η = e ^ 2 ∧ 0 < η :=
    ⟨e ^ 2 / (α + 1), by field_simp, by positivity⟩
  have hΔ : va - vb ≠ 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q * (va - vb) = η + e * (vx - vb) :=
    ⟨(η + e * (vx - vb)) / (va - vb), by field_simp⟩
  obtain ⟨t, ht0, h1, h2, h3⟩ : ∃ t : ℝ, 0 < t ∧ t * |e| ≤ 1 / 3 ∧ t * |q| ≤ 1 / 3 ∧
      t * |q - e| ≤ 1 / 3 := by
    have hS : 0 < 1 + |e| + |q| := by positivity
    refine ⟨1 / (3 * (1 + |e| + |q|)), by positivity, ?_, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    · linarith [abs_nonneg q]
    · linarith [abs_nonneg e]
    · linarith [abs_sub q e]
  refine ⟨1 / 3 - t * e, 1 / 3 + t * q, 1 / 3 - t * (q - e), ?_, ?_, ?_, by ring, ?_, ?_⟩
  · nlinarith [le_abs_self e]
  · nlinarith [neg_abs_le q]
  · nlinarith [le_abs_self (q - e)]
  · have key : (1 / 3 - t * e) * vx + (1 / 3 + t * q) * va + (1 / 3 - t * (q - e)) * vb -
        (1 / 3 * vx + 1 / 3 * va + 1 / 3 * vb) = t * η := by linear_combination t * hq
    have : 0 < t * η := mul_pos ht0 hηp
    linarith
  · have key : (1 / 3 - t * e) * (wb + α * (vx - vb) + e) + (1 / 3 + t * q) *
        (wb + α * (va - vb)) + (1 / 3 - t * (q - e)) * wb -
        (1 / 3 * (wb + α * (vx - vb) + e) + 1 / 3 * (wb + α * (va - vb)) + 1 / 3 * wb) =
        -(t * η) := by linear_combination t * α * hq + t * hη
    have : 0 < t * η := mul_pos ht0 hηp
    linarith

/-- **Claim** (O&R, §10.5, p. 193), corrected. If `v` and `v'` are not constant on `C*` and `v'`
is not a positive affine transformation of `v`, there are lotteries `L, L'` with
`v(L) > v(L')` and `v'(L') > v'(L)` (lotteries on at most three consequences suffice). The book
asks only that `v ≠ v'` (`claim_10_5_c_printed_false`). -/
theorem claim_10_5_c {v v' : X → ℝ} (hv : ¬IsConstantOn v) (hv' : ¬IsConstantOn v')
    (hvv : ¬IsPosAffine v v') :
    ∃ L L' : Lottery X, L'.expect v < L.expect v ∧ L.expect v' < L'.expect v' := by
  obtain ⟨a, b, hab⟩ : ∃ a b, v b < v a := by
    by_contra hc
    push Not at hc
    exact hv fun x y => le_antisymm (hc x y) (hc y x)
  by_cases hd : v' a < v' b
  · exact ⟨Lottery.pure a, Lottery.pure b, by simpa [Lottery.expect_pure] using hab,
      by simpa [Lottery.expect_pure] using hd⟩
  push Not at hd
  have hΔ : 0 < v a - v b := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α, α * (v a - v b) = v' a - v' b :=
    ⟨(v' a - v' b) / (v a - v b), by field_simp⟩
  have hα0 : 0 ≤ α := by
    by_contra h
    push Not at h
    have : α * (v a - v b) < 0 := mul_neg_of_neg_of_pos h hΔ
    linarith
  obtain ⟨x, hx⟩ : ∃ x, v' x - v' b - α * (v x - v b) ≠ 0 := by
    by_contra hc
    push Not at hc
    rcases hα0.lt_or_eq with hpos | hzero
    · exact hvv ⟨α, hpos, v' b - α * v b, fun y => by linarith [hc y]⟩
    · exact hv' fun y z => by
        have h1 := hc y
        have h2 := hc z
        rw [← hzero] at h1 h2
        linarith
  obtain ⟨w₁, w₂, w₃, h₁, h₂, h₃, hs, hv1, hv2⟩ :=
    sep_arith (v x) (v a) (v b) (v' x) (v' a) (v' b) α hab hα0 (by linarith) hx
  have th : (0 : ℝ) ≤ 1 / 3 := by norm_num
  refine ⟨Lottery.three x a b w₁ w₂ w₃ h₁ h₂ h₃ hs,
    Lottery.three x a b _ _ _ th th th (by norm_num), ?_, ?_⟩ <;>
    rw [Lottery.expect_three, Lottery.expect_three] <;> assumption

/-- **Claim** (O&R, §10.5, p. 193), as printed: FALSE. For distinct nonconstant payoff
functions `v` and `v' = v + 1` on `C* = {false, true}` there are no lotteries `L, L'` with
`v(L) > v(L')` and `v'(L') > v'(L)`. -/
theorem claim_10_5_c_printed_false :
    ∃ v v' : Bool → ℝ, v ≠ v' ∧ ¬IsConstantOn v ∧ ¬IsConstantOn v' ∧
      ¬∃ L L' : Lottery Bool, L'.expect v < L.expect v ∧ L.expect v' < L'.expect v' := by
  refine ⟨fun b => if b then 1 else 0, fun b => (if b then 1 else 0) + 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h true
    norm_num at this
  · intro h
    have := h true false
    norm_num at this
  · intro h
    have := h true false
    norm_num at this
  · rintro ⟨L, L', h1, h2⟩
    rw [Lottery.expect_add_const, Lottery.expect_add_const] at h2
    linarith

/-! ### The lottery `L*` (p. 193) -/

/-- A family of separating lotteries for `U`: for distinct `v, v' ∈ U`, the pair
`(L(v, v'), L'(v, v')) = sep v v'` satisfies `v(L) > v(L')` and `v'(L') > v'(L)`. -/
def IsSeparating (U : Set (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) : Prop :=
  ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' →
    (sep v v').2.expect v < (sep v v').1.expect v ∧ (sep v v').1.expect v' < (sep v v').2.expect v'

/-- Under the corrected hypotheses (no member of `U` constant on `C*`, no two distinct members
positive affine transformations of each other) a separating family exists (`claim_10_5_c`). -/
theorem exists_isSeparating [Nonempty X] (U : Set (X → ℝ)) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') :
    ∃ sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X, IsSeparating U sep := by
  classical
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun v v' => if h : ∃ L L' : Lottery X, L'.expect v < L.expect v ∧
      L.expect v' < L'.expect v' then (h.choose, h.choose_spec.choose)
      else (Lottery.pure x₀, Lottery.pure x₀), ?_⟩
  intro v hv v' hv' hne
  have h := claim_10_5_c (hc v hv) (hc v' hv') (ha v hv v' hv' hne)
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

open Classical in
/-- `L*(u, v, v')` (O&R, p. 193): the member of `{L(v, v'), L'(v, v')}` preferred by `u`; ties
are broken in favour of `L(v, v')` (the book leaves ties open). -/
noncomputable def Lstar (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (u v v' : X → ℝ) :
    Lottery X :=
  if (sep v v').2.expect u ≤ (sep v v').1.expect u then (sep v v').1 else (sep v v').2

/-- `u(L*(u, v, v')) = max{u(L(v, v')), u(L'(v, v'))}`. -/
theorem expect_Lstar_self (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (u v v' : X → ℝ) :
    (Lstar sep u v v').expect u = max ((sep v v').1.expect u) ((sep v v').2.expect u) := by
  unfold Lstar
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.mp h))).symm

/-- **Claim** (O&R, §10.5, p. 193). `u(L*(u, v, v')) = max{u(L), u(L')} ≥ u(L*(u', v, v'))` for
every `u'`, and, for a separating family and distinct `u, u' ∈ U`,
`u(L*(u, u, u')) > u(L*(u', u, u'))`. -/
theorem claim_10_5_d (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (U : Set (X → ℝ))
    (hsep : IsSeparating U sep) :
    (∀ u v v' : X → ℝ,
      (Lstar sep u v v').expect u = max ((sep v v').1.expect u) ((sep v v').2.expect u)) ∧
    (∀ u u' v v' : X → ℝ, (Lstar sep u' v v').expect u ≤ (Lstar sep u v v').expect u) ∧
    ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → (Lstar sep u' u u').expect u < (Lstar sep u u u').expect u := by
  refine ⟨expect_Lstar_self sep, fun u u' v v' => ?_, fun u hu u' hu' hne => ?_⟩
  · rw [expect_Lstar_self]
    unfold Lstar
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · obtain ⟨h1, h2⟩ := hsep u hu u' hu' hne
    have e1 : Lstar sep u u u' = (sep u u').1 := by
      unfold Lstar; simp only [h1.le, ↓reduceIte]
    have e2 : Lstar sep u' u u' = (sep u u').2 := by
      unfold Lstar; simp only [not_le.mpr h2, ↓reduceIte]
    rw [e1, e2]
    exact h1

end OR.Implementation
