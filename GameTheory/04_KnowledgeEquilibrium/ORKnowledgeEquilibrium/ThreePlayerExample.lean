/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORKnowledgeEquilibrium.SolutionConcepts

/-!
# The three-player example of Figure 79.1 (O&R §5.4, pp. 78-80)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.4, Figure 79.1 and its
discussion: Proposition 78.1 has no analogue with more than two players.

Encoding. Players `0, 1, 2` are O&R's players 1, 2, 3; every action set is `Bool`, with
`true` = `U` (player 1), `L` (player 2), `A` (player 3) and `false` = `D`, `R`, `B`. The
states `α, β, γ, δ, ε, ξ` are `0, …, 5 : Fin 6`.

* **The data** (claim 5.4 (h)): `fig79Game` (from the literal table `fig79Table`), `fig79Prior`,
  `fig79Act`, `fig79Info`, and `fig79Model`, whose beliefs are derived from the common prior
  (Batch 5's `EpistemicModel.ofPrior`).
* **The conditions of Proposition 78.1 at `δ`** in their `n`-player form
  (`claim_5_4_m_conditions`), with the book's verifications `claim_5_4_i_fig79`,
  `claim_5_4_j`, `claim_5_4_k`, `claim_5_4_l`, `claim_5_4_m`; every player is rational in
  every state (`fig79_isRational`).
* **No Nash equilibrium** (claim 5.4 (n)): the beliefs about player 3 differ (`1/3` vs `2/3`);
  with `D` and `L`, player 3's `q` gives an equilibrium iff `2/5 ≤ q ≤ 3/5`
  (`claim_5_4_n_thresholds`, `fig79_isMixedNE_iff`), so neither belief does (`claim_5_4_n`).
* **Why** (claim 5.4 (o)): `δ ∉ K₁(K₂({ω : μ₁(ω) = μ₁(δ)}))` (`claim_5_4_o`).
* **Agreement** (claim 5.4 (q)): common knowledge of beliefs about a third player plus a common
  prior forces them to agree (`claim_5_4_q`, through Batch 4's `agreement`).
* **Aumann–Brandenburger** (claim 5.4 (p)): false as printed in the model of §5.4, where a
  player need not know his own action (`claim_5_4_p_printed_false`, a two-state three-player
  counterexample); true when players know their own actions and every player has an opponent
  (`claim_5_4_p`, with the independence lemma `ab_independence` and the `n`-player bridge
  `expectedPayoff_update_degenerate_eq_sum` between OR2's expected payoffs and OR3's
  `beliefValue`).
* **Non-degenerate instances** with genuinely mixed beliefs: the four-state Matching Pennies
  model `penniesModel` (each player knows only his own action) for Propositions 78.1 and 80.1
  and Exercise 81.1 (`proposition_78_1_instance_pennies`, `proposition_80_1_instance_pennies`,
  `exercise_81_1_instance_pennies`), and a three-player eight-state model for claim 5.4 (p)
  (`claim_5_4_p_instance_three`).

Departures: player 3's belief is `(D, L)` in every state but `α`, not only in `γ, δ, ε`; the
Aumann–Brandenburger theorem needs the hypothesis that each player knows his own action
(and at least two players for the equilibrium part).
-/

namespace OR.KnowledgeEquilibrium

/-! ### Generic facts about beliefs derived from a prior -/

/-- Two probability mass functions with the same real values are equal. -/
theorem pmf_ext_toReal {X : Type*} {p q : PMF X} (h : ∀ x, (p x).toReal = (q x).toReal) :
    p = q :=
  PMF.ext fun x => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x)
    (PMF.apply_ne_top q x)).mp (h x)

/-- The image of `ρ(· | C)` under `f` gives `x` the probability `ρ({ω : f(ω) = x} | C)`. -/
theorem condPMF_map_toReal {Ω X : Type*} [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (C : Set Ω) (hC : 0 < ∑ ω, C.indicator ρ ω) (f : Ω → X) (x : X) :
    ((condPMF ρ hρ C hC).map f x).toReal = priorCondProb ρ {ω | f ω = x} C := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ => by split_ifs <;> simp [PMF.apply_ne_top], priorCondProb,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hnn : 0 ≤ C.indicator ρ ω / ∑ ω', C.indicator ρ ω' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω) hC.le
  split_ifs with hx
  · rw [condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hω : ω ∈ C
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ {ω | f ω = x} ∩ C from
        ⟨hx.symm, hω⟩)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h => hω h.2]
  · rw [ENNReal.toReal_zero, Set.indicator_of_notMem fun h => hx h.1.symm, zero_div]

variable {ι Ω : Type*} {A : ι → Type*}

/-- A belief derived from a nonnegative prior is the image of `ρ(· | Pᵢ(ω))` under `a₋ᵢ`. -/
theorem EpistemicModel.IsBeliefFromPrior.eq_condPMF_map [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) :
    M.belief i ω = (condPMF ρ hρ (M.info i ω) (h.cell_pos hρ)).map
      fun ω' => StrategicGames.others (M.profile ω') i :=
  pmf_ext_toReal fun b => by rw [h b, condPMF_map_toReal]

/-- Under a belief derived from a prior, the marginal probability that player `k` chooses `x`
is `ρ({ω' : aₖ(ω') = x} | Pᵢ(ω))`. -/
theorem beliefMarginal_toReal_of_prior [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω} (h : M.IsBeliefFromPrior ρ i ω) (k : ι)
    (hki : k ≠ i) (x : A k) :
    (beliefMarginal (M.belief i ω) k hki x).toReal =
      priorCondProb ρ {ω' | M.act k ω' = x} (M.info i ω) := by
  rw [beliefMarginal, h.eq_condPMF_map hρ, PMF.map_comp]
  exact condPMF_map_toReal ρ hρ _ _ _ x

/-- Two beliefs derived from the same prior coincide when they give every `a₋ᵢ` the same
conditional probability. -/
theorem belief_eq_of_priorCondProb_eq [Fintype Ω] {ρ : Ω → ℝ} {M : EpistemicModel ι Ω A}
    {i : ι} {ω₁ ω₂ : Ω} (h₁ : M.IsBeliefFromPrior ρ i ω₁) (h₂ : M.IsBeliefFromPrior ρ i ω₂)
    (h : ∀ b, priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω₁) =
      priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω₂)) :
    M.belief i ω₁ = M.belief i ω₂ :=
  pmf_ext_toReal fun b => by rw [h₁ b, h₂ b, h b]

/-! ### The data of Figure 79.1 (claim 5.4 (h)) -/

/-- The payoff table of Figure 79.1 (O&R, p. 79): `fig79Table x y z` is the payoff vector
`(u₁, u₂, u₃)` when player 1 chooses the row `x` (`true` = `U`), player 2 the column `y`
(`true` = `L`) and player 3 the table `z` (`true` = `A`). -/
def fig79Table : Bool → Bool → Bool → Fin 3 → ℝ
  | true, true, true => ![2, 3, 0]
  | true, false, true => ![2, 0, 0]
  | false, true, true => ![0, 3, 0]
  | false, false, true => ![0, 0, 0]
  | true, true, false => ![0, 0, 0]
  | true, false, false => ![0, 2, 0]
  | false, true, false => ![3, 0, 0]
  | false, false, false => ![3, 2, 0]

/-- The three-player game of Figure 79.1 (O&R, p. 79). -/
def fig79Game : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := fig79Table (a 0) (a 1) (a 2) i

/-- Player 1's payoff: with `A` she gets `2` from `U` and `0` from `D`; with `B`, `0` and `3`;
it does not depend on player 2's action. -/
theorem fig79_payoff_zero (a : Fin 3 → Bool) :
    fig79Game.payoff 0 a = if a 2 then (if a 0 then 2 else 0) else (if a 0 then 0 else 3) := by
  change fig79Table (a 0) (a 1) (a 2) 0 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- Player 2's payoff: with `A` she gets `3` from `L` and `0` from `R`; with `B`, `0` and `2`;
it does not depend on player 1's action. -/
theorem fig79_payoff_one (a : Fin 3 → Bool) :
    fig79Game.payoff 1 a = if a 2 then (if a 1 then 3 else 0) else (if a 1 then 0 else 2) := by
  change fig79Table (a 0) (a 1) (a 2) 1 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- Player 3's payoff is always `0` (O&R, p. 78). -/
theorem fig79_payoff_two (a : Fin 3 → Bool) : fig79Game.payoff 2 a = 0 := by
  change fig79Table (a 0) (a 1) (a 2) 2 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- The prior of Figure 79.1: `(32, 16, 8, 4, 2, 1)/63` on `(α, β, γ, δ, ε, ξ)`. -/
noncomputable def fig79Prior : Fin 6 → ℝ :=
  fun ω => ![32, 16, 8, 4, 2, 1] ω / 63

/-- The action functions of Figure 79.1: player 1 chooses `U, D, D, D, D, D`, player 2 chooses
`L` everywhere and player 3 chooses `A, B, A, B, A, B`. -/
def fig79Act : (i : Fin 3) → Fin 6 → Bool :=
  ![![true, false, false, false, false, false], fun _ => true,
    ![true, false, true, false, true, false]]

/-- The information functions of Figure 79.1: player 1's partition is
`{{α}, {β, γ}, {δ, ε}, {ξ}}`, player 2's `{{α, β}, {γ, δ}, {ε, ξ}}`, player 3's the
singletons. -/
def fig79Info : Fin 3 → Fin 6 → Set (Fin 6) :=
  ![![{0}, {1, 2}, {1, 2}, {3, 4}, {3, 4}, {5}], ![{0, 1}, {0, 1}, {2, 3}, {2, 3}, {4, 5}, {4, 5}],
    fun ω => {ω}]

/-- The information functions of Figure 79.1 are partitional. -/
theorem fig79Info_partitional (i : Fin 3) : IsPartitional (fig79Info i) := by
  refine IsPartitional.of_p1_p2 (fun ω => ?_) (fun ω ω' h => ?_)
  · fin_cases i <;> fin_cases ω <;> simp [fig79Info]
  · fin_cases i <;> fin_cases ω <;> fin_cases ω' <;> simp [fig79Info] at h ⊢

/-- The prior is nonnegative. -/
theorem fig79Prior_nonneg (ω : Fin 6) : 0 ≤ fig79Prior ω := by
  fin_cases ω <;> simp [fig79Prior] <;> norm_num

/-- The prior is a probability vector. -/
theorem fig79Prior_sum : ∑ ω, fig79Prior ω = 1 := by
  simp [fig79Prior, Fin.sum_univ_six]
  norm_num

/-- Every cell of every partition has positive prior probability. -/
theorem fig79_cell_pos (i : Fin 3) (ω : Fin 6) :
    0 < ∑ ω', (fig79Info i ω).indicator fig79Prior ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [fig79Info, fig79Prior, Fin.sum_univ_six, Set.indicator_apply] <;> norm_num

/-- The epistemic model of Figure 79.1: the action and information functions of the table, and
beliefs derived from the common prior (O&R, p. 78). -/
noncomputable def fig79Model : EpistemicModel (Fin 3) (Fin 6) fun _ => Bool :=
  EpistemicModel.ofPrior fig79Info fig79Info_partitional fig79Act fig79Prior fig79Prior_nonneg
    fig79_cell_pos

/-- The beliefs of `fig79Model` are derived from the common prior. -/
theorem fig79Model_derived : fig79Model.IsDerivedFromPrior fig79Prior :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- **Claim** (O&R, §5.4, pp. 78-79, Figure 79.1). The data of the example: player 3's payoff
is always `0`; the information functions are partitional; the prior `(32, 16, 8, 4, 2, 1)/63`
is a probability vector giving every cell positive probability; and the beliefs of
`fig79Model` are derived from it. -/
theorem claim_5_4_h :
    (∀ a, fig79Game.payoff 2 a = 0) ∧ (∀ i, IsPartitional (fig79Info i)) ∧
      (∀ ω, 0 ≤ fig79Prior ω) ∧ ∑ ω, fig79Prior ω = 1 ∧
      (∀ i ω, 0 < ∑ ω', (fig79Info i ω).indicator fig79Prior ω') ∧
      fig79Model.IsDerivedFromPrior fig79Prior :=
  ⟨fig79_payoff_two, fig79Info_partitional, fig79Prior_nonneg, fig79Prior_sum, fig79_cell_pos,
    fig79Model_derived⟩

/-- The actions of `fig79Model` are those of the table. -/
@[simp]
theorem fig79Model_act (i : Fin 3) (ω : Fin 6) : fig79Model.act i ω = fig79Act i ω :=
  rfl

/-- The information functions of `fig79Model` are those of the table. -/
@[simp]
theorem fig79Model_info (i : Fin 3) (ω : Fin 6) : fig79Model.info i ω = fig79Info i ω :=
  rfl

/-- The profile `(a₂, a₃)` of player 1's opponents (`y` for player 2, `z` for player 3). -/
def fig79Opp0 (y z : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 0 :=
  fun j => if j.1 = 1 then y else z

/-- The profile `(a₁, a₃)` of player 2's opponents (`x` for player 1, `z` for player 3). -/
def fig79Opp1 (x z : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 1 :=
  fun j => if j.1 = 0 then x else z

/-- The profile `(a₁, a₂)` of player 3's opponents (`x` for player 1, `y` for player 2). -/
def fig79Opp2 (x y : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 2 :=
  fun j => if j.1 = 0 then x else y

/-- Every profile of player 1's opponents is some `fig79Opp0 y z`. -/
theorem fig79Opp0_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 0) :
    fig79Opp0 (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

/-- Every profile of player 2's opponents is some `fig79Opp1 x z`. -/
theorem fig79Opp1_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 1) :
    fig79Opp1 (b ⟨0, by decide⟩) (b ⟨2, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · rfl
  · exact absurd rfl hj
  · rfl

/-- Every profile of player 3's opponents is some `fig79Opp2 x y`. -/
theorem fig79Opp2_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 2) :
    fig79Opp2 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

/-- `a₋₁ = (y, z)` iff `a₂ = y` and `a₃ = z`. -/
theorem fig79_others_zero_eq_iff (a : Fin 3 → Bool) (y z : Bool) :
    StrategicGames.others a 0 = fig79Opp0 y z ↔ a 1 = y ∧ a 2 = z := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨1, by decide⟩, congrFun h ⟨2, by decide⟩⟩
  · rintro ⟨h1, h2⟩
    rw [← fig79Opp0_eta (StrategicGames.others a 0)]
    simp [h1, h2]

/-- `a₋₂ = (x, z)` iff `a₁ = x` and `a₃ = z`. -/
theorem fig79_others_one_eq_iff (a : Fin 3 → Bool) (x z : Bool) :
    StrategicGames.others a 1 = fig79Opp1 x z ↔ a 0 = x ∧ a 2 = z := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨2, by decide⟩⟩
  · rintro ⟨h0, h2⟩
    rw [← fig79Opp1_eta (StrategicGames.others a 1)]
    simp [h0, h2]

/-- `a₋₃ = (x, y)` iff `a₁ = x` and `a₂ = y`. -/
theorem fig79_others_two_eq_iff (a : Fin 3 → Bool) (x y : Bool) :
    StrategicGames.others a 2 = fig79Opp2 x y ↔ a 0 = x ∧ a 1 = y := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩
  · rintro ⟨h0, h1⟩
    rw [← fig79Opp2_eta (StrategicGames.others a 2)]
    simp [h0, h1]

/-! ### The beliefs (claims 5.4 (j), (k), (m)) -/

/-- Player 1's belief in `β, γ, δ, ε`: players 2 and 3 choose `(L, A)` with probability `1/3`
and `(L, B)` with probability `2/3`. -/
theorem fig79_belief_zero (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) (y z : Bool) :
    (fig79Model.belief 0 ω (fig79Opp0 y z)).toReal = if y then (if z then 1 / 3 else 2 / 3)
      else 0 := by
  rw [fig79Model_derived 0 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 0 = fig79Opp0 y z} =
      {ω' | fig79Act 1 ω' = y ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff]
  rw [hE]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;> cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act] <;> norm_num

/-- Player 1's belief in `ξ`: players 2 and 3 choose `(L, B)` for sure. -/
theorem fig79_belief_zero_xi (y z : Bool) :
    (fig79Model.belief 0 5 (fig79Opp0 y z)).toReal = if y ∧ z = false then 1 else 0 := by
  rw [fig79Model_derived 0 5]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 0 = fig79Opp0 y z} =
      {ω' | fig79Act 1 ω' = y ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff]
  rw [hE]
  cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act]

/-- Player 2's belief in `γ, δ, ε, ξ`: players 1 and 3 choose `(D, A)` with probability `2/3`
and `(D, B)` with probability `1/3`. -/
theorem fig79_belief_one (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) (x z : Bool) :
    (fig79Model.belief 1 ω (fig79Opp1 x z)).toReal = if x then 0
      else (if z then 2 / 3 else 1 / 3) := by
  rw [fig79Model_derived 1 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 1 = fig79Opp1 x z} =
      {ω' | fig79Act 0 ω' = x ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_one_eq_iff]
  rw [hE]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;> cases x <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act] <;> norm_num

/-- Player 3's belief in every state other than `α`: players 1 and 2 choose `(D, L)` for sure
(O&R state this for `γ, δ, ε`; it also holds in `β` and `ξ`). -/
theorem fig79_belief_two (ω : Fin 6) (hω : ω ≠ 0) (x y : Bool) :
    (fig79Model.belief 2 ω (fig79Opp2 x y)).toReal = if x = false ∧ y then 1 else 0 := by
  rw [fig79Model_derived 2 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 2 = fig79Opp2 x y} =
      {ω' | fig79Act 0 ω' = x ∧ fig79Act 1 ω' = y} := by
    ext ω'
    simp [fig79_others_two_eq_iff]
  rw [hE]
  fin_cases ω
  · exact absurd rfl hω
  all_goals cases x <;> cases y <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act]

/-- `fig79Opp2` is injective. -/
theorem fig79Opp2_eq_iff (x y x' y' : Bool) :
    fig79Opp2 x y = fig79Opp2 x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Player 3's belief in every state other than `α` is the point mass on `(D, L)`. -/
theorem fig79_belief_two_eq_pure (ω : Fin 6) (hω : ω ≠ 0) :
    fig79Model.belief 2 ω = PMF.pure (fig79Opp2 false true) := by
  refine pmf_ext_toReal fun b => ?_
  rw [← fig79Opp2_eta b, fig79_belief_two ω hω, PMF.pure_apply]
  generalize b ⟨0, by decide⟩ = x
  generalize b ⟨1, by decide⟩ = y
  cases x <;> cases y <;> simp [fig79Opp2_eq_iff]

/-! ### Rationality -/

/-- In Figure 79.1 every player is rational in every state (`aᵢ(ω)` is a best response to
`μᵢ(ω)`). -/
theorem fig79_isRational (i : Fin 3) (ω : Fin 6) : fig79Model.IsRational fig79Game i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived i ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived i ω)]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_zero, fig79_payoff_one, fig79_payoff_two] <;>
    norm_num

/-- Player 2's expected payoffs against her belief in `γ, δ, ε, ξ`: `L` gives `3 · 2/3 = 2`
and `R` gives `2 · 1/3 = 2/3`. -/
theorem fig79_value_one (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) :
    Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω) true = 2 ∧
      Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω) false = 2 / 3 := by
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 1 ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 1 ω)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_one] <;> norm_num

/-- Player 1's expected payoffs against her belief in `β, γ, δ, ε`: `U` gives `2 · 1/3 = 2/3`
and `D` gives `3 · 2/3 = 2`. -/
theorem fig79_value_zero (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) :
    Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω) true = 2 / 3 ∧
      Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω) false = 2 := by
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 0 ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 0 ω)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_zero] <;> norm_num

/-! ### The conditions of Proposition 78.1 at `δ` (claims 5.4 (i)-(m)) -/

/-- Player 1's belief is the same in `β, γ, δ, ε`. -/
theorem fig79_belief_zero_eq (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) :
    fig79Model.belief 0 ω = fig79Model.belief 0 3 :=
  pmf_ext_toReal fun b => by
    rw [← fig79Opp0_eta b, fig79_belief_zero ω hω, fig79_belief_zero 3 (by simp)]

/-- Player 2's belief is the same in `γ, δ, ε, ξ`. -/
theorem fig79_belief_one_eq (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) :
    fig79Model.belief 1 ω = fig79Model.belief 1 3 :=
  pmf_ext_toReal fun b => by
    rw [← fig79Opp1_eta b, fig79_belief_one ω hω, fig79_belief_one 3 (by simp)]

/-- Condition (a) of Proposition 78.1 for three players at `δ`: every player knows the belief
of every other player. -/
theorem fig79_knowsBelief : ∀ i j, j ≠ i → fig79Model.KnowsBelief i j 3 := by
  have hb2 : ∀ ω : Fin 6, ω ≠ 0 → fig79Model.belief 2 ω = fig79Model.belief 2 3 :=
    fun ω hω => by rw [fig79_belief_two_eq_pure ω hω, fig79_belief_two_eq_pure 3 (by decide)]
  have k01 : fig79Model.KnowsBelief 0 1 3 := fun ω' hω' => by
    rcases (show ω' = 3 ∨ ω' = 4 from hω') with rfl | rfl
    · rfl
    · exact fig79_belief_one_eq 4 (by simp)
  have k02 : fig79Model.KnowsBelief 0 2 3 := fun ω' hω' => by
    rcases (show ω' = 3 ∨ ω' = 4 from hω') with rfl | rfl
    · rfl
    · exact hb2 4 (by decide)
  have k10 : fig79Model.KnowsBelief 1 0 3 := fun ω' hω' => by
    rcases (show ω' = 2 ∨ ω' = 3 from hω') with rfl | rfl
    · exact fig79_belief_zero_eq 2 (by simp)
    · rfl
  have k12 : fig79Model.KnowsBelief 1 2 3 := fun ω' hω' => by
    rcases (show ω' = 2 ∨ ω' = 3 from hω') with rfl | rfl
    · exact hb2 2 (by decide)
    · rfl
  have k2 : ∀ j, fig79Model.KnowsBelief 2 j 3 := fun j ω' hω' => by
    rw [show ω' = 3 from hω']
    exact rfl
  intro i j hji
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hji | exact k01 | exact k02 | exact k10 | exact k12 | exact k2 _

/-- **Claim** (O&R, §5.4, p. 78), instance in Figure 79.1: condition (b) holds at `δ` (indeed
everywhere) because every player's belief is defined from the common prior (`claim_5_4_i`). -/
theorem claim_5_4_i_fig79 (i : Fin 3) (ω : Fin 6) : fig79Model.IsConsistent i ω :=
  claim_5_4_i fig79Prior (fig79Model_derived i ω)

/-- **Claim** (O&R, §5.4, pp. 78-79). At `δ` player 1 knows that player 2's information is
`{γ, δ}` or `{ε, ξ}`; in both cases player 2 believes that players 1 and 3 choose `(D, A)`
with probability `2/3` and `(D, B)` with probability `1/3`; against this belief `L` gives
`2` and `R` gives `2/3`, so `L` is optimal; hence player 1 knows that player 2 is rational. -/
theorem claim_5_4_j :
    (∀ ω' ∈ fig79Model.info 0 3, fig79Model.info 1 ω' = {2, 3} ∨ fig79Model.info 1 ω' = {4, 5}) ∧
      (∀ ω' ∈ fig79Model.info 0 3, ∀ x z, (fig79Model.belief 1 ω' (fig79Opp1 x z)).toReal =
        if x then 0 else (if z then 2 / 3 else 1 / 3)) ∧
      (∀ ω' ∈ fig79Model.info 0 3,
        Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω') true = 2 ∧
        Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω') false = 2 / 3) ∧
      fig79Model.KnowsRational fig79Game 0 1 3 := by
  have hcell : ∀ ω' ∈ fig79Model.info 0 3, ω' ∈ ({2, 3, 4, 5} : Set (Fin 6)) := by
    intro ω' hω'
    simp only [fig79Model_info, fig79Info] at hω'
    simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω' ⊢
    rcases hω' with rfl | rfl <;> simp
  refine ⟨fun ω' hω' => ?_, fun ω' hω' => fig79_belief_one ω' (hcell ω' hω'),
    fun ω' hω' => fig79_value_one ω' (hcell ω' hω'), fun ω' _ => fig79_isRational 1 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω'
  rcases hω' with rfl | rfl <;> simp

/-- **Claim** (O&R, §5.4, p. 79). At `δ` player 2 knows that player 1's information is
`{β, γ}` or `{δ, ε}`; in both cases player 1 believes that players 2 and 3 choose `(L, B)`
with probability `2/3` and `(L, A)` with probability `1/3`; against this belief `U` gives
`2/3` and `D` gives `2`, so `D` is optimal; hence player 2 knows that player 1 is rational. -/
theorem claim_5_4_k :
    (∀ ω' ∈ fig79Model.info 1 3, fig79Model.info 0 ω' = {1, 2} ∨ fig79Model.info 0 ω' = {3, 4}) ∧
      (∀ ω' ∈ fig79Model.info 1 3, ∀ y z, (fig79Model.belief 0 ω' (fig79Opp0 y z)).toReal =
        if y then (if z then 1 / 3 else 2 / 3) else 0) ∧
      (∀ ω' ∈ fig79Model.info 1 3,
        Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω') true = 2 / 3 ∧
        Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω') false = 2) ∧
      fig79Model.KnowsRational fig79Game 1 0 3 := by
  have hcell : ∀ ω' ∈ fig79Model.info 1 3, ω' ∈ ({1, 2, 3, 4} : Set (Fin 6)) := by
    intro ω' hω'
    simp only [fig79Model_info, fig79Info] at hω'
    simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω' ⊢
    rcases hω' with rfl | rfl <;> simp
  refine ⟨fun ω' hω' => ?_, fun ω' hω' => fig79_belief_zero ω' (hcell ω' hω'),
    fun ω' hω' => fig79_value_zero ω' (hcell ω' hω'), fun ω' _ => fig79_isRational 0 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω'
  rcases hω' with rfl | rfl <;> simp

/-- **Claim** (O&R, §5.4, p. 79). At `δ` player 3 knows that player 1's information is
`{δ, ε}` and player 2's is `{γ, δ}`, hence (by claims (j) and (k)) she knows that players 1
and 2 are rational. -/
theorem claim_5_4_l :
    (∀ ω' ∈ fig79Model.info 2 3, fig79Model.info 0 ω' = {3, 4} ∧
      fig79Model.info 1 ω' = {2, 3}) ∧
      fig79Model.KnowsRational fig79Game 2 0 3 ∧ fig79Model.KnowsRational fig79Game 2 1 3 := by
  refine ⟨fun ω' hω' => ?_, fun ω' _ => fig79_isRational 0 ω',
    fun ω' _ => fig79_isRational 1 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_singleton_iff] at hω'
  subst hω'
  simp

/-- Player 3 is rational in every state of any model of Figure 79.1's game: her payoff is
always `0`. -/
theorem fig79_rational_two (M : EpistemicModel (Fin 3) Ω fun _ => Bool) (ω : Ω) :
    M.IsRational fig79Game 2 ω := by
  intro y
  simp [Rationalizability.beliefValue, fig79_payoff_two]

/-- **Claim** (O&R, §5.4, p. 79). In the states `γ, δ, ε` (and also in `β` and `ξ`, which the
book does not mention) player 3 believes that players 1 and 2 choose `(D, L)`, so at `δ`
players 1 and 2 know her belief; they also know that she is rational, since her payoffs are
always `0`. -/
theorem claim_5_4_m :
    (∀ ω, ω ≠ 0 → fig79Model.belief 2 ω = PMF.pure (fig79Opp2 false true)) ∧
      fig79Model.KnowsBelief 0 2 3 ∧ fig79Model.KnowsBelief 1 2 3 ∧
      fig79Model.KnowsRational fig79Game 0 2 3 ∧ fig79Model.KnowsRational fig79Game 1 2 3 :=
  ⟨fig79_belief_two_eq_pure, fig79_knowsBelief 0 2 (by decide),
    fig79_knowsBelief 1 2 (by decide), fun ω' _ => fig79_rational_two _ ω',
    fun ω' _ => fig79_rational_two _ ω'⟩

/-- **Claim** (O&R, §5.4, pp. 78-79): at `δ` the three conditions of Proposition 78.1 hold, in
their `n`-player form: (a) every player knows every other player's belief, (b) every player's
belief is consistent with his knowledge, (c) every player knows that every other player is
rational. -/
theorem claim_5_4_m_conditions :
    (∀ i j, j ≠ i → fig79Model.KnowsBelief i j 3) ∧ (∀ i, fig79Model.IsConsistent i 3) ∧
      ∀ i j, j ≠ i → fig79Model.KnowsRational fig79Game i j 3 :=
  ⟨fig79_knowsBelief, fun i => claim_5_4_i_fig79 i 3,
    fun _ j _ ω' _ => fig79_isRational j ω'⟩

/-! ### The beliefs do not form a mixed strategy Nash equilibrium (claim 5.4 (n)) -/

/-- Updating a degenerate profile with a degenerate strategy gives a degenerate profile. -/
theorem fig79_update_degenerate (a : Fin 3 → Bool) (k : Fin 3) (x : Bool) :
    Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (a j)) k
        (MixedCorrelatedEvolutionary.degenerate x) =
      fun j => MixedCorrelatedEvolutionary.degenerate (Function.update a k x j) := by
  funext j
  by_cases h : j = k
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The mixed strategy profile in which players 1 and 2 choose `D` and `L` and player 3 uses the
mixed strategy `σ` (`σ(true)` is the probability of `A`). -/
def fig79Mixed (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    MixedCorrelatedEvolutionary.MixedProfile fun _ : Fin 3 => Bool :=
  Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (![false, true, true] j)) 2 σ

/-- Expected payoffs when players 1 and 2 choose pure actions and player 3 mixes. -/
theorem fig79_expectedPayoff (a : Fin 3 → Bool)
    (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (i : Fin 3) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (a j)) 2 σ) i =
      σ.1 true * fig79Game.payoff i (Function.update a 2 true) +
        σ.1 false * fig79Game.payoff i (Function.update a 2 false) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum, Fintype.sum_bool]
  simp only [MixedCorrelatedEvolutionary.expectedPayoff_degenerate_update]

/-- Player 1's expected payoff from `x` when player 2 chooses `L` and player 3 mixes with `σ`:
`U` gives `2σ(A)` and `D` gives `3σ(B)`. -/
theorem fig79_value_dev_zero (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (x : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate x)) 0 =
      σ.1 true * (if x then 2 else 0) + σ.1 false * (if x then 0 else 3) := by
  rw [fig79Mixed, Function.update_comm (show (2 : Fin 3) ≠ 0 by decide), fig79_update_degenerate,
    fig79_expectedPayoff]
  simp [fig79_payoff_zero]

/-- Player 2's expected payoff from `y` when player 1 chooses `D` and player 3 mixes with `σ`:
`L` gives `3σ(A)` and `R` gives `2σ(B)`. -/
theorem fig79_value_dev_one (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (y : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate y)) 1 =
      σ.1 true * (if y then 3 else 0) + σ.1 false * (if y then 0 else 2) := by
  rw [fig79Mixed, Function.update_comm (show (2 : Fin 3) ≠ 1 by decide), fig79_update_degenerate,
    fig79_expectedPayoff]
  simp [fig79_payoff_one]

/-- Player 3's expected payoff is `0` whatever she does. -/
theorem fig79_value_dev_two (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (z : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z)) 2 = 0 := by
  rw [fig79Mixed, Function.update_idem, fig79_update_degenerate,
    MixedCorrelatedEvolutionary.expectedPayoff_degenerate, fig79_payoff_two]

/-- The probabilities of a mixed strategy on `Bool` sum to one. -/
theorem fig79_mixed_sum (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    σ.1 true + σ.1 false = 1 := by
  have h := σ.2.2
  rwa [Fintype.sum_bool] at h

/-- **Claim** (O&R, §5.4, pp. 79-80; thresholds computed in the inventory). When player 2
chooses `L` and player 3 chooses `A` with probability `q`, `D` is a best response of player 1
iff `q ≤ 3/5`; when player 1 chooses `D`, `L` is a best response of player 2 iff `q ≥ 2/5`;
player 3 is always indifferent. -/
theorem claim_5_4_n_thresholds (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    ((∀ x, MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate x)) 0 ≤
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate false)) 0) ↔
      σ.1 true ≤ 3 / 5) ∧
    ((∀ y, MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate y)) 1 ≤
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate true)) 1) ↔
      2 / 5 ≤ σ.1 true) ∧
    ∀ z z', MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z)) 2 =
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z')) 2 := by
  have hs := fig79_mixed_sum σ
  refine ⟨?_, ?_, fun z z' => by rw [fig79_value_dev_two, fig79_value_dev_two]⟩
  · simp only [fig79_value_dev_zero, Bool.forall_bool]
    norm_num
    constructor <;> intro h <;> linarith
  · simp only [fig79_value_dev_one, Bool.forall_bool]
    norm_num
    constructor <;> intro h <;> linarith

/-- With players 1 and 2 choosing `D` and `L`, player 3's mixed strategy `σ` completes a mixed
strategy Nash equilibrium iff `2/5 ≤ σ(A) ≤ 3/5`. -/
theorem fig79_isMixedNE_iff (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed σ) ↔
      2 / 5 ≤ σ.1 true ∧ σ.1 true ≤ 3 / 5 := by
  obtain ⟨h0, h1, h2⟩ := claim_5_4_n_thresholds σ
  have e0 : fig79Mixed σ 0 = MixedCorrelatedEvolutionary.degenerate false :=
    Function.update_of_ne (by decide) _ _
  have e1 : fig79Mixed σ 1 = MixedCorrelatedEvolutionary.degenerate true :=
    Function.update_of_ne (by decide) _ _
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  constructor
  · intro h
    refine ⟨h1.mp (h 1 true ?_), h0.mp (h 0 false ?_)⟩
    · rw [e1]
      simp [MWG.NoncooperativeGames.pureMixed]
    · rw [e0]
      simp [MWG.NoncooperativeGames.pureMixed]
  · rintro ⟨hl, hu⟩ i a ha b
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [e0] at ha
      have ha' : a = false := by
        by_contra hne
        simp [MWG.NoncooperativeGames.pureMixed, hne] at ha
      subst ha'
      exact h0.mpr hu b
    · rw [e1] at ha
      have ha' : a = true := by
        by_contra hne
        simp [MWG.NoncooperativeGames.pureMixed, hne] at ha
      subst ha'
      exact h1.mpr hl b
    · exact (h2 b a).le

/-- At `δ` the beliefs about players 1 and 2 agree with the actions `D` and `L`: players 2 and
3 believe that player 1 chooses `D`, players 1 and 3 that player 2 chooses `L`. -/
theorem claim_5_4_n_actions :
    (beliefMarginal (fig79Model.belief 1 3) 0 (by decide) false).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 2 3) 0 (by decide) false).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 0 3) 1 (by decide) true).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 2 3) 1 (by decide) true).toReal = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)] <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act] <;>
    norm_num

/-- At `δ` player 1 believes that player 3 chooses `A` with probability `1/3`. -/
theorem fig79_marginal_zero :
    (beliefMarginal (fig79Model.belief 0 3) 2 (by decide) true).toReal = 1 / 3 := by
  rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)]
  simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act]
  norm_num

/-- At `δ` player 2 believes that player 3 chooses `A` with probability `2/3`. -/
theorem fig79_marginal_one :
    (beliefMarginal (fig79Model.belief 1 3) 2 (by decide) true).toReal = 2 / 3 := by
  rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)]
  simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act]
  norm_num

/-- **Claim** (O&R, §5.4, pp. 79-80). In the state `δ` the beliefs do not define a Nash
equilibrium: the players' beliefs about player 3 do not even coincide (player 1 believes she
chooses `A` with probability `1/3`, player 2 with probability `2/3`), and neither of these
beliefs together with the actions `D` and `L` forms a mixed strategy Nash equilibrium
(`1/3 < 2/5` and `2/3 > 3/5`, `claim_5_4_n_thresholds`). -/
theorem claim_5_4_n :
    (beliefMarginal (fig79Model.belief 0 3) 2 (by decide) true).toReal = 1 / 3 ∧
      (beliefMarginal (fig79Model.belief 1 3) 2 (by decide) true).toReal = 2 / 3 ∧
      beliefMarginal (fig79Model.belief 0 3) 2 (by decide) ≠
        beliefMarginal (fig79Model.belief 1 3) 2 (by decide) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed
        ⟨Rationalizability.pmfToVec (beliefMarginal (fig79Model.belief 0 3) 2 (by decide)),
          Rationalizability.isMixedStrategy_pmfToVec _⟩) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed
        ⟨Rationalizability.pmfToVec (beliefMarginal (fig79Model.belief 1 3) 2 (by decide)),
          Rationalizability.isMixedStrategy_pmfToVec _⟩) := by
  refine ⟨fig79_marginal_zero, fig79_marginal_one, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := fig79_marginal_zero
    rw [h, fig79_marginal_one] at h'
    norm_num at h'
  · have h' := ((fig79_isMixedNE_iff _).mp h).1
    change 2 / 5 ≤ (beliefMarginal (fig79Model.belief 0 3) 2 _ true).toReal at h'
    rw [fig79_marginal_zero] at h'
    norm_num at h'
  · have h' := ((fig79_isMixedNE_iff _).mp h).2
    change (beliefMarginal (fig79Model.belief 1 3) 2 _ true).toReal ≤ 3 / 5 at h'
    rw [fig79_marginal_one] at h'
    norm_num at h'

/-- Non-vacuity of `fig79_isMixedNE_iff`: player 3 mixing `1/2`-`1/2` completes `(D, L)` to a
mixed strategy Nash equilibrium. -/
theorem fig79_isMixedNE_half :
    MixedCorrelatedEvolutionary.IsMixedNE fig79Game
      (fig79Mixed ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩) :=
  (fig79_isMixedNE_iff _).mpr ⟨by norm_num, by norm_num⟩

/-! ### What makes the example work (claim 5.4 (o)) -/

/-- Player 1's beliefs in `ξ` and in `δ` differ. -/
theorem fig79_belief_zero_xi_ne : fig79Model.belief 0 5 ≠ fig79Model.belief 0 3 := by
  intro h
  have h' := congrArg (fun μ : PMF _ => (μ (fig79Opp0 true false)).toReal) h
  simp only [fig79_belief_zero_xi, fig79_belief_zero 3 (by simp)] at h'
  norm_num at h'

/-- **Claim** (O&R, §5.4, p. 80). What makes the example work: in `δ` player 1 does not know
that player 2 knows her belief, `δ ∉ K₁(K₂({ω : μ₁(ω) = μ₁(δ)}))`. Player 1 thinks the state
might be `ε`, where `P₂(ε) = {ε, ξ}` and player 2 does not know whether player 1 believes that
player 3 chooses `B` (her belief in `ξ`) or `B` with probability `2/3` and `A` with probability
`1/3` (her belief in `ε`, the same as in `δ`). Player 2 does know player 1's belief at `δ`. -/
theorem claim_5_4_o :
    (3 : Fin 6) ∉ knowledgeFn (fig79Model.info 0)
        (knowledgeFn (fig79Model.info 1) {ω | fig79Model.belief 0 ω = fig79Model.belief 0 3}) ∧
      (4 : Fin 6) ∈ fig79Model.info 0 3 ∧ fig79Model.info 1 4 = {4, 5} ∧
      fig79Model.belief 0 4 = fig79Model.belief 0 3 ∧
      (∀ y z, (fig79Model.belief 0 5 (fig79Opp0 y z)).toReal = if y ∧ z = false then 1 else 0) ∧
      fig79Model.belief 0 5 ≠ fig79Model.belief 0 3 ∧ fig79Model.KnowsBelief 1 0 3 := by
  have h4 : (4 : Fin 6) ∈ fig79Model.info 0 3 := by simp [fig79Info]
  refine ⟨fun h => ?_, h4, by simp [fig79Info], fig79_belief_zero_eq 4 (by simp),
    fig79_belief_zero_xi, fig79_belief_zero_xi_ne, fig79_knowsBelief 1 0 (by decide)⟩
  have h' := (mem_knowledgeFn _ _ _).mp ((mem_knowledgeFn _ _ _).mp h h4)
    (show (5 : Fin 6) ∈ fig79Model.info 1 4 by simp [fig79Info])
  exact fig79_belief_zero_xi_ne h'

/-! ### Common knowledge of beliefs and a common prior (claim 5.4 (q)) -/

/-- **Claim** (O&R, §5.4, p. 80). "If the beliefs of players 1 and 2 about player 3's action
are common knowledge and if all the players share the same prior, then the beliefs must be the
same (by an argument like that in the proof of Proposition 75.1)." For any players `i`, `j`
and any third player `k` (any set of players, any action sets, a finite set of states): if the
beliefs are derived from a common prior `ρ ≥ 0` and it is common knowledge (Definition 73.2)
in `ω₀` that `i` assigns probability `ηᵢ` and `j` probability `ηⱼ` to `aₖ = x`, then
`ηᵢ = ηⱼ`. Obtained from `agreement` applied to the event `{ω : aₖ(ω) = x}`. -/
theorem claim_5_4_q [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A}
    (hM : M.IsDerivedFromPrior ρ) {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) (x : A k)
    (ηi ηj : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge M.info {ω | (beliefMarginal (M.belief i ω) k hki x).toReal = ηi ∧
      (beliefMarginal (M.belief j ω) k hkj x).toReal = ηj} ω₀) :
    ηi = ηj := by
  obtain ⟨F, hF, hω, hFE⟩ := hck
  have hP : ∀ t, IsPartitional (![M.info i, M.info j] t) := by
    intro t
    fin_cases t
    · exact M.partitional i
    · exact M.partitional j
  refine agreement ρ hρ hP {ω | M.act k ω = x} ![ηi, ηj] ω₀ ⟨F, fun t ω' hω' => ?_, hω,
    fun ω' hω' t => ?_⟩ 0 1
  · fin_cases t
    · exact hF i ω' hω'
    · exact hF j ω' hω'
  · obtain ⟨h1, h2⟩ := hFE hω'
    fin_cases t
    · exact (beliefMarginal_toReal_of_prior hρ (hM i ω') k hki x).symm.trans h1
    · exact (beliefMarginal_toReal_of_prior hρ (hM j ω') k hkj x).symm.trans h2

/-- **Claim** (O&R, §5.4, p. 80), for the whole belief about player `k`: if the marginals of
`μᵢ` and `μⱼ` on `Aₖ` are common knowledge (equal to `βᵢ` and `βⱼ` throughout a self-evident
event containing `ω₀`), then `βᵢ = βⱼ`. -/
theorem claim_5_4_q_marginal [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {i j k : ι} (hki : k ≠ i)
    (hkj : k ≠ j) (βi βj : PMF (A k)) (ω₀ : Ω)
    (hck : IsCommonKnowledge M.info {ω | beliefMarginal (M.belief i ω) k hki = βi ∧
      beliefMarginal (M.belief j ω) k hkj = βj} ω₀) :
    βi = βj :=
  pmf_ext_toReal fun x => claim_5_4_q hρ hM hki hkj x _ _ ω₀ (hck.mono fun ω hω => by
    rw [Set.mem_ofPred_eq, hω.1, hω.2]
    exact ⟨rfl, rfl⟩)

/-- In Figure 79.1 the beliefs of players 1 and 2 about player 3 are not common knowledge at
`δ` (`claim_5_4_q`, since `1/3 ≠ 2/3`). -/
theorem fig79_not_commonKnowledge :
    ¬IsCommonKnowledge fig79Model.info
      {ω | (beliefMarginal (fig79Model.belief 0 ω) 2 (by decide) true).toReal = 1 / 3 ∧
        (beliefMarginal (fig79Model.belief 1 ω) 2 (by decide) true).toReal = 2 / 3} 3 := by
  intro h
  have := claim_5_4_q fig79Prior_nonneg fig79Model_derived (by decide) (by decide) true _ _ 3 h
  norm_num at this

/-- A one-state model with beliefs derived from the prior `1` (any players and actions). -/
noncomputable def unitPriorModel (a : StrategicGames.Profile A) : EpistemicModel ι Unit A :=
  EpistemicModel.ofPrior (fun _ _ => Set.univ)
    (fun _ => (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩) (fun i _ => a i)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp)

/-- **Claim** (O&R, §5.4, p. 80), non-vacuity of `claim_5_4_q`: in the one-state model with a
common prior (three players of Figure 79.1's game, profile `(D, L, A)`), the beliefs of players
1 and 2 that player 3 chooses `A` with probability `1` are common knowledge. -/
theorem claim_5_4_q_instance :
    (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).IsDerivedFromPrior
        (fun _ => 1) ∧
      IsCommonKnowledge (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).info
        {ω | (beliefMarginal ((unitPriorModel ![false, true, true]).belief 0 ω) 2 (by decide)
            true).toReal = 1 ∧
          (beliefMarginal ((unitPriorModel ![false, true, true]).belief 1 ω) 2 (by decide)
            true).toReal = 1} () := by
  have hM : (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).IsDerivedFromPrior
      (fun _ => 1) := EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _
  refine ⟨hM, Set.univ, isSelfEvident_univ _, trivial, fun ω _ => ?_⟩
  rw [Set.mem_ofPred_eq, beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM 0 ω),
    beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM 1 ω)]
  simp [priorCondProb, unitPriorModel, EpistemicModel.ofPrior]

/-! ### The Aumann–Brandenburger theorem needs knowledge of one's own action (claim 5.4 (p)) -/

/-- A three-player game in which players 1 and 2 get `0` and player 3 gets `1` from `A` if
players 1 and 2 coordinate (`a₁ = a₂`), `0` from `A` otherwise, and `3/5` from `B`. -/
noncomputable def abGame : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := if i = 2 then (if a 2 then (if a 0 = a 1 then 1 else 0) else 3 / 5) else 0

/-- The actions of the two-state counterexample: players 1 and 2 choose `true` in state `0` and
`false` in state `1` (perfectly correlated), player 3 chooses `A` (`true`). -/
def abAct : (i : Fin 3) → Fin 2 → Bool :=
  ![![true, false], ![true, false], fun _ => true]

/-- The two-state counterexample: nobody receives any information (`Pᵢ(ω) = Ω`), the common
prior is uniform, and beliefs are derived from it. -/
noncomputable def abModel : EpistemicModel (Fin 3) (Fin 2) fun _ => Bool :=
  EpistemicModel.ofPrior (fun _ _ => Set.univ)
    (fun _ => (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩) abAct
    (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ _ => by simp)

/-- The beliefs of `abModel` are derived from the uniform prior. -/
theorem abModel_derived : abModel.IsDerivedFromPrior fun _ => 1 / 2 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- The uniform mixed strategy on `Bool`. -/
noncomputable def halfMixed : MixedCorrelatedEvolutionary.MixedStrategy Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩

/-- Expected payoff in a three-player game on `Bool` when players 1 and 2 mix with `σ₀`, `σ₁`
and player 3 chooses `z`. -/
theorem expectedPayoff_three_bool (N : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool)
    (σ₀ σ₁ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (z : Bool) (i : Fin 3) :
    MixedCorrelatedEvolutionary.expectedPayoff N (Function.update (Function.update
        (fun j => MixedCorrelatedEvolutionary.degenerate (![true, true, z] j)) 0 σ₀) 1 σ₁) i =
      ∑ a₁, ∑ a₀, σ₁.1 a₁ * (σ₀.1 a₀ * N.payoff i ![a₀, a₁, z]) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Function.update_comm (show (0 : Fin 3) ≠ 1 by decide), fig79_update_degenerate,
    MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have hX : Function.update (Function.update ![true, true, z] 1 a₁) 0 a₀ = ![a₀, a₁, z] := by
    funext j
    fin_cases j <;> rfl
  rw [MixedCorrelatedEvolutionary.expectedPayoff_degenerate_update, hX]

/-- The profile in which players 1 and 2 mix `1/2`-`1/2` and player 3 chooses `z`. -/
noncomputable def abMixed (z : Bool) : MixedCorrelatedEvolutionary.MixedProfile
    fun _ : Fin 3 => Bool :=
  Function.update (Function.update
    (fun j => MixedCorrelatedEvolutionary.degenerate (![true, true, z] j)) 0 halfMixed) 1 halfMixed

/-- Player 3's deviations from `abMixed true`. -/
theorem abMixed_update_two (z : Bool) :
    Function.update (abMixed true) 2 (MixedCorrelatedEvolutionary.degenerate z) = abMixed z := by
  rw [abMixed, Function.update_comm (show (1 : Fin 3) ≠ 2 by decide),
    Function.update_comm (show (0 : Fin 3) ≠ 2 by decide), fig79_update_degenerate, abMixed]
  congr 3
  funext j
  fin_cases j <;> rfl

/-- `abMixed true` is not a mixed strategy Nash equilibrium of `abGame`: against independent
`1/2`-`1/2` mixing by players 1 and 2, `A` gives player 3 only `1/2 < 3/5`. -/
theorem abMixed_not_isMixedNE : ¬MixedCorrelatedEvolutionary.IsMixedNE abGame (abMixed true) := by
  intro h
  have hpos : 0 < (abMixed true 2).1 true := by
    rw [abMixed, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp [MWG.NoncooperativeGames.pureMixed]
  have h' := (MixedCorrelatedEvolutionary.lemma_33_2_pure abGame _).mp h 2 true hpos false
  rw [abMixed_update_two, abMixed_update_two, abMixed, abMixed, expectedPayoff_three_bool,
    expectedPayoff_three_bool] at h'
  simp [abGame, halfMixed] at h'
  norm_num at h'

/-- In `abModel` every player is rational in every state. -/
theorem abModel_isRational (i : Fin 3) (ω : Fin 2) : abModel.IsRational abGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp abGame (abModel_derived i ω),
    beliefValue_eq_priorCondExp abGame (abModel_derived i ω)]
  fin_cases i <;> cases y <;>
    simp [priorCondExp, abGame, abAct, abModel, EpistemicModel.ofPrior]
  all_goals norm_num

/-- In `abModel` every player's belief is the same in both states. -/
theorem abModel_belief_const (i : Fin 3) (ω : Fin 2) : abModel.belief i ω = abModel.belief i 0 :=
  rfl

/-- The beliefs of `abModel` about each player `j`: players 1 and 2 are believed to mix
`1/2`-`1/2`, player 3 to choose `A`. -/
theorem abModel_marginal (i j : Fin 3) (hji : j ≠ i) (x : Bool) :
    (beliefMarginal (abModel.belief i 0) j hji x).toReal = (abMixed true j).1 x := by
  rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (abModel_derived i 0)]
  fin_cases j <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_two, abAct, abModel, EpistemicModel.ofPrior, abMixed,
      halfMixed, MWG.NoncooperativeGames.pureMixed]

/-- **Claim** (O&R, §5.4, p. 80), the Aumann–Brandenburger theorem as printed, is false in the
model of §5.4, where a player need not know his own action. In `abModel` (three players, two
states, uniform common prior, no information) every player is rational in every state, so
rationality is mutual (indeed common) knowledge; the beliefs are constant, so they are common
knowledge in every state; the beliefs of all the other players about each player `j` agree
(`abMixed true j`). Yet `abMixed true` is not a mixed strategy Nash equilibrium: player 3's
belief is the correlated `½(true, true) + ½(false, false)`, against which `A` is optimal, but
the product of its marginals makes `B` better. The players do not know their own actions. -/
theorem claim_5_4_p_printed_false :
    abModel.IsDerivedFromPrior (fun _ => 1 / 2) ∧
      (∀ i, ∀ ω' ∈ abModel.info i 0, ∀ j, abModel.IsRational abGame j ω') ∧
      IsCommonKnowledge abModel.info {ω' | ∀ i, abModel.belief i ω' = abModel.belief i 0} 0 ∧
      (∀ i j (hji : j ≠ i), (abMixed true j).1 =
        Rationalizability.pmfToVec (beliefMarginal (abModel.belief i 0) j hji)) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE abGame (abMixed true) ∧
      ¬abModel.KnowsOwnAction 0 0 := by
  refine ⟨abModel_derived, fun _ ω' _ j => abModel_isRational j ω',
    ⟨Set.univ, isSelfEvident_univ _, trivial, fun ω' _ i => abModel_belief_const i ω'⟩,
    fun i j hji => funext fun x => (abModel_marginal i j hji x).symm, abMixed_not_isMixedNE,
    fun h => ?_⟩
  have := h 1 trivial
  exact absurd this (by decide)

/-! ### The Aumann–Brandenburger theorem (claim 5.4 (p)) -/

/-- `ρ(· | C)` gives the event `E` the probability `ρ(E | C)`. -/
theorem condPMF_toOuterMeasure_toReal [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (C : Set Ω)
    (hC : 0 < ∑ ω, C.indicator ρ ω) (E : Set Ω) :
    ((condPMF ρ hρ C hC).toOuterMeasure E).toReal = priorCondProb ρ E C := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx,
        PMF.apply_ne_top],
    priorCondProb, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnn : 0 ≤ C.indicator ρ x / ∑ ω', C.indicator ρ ω' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) x) hC.le
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hxC : x ∈ C
    · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem (show x ∈ E ∩ C from ⟨hx, hxC⟩)]
    · rw [Set.indicator_of_notMem hxC, Set.indicator_of_notMem fun h => hxC h.2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx h.1, ENNReal.toReal_zero,
      zero_div]

/-- Under a belief derived from a prior, the probability that the others' actions lie in `B`
is `ρ({ω' : a₋ᵢ(ω') ∈ B} | Pᵢ(ω))`. -/
theorem EpistemicModel.IsBeliefFromPrior.toOuterMeasure_toReal [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) (B : Set (StrategicGames.OthersProfile A i)) :
    ((M.belief i ω).toOuterMeasure B).toReal =
      priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i ∈ B} (M.info i ω) := by
  rw [h.eq_condPMF_map hρ, PMF.toOuterMeasure_map_apply]
  exact condPMF_toOuterMeasure_toReal ρ hρ _ _ _

/-- If `ρ(E | P(ω)) = c` throughout a union `G` of cells of the partitional `P`, then
`ρ(E ∩ G) = c ρ(G)` (law of iterated expectations, `priorCondProb_tower`). -/
theorem weight_inter_eq_mul_of_const [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {P : Ω → Set Ω} (hP : IsPartitional P) {E G : Set Ω} (hG : ∀ ω ∈ G, P ω ⊆ G) {c : ℝ}
    (hc : ∀ ω ∈ G, priorCondProb ρ E (P ω) = c) :
    ∑ ω, (E ∩ G).indicator ρ ω = c * ∑ ω, G.indicator ρ ω := by
  rw [← priorCondProb_tower hρ hP E G hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ G
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hc ω hω]
    ring
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]

/-- The step of Aumann and Brandenburger's independence argument: on a self-evident `F` on
which player `j`'s belief is constant and `j` knows his own action, an event `E` about the
other players' actions and the event `{aⱼ = x}` are independent conditional on `F`:
`ρ(E ∩ F ∩ {aⱼ = x}) ρ(F) = ρ(E ∩ F) ρ(F ∩ {aⱼ = x})`. -/
theorem ab_independence_step [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) {ω₀ : Ω} (j : ι)
    (hconst : ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ ω' ∈ F, M.KnowsOwnAction j ω') (B : Set (StrategicGames.OthersProfile A j))
    (x : A j) :
    (∑ ω', ({ω' | StrategicGames.others (M.profile ω') j ∈ B} ∩ (F ∩ {ω' | M.act j ω' = x})
        ).indicator ρ ω') * ∑ ω', F.indicator ρ ω' =
      (∑ ω', ({ω' | StrategicGames.others (M.profile ω') j ∈ B} ∩ F).indicator ρ ω') *
        ∑ ω', (F ∩ {ω' | M.act j ω' = x}).indicator ρ ω' := by
  set c := ((M.belief j ω₀).toOuterMeasure B).toReal
  have hc : ∀ ω' ∈ F, priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') j ∈ B}
      (M.info j ω') = c := by
    intro ω' hω'
    rw [← (hM j ω').toOuterMeasure_toReal hρ B, hconst ω' hω']
  have h1 := weight_inter_eq_mul_of_const hρ (M.partitional j) (hF j) hc
  have hG : ∀ ω' ∈ F ∩ {ω' | M.act j ω' = x}, M.info j ω' ⊆ F ∩ {ω' | M.act j ω' = x} := by
    rintro ω' ⟨hω'F, hω'x⟩ ω'' hω''
    exact ⟨hF j ω' hω'F hω'', (hown ω' hω'F ω'' hω'').trans hω'x⟩
  have h2 := weight_inter_eq_mul_of_const hρ (M.partitional j) hG fun ω' hω' => hc ω' hω'.1
  rw [h1, h2]
  ring

/-- Aumann and Brandenburger's independence lemma: on a self-evident `F` of positive prior
probability on which every player's belief is constant and every player knows his own action,
the players' actions are independent conditional on `F`:
`ρ(aₖ = cₖ for all k ∈ S | F) = ∏_{k ∈ S} ρ(aₖ = cₖ | F)`. -/
theorem ab_independence [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) (hFpos : 0 < ∑ ω, F.indicator ρ ω) {ω₀ : Ω}
    (hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ j, ∀ ω' ∈ F, M.KnowsOwnAction j ω') (c : StrategicGames.Profile A)
    (S : Finset ι) :
    priorCondProb ρ {ω' | ∀ k ∈ S, M.act k ω' = c k} F =
      ∏ k ∈ S, priorCondProb ρ {ω' | M.act k ω' = c k} F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      Finset.prod_empty, priorCondProb, Set.univ_inter]
    exact div_self hFpos.ne'
  | insert j S hjS ih =>
    rw [Finset.prod_insert hjS, ← ih]
    set G := {ω' | ∀ k ∈ S, M.act k ω' = c k}
    set H := {ω' | M.act j ω' = c j}
    have hGB : G = {ω' | StrategicGames.others (M.profile ω') j ∈
        {b : StrategicGames.OthersProfile A j | ∀ k : {k // k ≠ j}, k.1 ∈ S → b k = c k}} := by
      ext ω'
      constructor
      · intro h k hk
        exact h k.1 hk
      · intro h k hk
        exact h ⟨k, fun e => hjS (e ▸ hk)⟩ hk
    have hstep := ab_independence_step hρ hM hF j (hconst j) (hown j)
      {b : StrategicGames.OthersProfile A j | ∀ k : {k // k ≠ j}, k.1 ∈ S → b k = c k} (c j)
    rw [← hGB] at hstep
    have hset : {ω' | ∀ k ∈ insert j S, M.act k ω' = c k} ∩ F = G ∩ (F ∩ H) := by
      ext ω'
      simp only [Finset.forall_mem_insert, Set.mem_inter_iff, Set.mem_ofPred_eq, G, H]
      tauto
    have hset' : H ∩ F = F ∩ H := Set.inter_comm _ _
    unfold priorCondProb
    rw [hset, hset']
    field_simp
    linarith [hstep]

/-- Under the hypotheses of the independence lemma, every player's belief is the product of
the conditional distributions of the other players' actions given `F`. -/
theorem ab_belief_eq_prod [Fintype Ω] [Fintype ι] [DecidableEq ι] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) (hFpos : 0 < ∑ ω, F.indicator ρ ω) {ω₀ : Ω}
    (hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ j, ∀ ω' ∈ F, M.KnowsOwnAction j ω') (i : ι)
    (b : StrategicGames.OthersProfile A i) (y : A i) :
    (M.belief i ω₀ b).toReal = ∏ k ∈ Finset.univ.erase i,
      priorCondProb ρ {ω' | M.act k ω' = StrategicGames.combine b y k} F := by
  have hE : {ω' | StrategicGames.others (M.profile ω') i = b} =
      {ω' | ∀ k ∈ Finset.univ.erase i, M.act k ω' = StrategicGames.combine b y k} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro rfl k hk
      rw [StrategicGames.combine_of_ne _ _ hk]
      rfl
    · intro h
      funext k
      rw [StrategicGames.others_apply, EpistemicModel.profile_apply, h k.1 k.2,
        StrategicGames.combine_of_ne _ _ k.2]
  have hw := weight_inter_eq_mul_of_const hρ (M.partitional i) (hF i)
    (E := {ω' | StrategicGames.others (M.profile ω') i = b})
    (c := (M.belief i ω₀ b).toReal) fun ω' hω' => by rw [← hM i ω' b, hconst i ω' hω']
  rw [← ab_independence hρ hM hF hFpos hconst hown _ _, ← hE, priorCondProb, hw]
  field_simp

/-- Player `i`'s expected payoff from the pure action `y` against the mixed strategies `α₋ᵢ`
(OR2's `expectedPayoff`, any number of players) is the expected payoff against the product
belief `∏_{k ≠ i} αₖ`. -/
theorem expectedPayoff_update_degenerate_eq_sum [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (α : MixedCorrelatedEvolutionary.MixedProfile A) (i : ι) (y : A i) :
    MixedCorrelatedEvolutionary.expectedPayoff N
        (Function.update α i (MixedCorrelatedEvolutionary.degenerate y)) i =
      ∑ b : StrategicGames.OthersProfile A i,
        (∏ k ∈ Finset.univ.erase i, (α k).1 (StrategicGames.combine b y k)) *
          N.payoff i (StrategicGames.combine b y) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update]
  unfold MWG.NoncooperativeGames.NormalForm.mixedPayoff
  rw [← (Equiv.piSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b y i) = 1 := by
      simp [MWG.NoncooperativeGames.pureMixed]
    change Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b y i) * _ * _ = _
    rw [h1, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rfl
  · intro x _ hx
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h0 : Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b x i) = 0 := by
      simp [MWG.NoncooperativeGames.pureMixed, hx]
    change Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b x i) * _ * _ = _
    rw [h0, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- **Claim** (O&R, §5.4, p. 80): the theorem of Aumann and Brandenburger (1995), corrected.
A finite game with any number of players, a finite set of states, beliefs derived from a
common prior `ρ ≥ 0`, and players who know their own actions (this hypothesis is missing from
the printed statement, see `claim_5_4_p_printed_false`). If in the state `ω` rationality is
mutual knowledge (every player knows that every player is rational) and the players' beliefs
are common knowledge (Definition 73.2), then (i) for each player `j` all the other players'
beliefs about `j` coincide, and (ii) when every player has an opponent, the mixed strategy
profile they define is a mixed strategy Nash equilibrium. The proof is Aumann and
Brandenburger's: beliefs are conditional distributions given the common-knowledge event `F`
(`weight_inter_eq_mul_of_const`), these are products (`ab_independence`), and every action in
the support of `αᵢ` is played by a rational `i` with the same belief somewhere in `Pⱼ(ω)`. -/
theorem claim_5_4_p [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (N : MWG.NoncooperativeGames.NormalForm ι A) {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ)
    (hown : ∀ i ω', M.KnowsOwnAction i ω') {ω : Ω}
    (hrat : ∀ i, ∀ ω' ∈ M.info i ω, ∀ j, M.IsRational N j ω')
    (hck : IsCommonKnowledge M.info {ω' | ∀ i, M.belief i ω' = M.belief i ω} ω) :
    (∀ j i i' (hi : j ≠ i) (hi' : j ≠ i'),
      beliefMarginal (M.belief i ω) j hi = beliefMarginal (M.belief i' ω) j hi') ∧
    ∀ α : MixedCorrelatedEvolutionary.MixedProfile A,
      (∀ i j (hji : j ≠ i),
        (α j).1 = Rationalizability.pmfToVec (beliefMarginal (M.belief i ω) j hji)) →
      (∀ i : ι, ∃ j, j ≠ i) → MixedCorrelatedEvolutionary.IsMixedNE N α := by
  classical
  obtain ⟨F, hF, hωF, hFE⟩ := hck
  have hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω := fun j _ h => hFE h j
  have hFpos : ∀ i : ι, 0 < ∑ ω', F.indicator ρ ω' := fun i =>
    lt_of_lt_of_le ((hM i ω).cell_pos hρ) (Finset.sum_le_sum fun ω' _ =>
      Set.indicator_le_indicator_of_subset (hF i ω hωF) hρ ω')
  have hmarg : ∀ i j (hji : j ≠ i) x, (beliefMarginal (M.belief i ω) j hji x).toReal =
      priorCondProb ρ {ω' | M.act j ω' = x} F := by
    intro i j hji x
    have hw := weight_inter_eq_mul_of_const hρ (M.partitional i) (hF i)
      (E := {ω' | M.act j ω' = x}) (c := (beliefMarginal (M.belief i ω) j hji x).toReal)
      fun ω' hω' => by rw [← beliefMarginal_toReal_of_prior hρ (hM i ω') j hji x,
        hconst i ω' hω']
    rw [priorCondProb, hw]
    field_simp [(hFpos i).ne']
  refine ⟨fun j i i' hi hi' => pmf_ext_toReal fun x => by rw [hmarg, hmarg], ?_⟩
  intro α hα hn
  have hαval : ∀ k x, (α k).1 x = priorCondProb ρ {ω' | M.act k ω' = x} F := by
    intro k x
    obtain ⟨j, hj⟩ := hn k
    rw [hα j k hj.symm]
    exact hmarg j k hj.symm x
  have hbridge : ∀ i (z : A i), MixedCorrelatedEvolutionary.expectedPayoff N
      (Function.update α i (MixedCorrelatedEvolutionary.degenerate z)) i =
      Rationalizability.beliefValue N i (M.belief i ω) z := by
    intro i z
    rw [expectedPayoff_update_degenerate_eq_sum, Rationalizability.beliefValue_eq_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ab_belief_eq_prod hρ hM hF (hFpos i) hconst (fun j ω' _ => hown j ω') i b z]
    congr 1
    exact Finset.prod_congr rfl fun k _ => hαval k _
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  intro i a ha y
  obtain ⟨j, hj⟩ := hn i
  rw [hα j i hj.symm] at ha
  change 0 < (beliefMarginal (M.belief j ω) i hj.symm a).toReal at ha
  rw [beliefMarginal_toReal_of_prior hρ (hM j ω) i hj.symm a, priorCondProb] at ha
  have hnum : ∑ ω', ({ω' | M.act i ω' = a} ∩ M.info j ω).indicator ρ ω' ≠ 0 := by
    intro h0
    rw [h0, zero_div] at ha
    exact lt_irrefl 0 ha
  obtain ⟨ω', _, hω'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum
  obtain ⟨hω'a, hω'P⟩ := Set.mem_of_indicator_ne_zero hω'
  have hr := hrat j ω' hω'P i y
  rw [hconst i ω' (hF j ω hωF hω'P), show M.act i ω' = a from hω'a] at hr
  rw [hbridge, hbridge]
  exact hr

/-- **Claim** (O&R, §5.4, p. 80), non-vacuity of `claim_5_4_p`: in the one-state model of
`soloGame` at `(true, true)` with the prior `1`, beliefs are derived from the prior, players
know their own actions, rationality is mutual knowledge and beliefs are common knowledge; the
profile `(e(true), e(true))` agrees with the beliefs, so it is a mixed strategy Nash
equilibrium. -/
theorem claim_5_4_p_instance :
    (unitPriorModel soloNash).IsDerivedFromPrior (fun _ => 1) ∧
      (∀ i ω', (unitPriorModel soloNash).KnowsOwnAction i ω') ∧
      (∀ i, ∀ ω' ∈ (unitPriorModel soloNash).info i (), ∀ j,
        (unitPriorModel soloNash).IsRational soloGame j ω') ∧
      IsCommonKnowledge (unitPriorModel soloNash).info
        {ω' | ∀ i, (unitPriorModel soloNash).belief i ω' = (unitPriorModel soloNash).belief i ()}
        () ∧
      (∀ i j (hji : j ≠ i), (MixedCorrelatedEvolutionary.degenerate (soloNash j)).1 =
        Rationalizability.pmfToVec (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji)) ∧
      MixedCorrelatedEvolutionary.IsMixedNE soloGame
        fun j => MixedCorrelatedEvolutionary.degenerate (soloNash j) := by
  have hM : (unitPriorModel soloNash).IsDerivedFromPrior (fun _ => 1) :=
    EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _
  have hown : ∀ i ω', (unitPriorModel soloNash).KnowsOwnAction i ω' := fun _ _ _ _ => rfl
  have hrat : ∀ i, ∀ ω' ∈ (unitPriorModel soloNash).info i (), ∀ j,
      (unitPriorModel soloNash).IsRational soloGame j ω' := by
    intro _ ω' _ j y
    rw [beliefValue_eq_priorCondExp soloGame (hM j ω'),
      beliefValue_eq_priorCondExp soloGame (hM j ω')]
    cases y <;> simp [priorCondExp, soloGame, soloNash, unitPriorModel, EpistemicModel.ofPrior]
  have hck : IsCommonKnowledge (unitPriorModel soloNash).info
      {ω' | ∀ i, (unitPriorModel soloNash).belief i ω' = (unitPriorModel soloNash).belief i ()}
      () := ⟨Set.univ, isSelfEvident_univ _, trivial, fun _ _ _ => rfl⟩
  have hα : ∀ i j (hji : j ≠ i), (MixedCorrelatedEvolutionary.degenerate (soloNash j)).1 =
      Rationalizability.pmfToVec
        (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji) := by
    intro i j hji
    funext x
    change _ = (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji x).toReal
    rw [beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM i ()) j hji x]
    cases x <;> simp [priorCondProb, soloNash, unitPriorModel, EpistemicModel.ofPrior,
      MWG.NoncooperativeGames.pureMixed]
  exact ⟨hM, hown, hrat, hck, hα, (claim_5_4_p soloGame (fun _ => zero_le_one) hM hown hrat
    hck).2 _ hα fun i => ⟨i.rev, (fin2_ne_rev i).symm⟩⟩

/-! ### Non-degenerate instances: Matching Pennies and a three-player game -/

/-- Matching Pennies on `Bool` (O&R, §3.2.1, p. 38; `true` = Head): player 1 gets `1` if the
two actions match and `-1` otherwise, player 2 the negative. -/
def penniesGame : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Bool where
  payoff i a := if i = 0 then (if a 0 = a 1 then 1 else -1) else (if a 0 = a 1 then -1 else 1)

/-- The actions of the four-state Matching Pennies model: the states `0, 1, 2, 3` are the
profiles `(H, H)`, `(H, T)`, `(T, H)`, `(T, T)`. -/
def penniesAct : (i : Fin 2) → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, false]]

/-- In the Matching Pennies model each player observes exactly his own action. -/
def penniesInfo (i : Fin 2) : Fin 4 → Set (Fin 4) :=
  infoOfSignal (penniesAct i)

/-- Every cell of the Matching Pennies model has positive probability under the uniform
prior. -/
theorem penniesInfo_cell_pos (i : Fin 2) (ω : Fin 4) :
    0 < ∑ ω', (penniesInfo i ω).indicator (fun _ => (1 : ℝ) / 4) ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [penniesInfo, penniesAct, Fin.sum_univ_four]

/-- The four-state Matching Pennies model: uniform common prior, each player knows his own
action and nothing else, beliefs derived from the prior. -/
noncomputable def penniesModel : EpistemicModel (Fin 2) (Fin 4) fun _ => Bool :=
  EpistemicModel.ofPrior penniesInfo (fun i => (isPartitional_infoOfSignal _).1) penniesAct
    (fun _ => 1 / 4) (fun _ => by norm_num) penniesInfo_cell_pos

/-- The actions of `penniesModel`. -/
theorem penniesModel_act (i : Fin 2) (ω : Fin 4) : penniesModel.act i ω = penniesAct i ω :=
  rfl

/-- The information functions of `penniesModel`. -/
theorem penniesModel_info (i : Fin 2) (ω : Fin 4) : penniesModel.info i ω = penniesInfo i ω :=
  rfl

/-- The beliefs of `penniesModel` are derived from the uniform prior. -/
theorem penniesModel_derived : penniesModel.IsDerivedFromPrior fun _ => 1 / 4 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- In `penniesModel` every player knows his own action in every state. -/
theorem penniesModel_knowsOwnAction (i : Fin 2) (ω : Fin 4) :
    penniesModel.KnowsOwnAction i ω :=
  fun _ h => h

/-- In `penniesModel` every player believes in every state that the other player chooses each
action with probability `1/2`. -/
theorem penniesModel_belief (i : Fin 2) (ω : Fin 4)
    (b : StrategicGames.OthersProfile (fun _ : Fin 2 => Bool) i) :
    (penniesModel.belief i ω b).toReal = 1 / 2 := by
  rw [penniesModel_derived i ω]
  have hE : {ω' | StrategicGames.others (penniesModel.profile ω') i = b} =
      {ω' | penniesAct i.rev ω' = b ⟨i.rev, (fin2_ne_rev i).symm⟩} := by
    ext ω'
    constructor
    · intro h
      rw [← Set.mem_ofPred_eq.mp h]
      rfl
    · intro h
      funext ⟨k, hk⟩
      obtain rfl := fin2_eq_rev_of_ne i k hk
      exact h
  rw [hE, penniesModel_info]
  generalize b ⟨i.rev, (fin2_ne_rev i).symm⟩ = x
  fin_cases i <;> fin_cases ω <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_four, penniesInfo, penniesAct] <;>
    norm_num

/-- In `penniesModel` every player's belief is the same in every state. -/
theorem penniesModel_belief_const (i : Fin 2) (ω : Fin 4) :
    penniesModel.belief i ω = penniesModel.belief i 0 :=
  pmf_ext_toReal fun b => by rw [penniesModel_belief, penniesModel_belief]

/-- In `penniesModel` every player is rational in every state (he is indifferent). -/
theorem penniesModel_isRational (i : Fin 2) (ω : Fin 4) :
    penniesModel.IsRational penniesGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp penniesGame (penniesModel_derived i ω),
    beliefValue_eq_priorCondExp penniesGame (penniesModel_derived i ω), penniesModel_info]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_four, penniesInfo, penniesAct,
      penniesGame, penniesModel_act]

/-- In `penniesModel` the mixed strategy profile `(μ₂(ω), μ₁(ω))` of Proposition 78.1 is the
uniform profile. -/
theorem penniesModel_beliefMixedProfile (ω : Fin 4) (j : Fin 2) :
    (penniesModel.beliefMixedProfile ω j).1 = halfMixed.1 := by
  funext x
  change (beliefMarginal (penniesModel.belief j.rev ω) j (fin2_ne_rev j) x).toReal = 1 / 2
  rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (penniesModel_derived j.rev ω),
    penniesModel_info]
  fin_cases j <;> fin_cases ω <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_four, penniesInfo, penniesAct,
      penniesModel_act] <;> norm_num

/-- **Proposition 78.1** (O&R, p. 78), a non-degenerate instance: in the four-state Matching
Pennies model at the state `(H, H)` each player knows the other's belief, has a belief
consistent with his knowledge and knows that the other is rational, although he does not know
the other's action; the conclusion is the genuinely mixed equilibrium `(½, ½)`. -/
theorem proposition_78_1_instance_pennies :
    (∀ i j, j ≠ i → penniesModel.KnowsBelief i j 0) ∧
      (∀ i j (hji : j ≠ i), ∀ b ∈ (penniesModel.belief i 0).support,
        ∃ ω' ∈ penniesModel.info i 0, b ⟨j, hji⟩ = penniesModel.act j ω') ∧
      (∀ i j, j ≠ i → penniesModel.KnowsRational penniesGame i j 0) ∧
      (∀ i, ¬penniesModel.KnowsOthersActions i 0) ∧
      (∀ j, (penniesModel.beliefMixedProfile 0 j).1 = halfMixed.1) ∧
      MixedCorrelatedEvolutionary.IsMixedNE penniesGame (penniesModel.beliefMixedProfile 0) := by
  have ha : ∀ i j, j ≠ i → penniesModel.KnowsBelief i j 0 :=
    fun _ j _ ω' _ => penniesModel_belief_const j ω'
  have hb : ∀ i j (hji : j ≠ i), ∀ b ∈ (penniesModel.belief i 0).support,
      ∃ ω' ∈ penniesModel.info i 0, b ⟨j, hji⟩ = penniesModel.act j ω' :=
    fun i => (isConsistent_two_iff _ i 0).mp (claim_5_4_i _ (penniesModel_derived i 0))
  have hc : ∀ i j, j ≠ i → penniesModel.KnowsRational penniesGame i j 0 :=
    fun _ j _ ω' _ => penniesModel_isRational j ω'
  have hnot : ∀ i, ¬penniesModel.KnowsOthersActions i 0 := by
    intro i h
    fin_cases i
    · have h1 := h (show penniesAct 0 1 = penniesAct 0 0 from rfl)
      exact absurd (congrFun h1 ⟨1, by decide⟩) (by decide)
    · have h2 := h (show penniesAct 1 2 = penniesAct 1 0 from rfl)
      exact absurd (congrFun h2 ⟨0, by decide⟩) (by decide)
  exact ⟨ha, hb, hc, hnot, penniesModel_beliefMixedProfile 0,
    proposition_78_1 penniesGame _ 0 ha hb hc⟩

/-- **Proposition 80.1** (O&R, p. 80), a non-degenerate instance: in the Matching Pennies model
the event `F = Ω` is self-evident and in every state of `F` every belief is consistent with
knowledge and every player is rational; the conclusion covers both actions of each player. -/
theorem proposition_80_1_instance_pennies :
    IsSelfEvident penniesModel.info Set.univ ∧
      (∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i j (hji : j ≠ i),
        ∀ b ∈ (penniesModel.belief i ω').support,
          ∃ ω'' ∈ penniesModel.info i ω', b ⟨j, hji⟩ = penniesModel.act j ω'') ∧
      (∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i, penniesModel.IsRational penniesGame i ω') ∧
      ∀ i x, Rationalizability.IsRationalizable penniesGame i x := by
  have ha : ∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i j (hji : j ≠ i),
      ∀ b ∈ (penniesModel.belief i ω').support,
        ∃ ω'' ∈ penniesModel.info i ω', b ⟨j, hji⟩ = penniesModel.act j ω'' :=
    fun ω' _ i => (isConsistent_two_iff _ i ω').mp (claim_5_4_i _ (penniesModel_derived i ω'))
  have hb : ∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i, penniesModel.IsRational penniesGame i ω' :=
    fun ω' _ i => penniesModel_isRational i ω'
  refine ⟨isSelfEvident_univ _, ha, hb, fun i x => ?_⟩
  have hx : ∃ ω, penniesModel.act i ω = x := by
    fin_cases i <;> cases x
    exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  obtain ⟨ω, rfl⟩ := hx
  exact proposition_80_1 penniesGame penniesModel (isSelfEvident_univ _) (Set.mem_univ ω) ha hb i

/-- The uniform probability vector on four states. -/
noncomputable def uniformFour : MixedCorrelatedEvolutionary.MixedStrategy (Fin 4) :=
  ⟨fun _ => 1 / 4, fun _ => by norm_num, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num⟩

/-- **Exercise 81.1** (O&R, p. 81), a non-degenerate instance: in the four-state Matching
Pennies model with the uniform prior every player is rational in every state, beliefs are
derived from the prior and each player knows his own action, so the induced correlated
structure (four equally likely states, each player's partition into two cells) is a correlated
equilibrium. -/
theorem exercise_81_1_instance_pennies :
    (∀ i ω, penniesModel.IsRational penniesGame i ω) ∧
      penniesModel.IsDerivedFromPrior uniformFour.1 ∧
      ∃ hown : ∀ i ω, penniesModel.KnowsOwnAction i ω,
        (penniesModel.toCorrelatedStructure uniformFour hown).IsCE penniesGame :=
  ⟨penniesModel_isRational, penniesModel_derived, penniesModel_knowsOwnAction,
    exercise_81_1 penniesGame _ uniformFour penniesModel_isRational penniesModel_derived
      penniesModel_knowsOwnAction⟩

/-- The next player in the cyclic order `1 → 2 → 3 → 1`. -/
def matchNextPlayer : Fin 3 → Fin 3 :=
  ![1, 2, 0]

/-- A three-player game on `Bool`: player `i` gets `1` if his action matches the action of the
next player (`1 → 2 → 3 → 1`) and `0` otherwise. -/
def matchNextGame : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := if a i = a (matchNextPlayer i) then 1 else 0

/-- The actions of the eight-state model: the states are the eight profiles in binary order. -/
def matchNextAct : (i : Fin 3) → Fin 8 → Bool :=
  ![![true, true, true, true, false, false, false, false],
    ![true, true, false, false, true, true, false, false],
    ![true, false, true, false, true, false, true, false]]

/-- In the eight-state model each player observes exactly his own action. -/
def matchNextInfo (i : Fin 3) : Fin 8 → Set (Fin 8) :=
  infoOfSignal (matchNextAct i)

/-- Every cell of the eight-state model has positive probability under the uniform prior. -/
theorem matchNextInfo_cell_pos (i : Fin 3) (ω : Fin 8) :
    0 < ∑ ω', (matchNextInfo i ω).indicator (fun _ => (1 : ℝ) / 8) ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [matchNextInfo, matchNextAct, Fin.sum_univ_eight] <;> norm_num

/-- The eight-state model of `matchNextGame`: uniform common prior, each player knows his own
action and nothing else, beliefs derived from the prior. -/
noncomputable def matchNextModel : EpistemicModel (Fin 3) (Fin 8) fun _ => Bool :=
  EpistemicModel.ofPrior matchNextInfo (fun i => (isPartitional_infoOfSignal _).1) matchNextAct
    (fun _ => 1 / 8) (fun _ => by norm_num) matchNextInfo_cell_pos

/-- The actions of `matchNextModel`. -/
theorem matchNextModel_act (i : Fin 3) (ω : Fin 8) : matchNextModel.act i ω = matchNextAct i ω :=
  rfl

/-- The information functions of `matchNextModel`. -/
theorem matchNextModel_info (i : Fin 3) (ω : Fin 8) :
    matchNextModel.info i ω = matchNextInfo i ω :=
  rfl

/-- The beliefs of `matchNextModel` are derived from the uniform prior. -/
theorem matchNextModel_derived : matchNextModel.IsDerivedFromPrior fun _ => 1 / 8 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- Player 1's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_zero (ω : Fin 8) (y z : Bool) :
    (matchNextModel.belief 0 ω (fig79Opp0 y z)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 0 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 0 = fig79Opp0 y z} =
      {ω' | matchNextAct 1 ω' = y ∧ matchNextAct 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- Player 2's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_one (ω : Fin 8) (x z : Bool) :
    (matchNextModel.belief 1 ω (fig79Opp1 x z)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 1 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 1 = fig79Opp1 x z} =
      {ω' | matchNextAct 0 ω' = x ∧ matchNextAct 2 ω' = z} := by
    ext ω'
    simp [fig79_others_one_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases x <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- Player 3's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_two (ω : Fin 8) (x y : Bool) :
    (matchNextModel.belief 2 ω (fig79Opp2 x y)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 2 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 2 = fig79Opp2 x y} =
      {ω' | matchNextAct 0 ω' = x ∧ matchNextAct 1 ω' = y} := by
    ext ω'
    simp [fig79_others_two_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases x <;> cases y <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- In `matchNextModel` every player's belief is the same in every state. -/
theorem matchNextModel_belief_const (i : Fin 3) (ω : Fin 8) :
    matchNextModel.belief i ω = matchNextModel.belief i 0 := by
  fin_cases i
  · change matchNextModel.belief 0 ω = matchNextModel.belief 0 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp0_eta b, matchNextModel_belief_zero, matchNextModel_belief_zero]
  · change matchNextModel.belief 1 ω = matchNextModel.belief 1 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp1_eta b, matchNextModel_belief_one, matchNextModel_belief_one]
  · change matchNextModel.belief 2 ω = matchNextModel.belief 2 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp2_eta b, matchNextModel_belief_two, matchNextModel_belief_two]

/-- In `matchNextModel` every player is rational in every state (he is indifferent). -/
theorem matchNextModel_isRational (i : Fin 3) (ω : Fin 8) :
    matchNextModel.IsRational matchNextGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp matchNextGame (matchNextModel_derived i ω),
    beliefValue_eq_priorCondExp matchNextGame (matchNextModel_derived i ω), matchNextModel_info]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_eight, matchNextInfo, matchNextAct,
      matchNextGame, matchNextPlayer, matchNextModel_act]

/-- **Claim** (O&R, §5.4, p. 80), a non-degenerate three-player instance of `claim_5_4_p`: in
the eight-state model of `matchNextGame` (uniform common prior, each player knows only his own
action) beliefs are derived from the prior, players know their own actions, rationality is
mutual knowledge, beliefs are common knowledge, no player knows another's action, and all
beliefs about each player are `½`-`½`; the theorem gives the mixed strategy Nash equilibrium
in which every player mixes `½`-`½`. -/
theorem claim_5_4_p_instance_three :
    matchNextModel.IsDerivedFromPrior (fun _ => 1 / 8) ∧
      (∀ i ω', matchNextModel.KnowsOwnAction i ω') ∧
      (∀ i, ∀ ω' ∈ matchNextModel.info i 0, ∀ j, matchNextModel.IsRational matchNextGame j ω') ∧
      IsCommonKnowledge matchNextModel.info
        {ω' | ∀ i, matchNextModel.belief i ω' = matchNextModel.belief i 0} 0 ∧
      (∀ i, ¬matchNextModel.KnowsOthersActions i 0) ∧
      (∀ i j (hji : j ≠ i), halfMixed.1 =
        Rationalizability.pmfToVec (beliefMarginal (matchNextModel.belief i 0) j hji)) ∧
      MixedCorrelatedEvolutionary.IsMixedNE matchNextGame fun _ => halfMixed := by
  have hown : ∀ i ω', matchNextModel.KnowsOwnAction i ω' := fun _ _ _ h => h
  have hrat : ∀ i, ∀ ω' ∈ matchNextModel.info i 0, ∀ j,
      matchNextModel.IsRational matchNextGame j ω' :=
    fun _ ω' _ j => matchNextModel_isRational j ω'
  have hck : IsCommonKnowledge matchNextModel.info
      {ω' | ∀ i, matchNextModel.belief i ω' = matchNextModel.belief i 0} 0 :=
    ⟨Set.univ, isSelfEvident_univ _, trivial, fun ω' _ i => matchNextModel_belief_const i ω'⟩
  have hnot : ∀ i, ¬matchNextModel.KnowsOthersActions i 0 := by
    intro i h
    fin_cases i
    · have h1 := h (show matchNextAct 0 1 = matchNextAct 0 0 from rfl)
      exact absurd (congrFun h1 ⟨2, by decide⟩) (by decide)
    · have h1 := h (show matchNextAct 1 1 = matchNextAct 1 0 from rfl)
      exact absurd (congrFun h1 ⟨2, by decide⟩) (by decide)
    · have h1 := h (show matchNextAct 2 2 = matchNextAct 2 0 from rfl)
      exact absurd (congrFun h1 ⟨1, by decide⟩) (by decide)
  have hα : ∀ i j (hji : j ≠ i), halfMixed.1 =
      Rationalizability.pmfToVec (beliefMarginal (matchNextModel.belief i 0) j hji) := by
    intro i j hji
    funext x
    change 1 / 2 = (beliefMarginal (matchNextModel.belief i 0) j hji x).toReal
    rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (matchNextModel_derived i 0),
      matchNextModel_info]
    fin_cases i <;> fin_cases j <;> cases x <;>
      first
      | exact absurd rfl hji
      | (simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
          matchNextAct, matchNextModel_act]; norm_num)
  exact ⟨matchNextModel_derived, hown, hrat, hck, hnot, hα,
    (claim_5_4_p matchNextGame (fun _ => by norm_num) matchNextModel_derived hown hrat
      hck).2 _ (fun i j hji => hα i j hji) fun i => ⟨matchNextPlayer i, by fin_cases i <;> decide⟩⟩

end OR.KnowledgeEquilibrium
